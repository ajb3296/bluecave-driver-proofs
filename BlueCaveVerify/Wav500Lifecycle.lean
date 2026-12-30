/-
  Formal model & exhaustive state-space checker for the WAV500 radio and
  Multi-VAP lifecycle in:
    - wav500_cfg.c (start_ap, stop_ap, add_virtual_intf, del_virtual_intf,
                    scan, scan_finish, start_radar_detection, end_cac, reg_notifier)
    - wav500_ipc.c (umi_vap_db_op, umi_activate_ap, umi_stop_vap_traffic,
                    umi_remove_vap, umi_teardown_vap, umi_calibrate,
                    umi_get_temperature, start_test_ap, MAC_FATAL)
    - wav500_pci.c (wav500_boot_firmware)

  Goal: faithfully mirror the ACTUAL C driver transitions (including error
  rollbacks, `priv->op_freq`, `priv->test_ap_active`, and pre-AP scan/CAC
  dummy VAP activations) against firmware hardware safety preconditions and
  radio-idle / calibration / SSID invariants, then prove exact counterexamples
  for every hidden bug found!
-/

namespace BlueCaveVerify.Wav500Lifecycle

abbrev VapId := Fin 2

structure VifState where
  vapAdded        : Bool := false
  vapActivated    : Bool := false
  apStarted       : Bool := false
  activatedDummy  : Bool := false -- true if ACTIVATE_AP ran with dummy "" / bi=100 (scan/CAC)
  deriving DecidableEq, Repr, BEq, Hashable

/-- Ground-truth WAV500 firmware state inside the PCIe Wi-Fi SoC. -/
structure FwState where
  fwReady       : Bool := false
  preActivated  : Bool := false
  hdkConfigured : Bool := false
  calibrated    : Bool := false
  radioOn       : Bool := false
  vapDb0        : Bool := false
  vapDb1        : Bool := false
  vapAct0       : Bool := false
  vapAct1       : Bool := false
  deriving DecidableEq, Repr, BEq, Hashable

/-- Host Linux driver state (`struct wav500_priv` + 2 VAP slots). -/
structure HostState where
  fwReady       : Bool := false
  fwBootedOnce  : Bool := false
  preActivated  : Bool := false
  hdkConfigured : Bool := false
  calibrated    : Bool := false
  radioOn       : Bool := false
  opFreqSet     : Bool := false -- mirrors `priv->op_freq != 0`
  testApActive  : Bool := false -- mirrors `priv->test_ap_active`
  scanning      : Bool := false
  scanVap       : Option VapId := none
  cacActive     : Bool := false
  cacVap        : Option VapId := none
  csaActive     : Bool := false
  vif0          : Option VifState := some {}   -- primary wlanX registered at probe
  vif1          : Option VifState := none
  deriving DecidableEq, Repr, BEq, Hashable

structure SysState where
  host : HostState := {}
  fw   : FwState   := {}
  deriving DecidableEq, Repr, BEq, Hashable

def FwState.getVapDb (f : FwState) : VapId → Bool
  | ⟨0, _⟩ => f.vapDb0
  | ⟨1, _⟩ => f.vapDb1

def FwState.setVapDb (f : FwState) (v : VapId) (b : Bool) : FwState :=
  match v with
  | ⟨0, _⟩ => { f with vapDb0 := b }
  | ⟨1, _⟩ => { f with vapDb1 := b }

def FwState.getVapAct (f : FwState) : VapId → Bool
  | ⟨0, _⟩ => f.vapAct0
  | ⟨1, _⟩ => f.vapAct1

def FwState.setVapAct (f : FwState) (v : VapId) (b : Bool) : FwState :=
  match v with
  | ⟨0, _⟩ => { f with vapAct0 := b }
  | ⟨1, _⟩ => { f with vapAct1 := b }

def HostState.getVif (h : HostState) : VapId → Option VifState
  | ⟨0, _⟩ => h.vif0
  | ⟨1, _⟩ => h.vif1

def HostState.setVif (h : HostState) (v : VapId) (ov : Option VifState) : HostState :=
  match v with
  | ⟨0, _⟩ => { h with vif0 := ov }
  | ⟨1, _⟩ => { h with vif1 := ov }

def HostState.anyApStarted (h : HostState) : Bool :=
  (match h.vif0 with | some v => v.apStarted | none => false) ||
  (match h.vif1 with | some v => v.apStarted | none => false)

def HostState.anyVapActive (h : HostState) : Bool :=
  (match h.vif0 with | some v => v.vapAdded || v.vapActivated | none => false) ||
  (match h.vif1 with | some v => v.vapAdded || v.vapActivated | none => false)

def HostState.anyApHasDummySsid (h : HostState) : Bool :=
  (match h.vif0 with | some v => v.apStarted && v.activatedDummy | none => false) ||
  (match h.vif1 with | some v => v.apStarted && v.activatedDummy | none => false)

/-- Firmware precondition violation (would trigger MAC_FATAL or invalid UMI). -/
inductive Violation where
  | duplicatePreActivate
  | duplicateHdkConfig
  | duplicateVapDbAdd (v : VapId)
  | vapDbDelMissing (v : VapId)
  | vapDbDelWhileActivated (v : VapId)
  | activateWithoutVapDb (v : VapId)
  | duplicateActivateAp (v : VapId)
  | removeVapWhileInactive (v : VapId)
  | calibrateTwiceOrNotReady
  | getTempWhileOffOrUncal
  | setTpcWhileOffAfterCal
  | setChanWhileRadioOff
  | teardownWhileRadioOff (v : VapId)
  deriving DecidableEq, Repr, BEq

abbrev StepM := Except Violation SysState

/-! ### Low-level UMI commands with hardware preconditions -/

def umiPreActivate (s : SysState) : StepM :=
  if !s.fw.fwReady || s.fw.preActivated then .error .duplicatePreActivate
  else .ok {
    host := { s.host with preActivated := true }
    fw   := { s.fw   with preActivated := true }
  }

def umiHdkConfig (s : SysState) : StepM :=
  if !s.fw.fwReady || !s.fw.preActivated || s.fw.hdkConfigured then
    .error .duplicateHdkConfig
  else .ok {
    host := { s.host with hdkConfigured := true }
    fw   := { s.fw   with hdkConfigured := true }
  }

def umiVapDbAdd (s : SysState) (v : VapId) : StepM :=
  if !s.fw.fwReady || s.fw.getVapDb v then
    .error (.duplicateVapDbAdd v)
  else
    let h' := match s.host.getVif v with
      | some vif => s.host.setVif v (some { vif with vapAdded := true })
      | none     => s.host
    .ok { host := h', fw := s.fw.setVapDb v true }

def umiVapDbDel (s : SysState) (v : VapId) : StepM :=
  if !s.fw.fwReady || !s.fw.getVapDb v then
    .error (.vapDbDelMissing v)
  else if s.fw.getVapAct v then
    .error (.vapDbDelWhileActivated v)
  else
    let h' := match s.host.getVif v with
      | some vif => s.host.setVif v (some { vif with vapAdded := false })
      | none     => s.host
    .ok { host := h', fw := s.fw.setVapDb v false }

def umiActivateAp (s : SysState) (v : VapId) (dummy : Bool) : StepM :=
  if !s.fw.fwReady || !s.fw.preActivated || !s.fw.hdkConfigured || !s.fw.getVapDb v then
    .error (.activateWithoutVapDb v)
  else if s.fw.getVapAct v then
    .error (.duplicateActivateAp v)
  else
    let h' := match s.host.getVif v with
      | some vif => s.host.setVif v (some { vif with vapActivated := true, activatedDummy := dummy })
      | none     => s.host
    .ok { host := h', fw := s.fw.setVapAct v true }

def umiStopVapTrafficAndRemove (s : SysState) (v : VapId) : StepM :=
  if !s.fw.fwReady || !s.fw.getVapAct v then
    .error (.removeVapWhileInactive v)
  else
    let h' := match s.host.getVif v with
      | some vif => s.host.setVif v (some { vif with vapActivated := false, activatedDummy := false })
      | none     => s.host
    .ok { host := h', fw := s.fw.setVapAct v false }

def umiRadioMode (s : SysState) (en : Bool) : StepM :=
  if !s.fw.fwReady then .ok s
  else .ok { s with fw := { s.fw with radioOn := en } }

def umiCalibrate (s : SysState) : StepM :=
  if !s.fw.fwReady || !s.fw.hdkConfigured || !s.fw.radioOn || s.fw.calibrated then
    .error .calibrateTwiceOrNotReady
  else .ok { s with fw := { s.fw with calibrated := true } }

def umiSetChan (s : SysState) : StepM :=
  if !s.fw.fwReady || !s.fw.radioOn then
    .error .setChanWhileRadioOff
  else .ok s

/-- Exact mirror of `wav500_umi_teardown_vap()` in wav500_ipc.c.
    If `strictRadioCheck` is true, flags teardown sent while `fw.radioOn == false`. -/
def umiTeardownVap (s : SysState) (v : VapId) (strictRadioCheck : Bool := false) : StepM := do
  let ov := s.host.getVif v
  let wasAct := match ov with | some vif => vif.vapActivated | none => false
  let wasAdd := match ov with | some vif => vif.vapAdded     | none => false
  if strictRadioCheck && (wasAct || wasAdd) && s.host.fwReady && !s.fw.radioOn then
    .error (.teardownWhileRadioOff v)
  let mut cur := s
  if wasAct && cur.host.fwReady then
    cur ← umiStopVapTrafficAndRemove cur v
  match cur.host.getVif v with
  | some vif => cur := { cur with host := cur.host.setVif v (some { vif with vapActivated := false, activatedDummy := false }) }
  | none     => pure ()
  if wasAdd && cur.host.fwReady then
    cur ← umiVapDbDel cur v
  match cur.host.getVif v with
  | some vif => cur := { cur with host := cur.host.setVif v (some { vif with vapAdded := false }) }
  | none     => pure ()
  return cur

/-- Exact mirror of `wav500_scan_finish()` in wav500_cfg.c (lines 1285-1322)!
    NOTE: line 1310 checks `if (priv->op_freq && priv->radio_on && priv->fw_ready)`,
    NOT `if (wav500_any_ap_started(priv) && ...)`! -/
def scanFinish (s : SysState) : StepM := do
  if !s.host.scanning then return s
  let mut cur := { s with host := { s.host with scanning := false, scanVap := none } }
  if cur.host.opFreqSet && cur.host.radioOn && cur.host.fwReady then
    cur ← umiSetChan cur
  else if !cur.host.anyApStarted && !cur.host.cacActive && cur.host.radioOn then
    cur := { cur with host := { cur.host with radioOn := false } }
    if cur.host.fwReady then
      cur ← umiRadioMode cur false
  return cur

/-! ### High-level cfg80211 / sysfs operations mirroring exact C code -/

inductive Action where
  | bootFw
  | addVif (v : VapId)
  | delVif (v : VapId)
  | startAp (v : VapId) (failAfterRadio : Bool)
  | stopAp (v : VapId)
  | scanStart (v : VapId)
  | scanDone
  | startCac (v : VapId)
  | endCac (v : VapId)
  | testAp (mode : Fin 3)
  | getTemp
  | regNotifierTpc
  | macFatal
  deriving DecidableEq, Repr, BEq

def clearVifApStarted (h : HostState) (v : VapId) : HostState :=
  match h.getVif v with
  | some vif => h.setVif v (some { vif with apStarted := false })
  | none     => h

def doBootFw (s : SysState) : SysState :=
  if s.host.fwReady || s.host.fwBootedOnce then
    s
  else
    let resetVif : Option VifState → Option VifState
      | some _ => some {}
      | none   => none
    { host := { s.host with
        fwReady := true, fwBootedOnce := true,
        preActivated := false, hdkConfigured := false,
        calibrated := false, radioOn := false, opFreqSet := false,
        testApActive := false, scanning := false, cacActive := false,
        csaActive := false,
        vif0 := resetVif s.host.vif0, vif1 := resetVif s.host.vif1 }
      fw := { fwReady := true } }

/-- Exact mirror of `wav500_cfg_stop_ap()` (wav500_cfg.c:545-587).
    Notice:
      1. `priv->op_freq` is NEVER cleared!
      2. `wav500_scan_finish()` runs BEFORE `wav500_umi_teardown_vap()`! -/
def doStopAp (s : SysState) (v : VapId) (strictRadioCheck : Bool := false) : StepM := do
  let some vif := s.host.getVif v | return s
  if !vif.apStarted then return s
  let mut cur := { s with host := { clearVifApStarted s.host v with testApActive := false } }
  if !cur.host.anyApStarted then
    cur ← scanFinish cur
    cur := { cur with host := { cur.host with cacActive := false, cacVap := none, csaActive := false } }
  cur ← umiTeardownVap cur v strictRadioCheck
  if !cur.host.anyApStarted then
    cur := { cur with host := { cur.host with radioOn := false } }
    if cur.host.fwReady then
      cur ← umiRadioMode cur false
  return cur

def step (s : SysState) (a : Action) (strictRadioCheck : Bool := false) : StepM := do
  match a with
  | .bootFw =>
    return doBootFw s

  | .addVif v =>
    if s.host.getVif v |>.isSome then return s
    return { s with host := s.host.setVif v (some {}) }

  | .delVif v =>
    let some vif := s.host.getVif v | return s
    let mut cur := s
    if cur.host.scanning && cur.host.scanVap == some v then
      cur ← scanFinish cur
    if cur.host.cacActive && cur.host.cacVap == some v then
      cur := { cur with host := { cur.host with cacActive := false, cacVap := none } }
    if vif.apStarted then
      cur ← doStopAp cur v strictRadioCheck
    else if vif.vapActivated || vif.vapAdded then
      cur ← umiTeardownVap cur v strictRadioCheck
    if !cur.host.anyApStarted && cur.host.radioOn then
      cur := { cur with host := { cur.host with radioOn := false } }
      if cur.host.fwReady then
        cur ← umiRadioMode cur false
    return { cur with host := cur.host.setVif v none }

  | .startAp v failAfterRadio =>
    let some _ := s.host.getVif v | return s
    if s.host.scanning then return s
    let mut cur := { s with host := { s.host with cacActive := false, cacVap := none, csaActive := false } }
    if !cur.host.fwReady then
      if cur.host.fwBootedOnce then return cur
      cur := doBootFw cur
    if !cur.host.preActivated then
      cur ← umiPreActivate cur
    if !cur.host.hdkConfigured then
      cur ← umiHdkConfig cur
    let vif := (cur.host.getVif v).getD {}
    let mut addedVap := false
    let mut actVap := false
    let mut turnedRadioOn := false
    if !vif.vapAdded then
      cur ← umiVapDbAdd cur v
      addedVap := true
    if !vif.vapActivated then
      cur ← umiActivateAp cur v false
      actVap := true
    if !cur.host.radioOn then
      cur ← umiRadioMode cur true
      turnedRadioOn := true
      if !cur.host.calibrated then
        cur ← umiCalibrate cur
        cur := { cur with host := { cur.host with radioOn := true, calibrated := true } }
      else
        cur := { cur with host := { cur.host with radioOn := true } }
    cur ← umiSetChan cur
    cur := { cur with host := { cur.host with opFreqSet := true } }
    if failAfterRadio then
      -- Exact mirror of `err_rollback:` in wav500_cfg_start_ap() (wav500_cfg.c:497-516)
      if actVap then
        if cur.host.fwReady then
          cur ← umiStopVapTrafficAndRemove cur v
      if addedVap then
        if cur.host.fwReady then
          cur ← umiVapDbDel cur v
      if turnedRadioOn then
        cur := { cur with host := { cur.host with radioOn := false } }
        if cur.host.fwReady then
          cur ← umiRadioMode cur false
      return cur
    else
      let vif' := (cur.host.getVif v).getD {}
      return { cur with
        host := { cur.host.setVif v (some { vif' with apStarted := true }) with testApActive := false } }

  | .stopAp v =>
    doStopAp s v strictRadioCheck

  | .scanStart v =>
    let some vif := s.host.getVif v | return s
    if !s.host.fwReady || s.host.scanning || s.host.cacActive then return s
    let mut cur := s
    if !cur.host.radioOn then
      if !cur.host.preActivated then
        cur ← umiPreActivate cur
      if !cur.host.hdkConfigured then
        cur ← umiHdkConfig cur
      if !vif.vapAdded then
        cur ← umiVapDbAdd cur v
      if !vif.vapActivated then
        cur ← umiActivateAp cur v true -- dummy "" SSID, bi=100!
      cur ← umiRadioMode cur true
      if !cur.host.calibrated then
        cur ← umiCalibrate cur
        cur := { cur with host := { cur.host with radioOn := true, calibrated := true } }
      else
        cur := { cur with host := { cur.host with radioOn := true } }
    cur ← umiSetChan cur
    return { cur with host := { cur.host with scanning := true, scanVap := some v } }

  | .scanDone =>
    scanFinish s

  | .startCac v =>
    let some vif := s.host.getVif v | return s
    if s.host.scanning then return s
    let mut cur := { s with host := { s.host with cacActive := false, cacVap := none, csaActive := false } }
    if !cur.host.fwReady then
      if cur.host.fwBootedOnce then return cur
      cur := doBootFw cur
    if !cur.host.radioOn then
      if !cur.host.preActivated then
        cur ← umiPreActivate cur
      if !cur.host.hdkConfigured then
        cur ← umiHdkConfig cur
      if !vif.vapAdded then
        cur ← umiVapDbAdd cur v
      if !vif.vapActivated then
        cur ← umiActivateAp cur v true -- dummy "" SSID, bi=100!
      cur ← umiRadioMode cur true
      if !cur.host.calibrated then
        cur ← umiCalibrate cur
        cur := { cur with host := { cur.host with radioOn := true, calibrated := true } }
      else
        cur := { cur with host := { cur.host with radioOn := true } }
    cur ← umiSetChan cur
    return { cur with host := { cur.host with opFreqSet := true, cacActive := true, cacVap := some v } }

  | .endCac _v =>
    if !s.host.cacActive then return s
    let mut cur := { s with host := { s.host with cacActive := false, cacVap := none } }
    if !cur.host.anyApStarted && cur.host.radioOn then
      cur := { cur with host := { cur.host with radioOn := false } }
      if cur.host.fwReady then
        cur ← umiRadioMode cur false
    return cur

  | .testAp mode =>
    if !s.host.fwReady then return s
    if s.host.preActivated || s.host.hdkConfigured || s.host.calibrated ||
       s.host.radioOn || s.host.scanning || s.host.cacActive ||
       s.host.csaActive || s.host.anyApStarted || s.host.anyVapActive then
      return s -- guarded: returns -EBUSY safely
    let some _ := s.host.vif0 | return s
    let mut cur := s
    cur ← umiPreActivate cur
    cur ← umiHdkConfig cur
    cur ← umiVapDbAdd cur ⟨0, by decide⟩
    cur ← umiActivateAp cur ⟨0, by decide⟩ false
    if mode.val != 2 then
      cur ← umiRadioMode cur true
    if mode.val == 1 then
      cur ← umiCalibrate cur
      cur := { cur with host := { cur.host with calibrated := true } }
    if mode.val != 2 then
      cur := { cur with host := { cur.host with radioOn := true } }
    -- Exact mirror of wav500_ipc.c:1739: SET_CHAN runs BEFORE RADIO_MODE(1) when mode==2!
    cur ← umiSetChan cur
    cur := { cur with host := { cur.host with opFreqSet := true } }
    if mode.val == 2 then
      cur ← umiRadioMode cur true
      cur := { cur with host := { cur.host with radioOn := true } }
    return { cur with host := { cur.host with testApActive := true } }

  | .getTemp =>
    if !s.host.fwReady || !s.host.radioOn || !s.host.calibrated then return s
    if !s.fw.fwReady || !s.fw.radioOn || !s.fw.calibrated then
      .error .getTempWhileOffOrUncal
    else return s

  | .regNotifierTpc =>
    if !s.host.fwReady || !s.host.radioOn then return s
    if s.host.calibrated && !s.fw.radioOn then
      .error .setTpcWhileOffAfterCal
    else return s

  | .macFatal =>
    let clearVif : Option VifState → Option VifState
      | some vif => some { vif with vapAdded := false, vapActivated := false, apStarted := false, activatedDummy := false }
      | none     => none
    -- Exact mirror of wav500_ipc.c:269-291 (note: preActivated & opFreqSet not cleared)
    return {
      host := { s.host with
        fwReady := false, radioOn := false, testApActive := false,
        hdkConfigured := false, calibrated := false, cacActive := false,
        vif0 := clearVif s.host.vif0, vif1 := clearVif s.host.vif1 }
      fw := {}
    }

/-- Host/FW state synchronization invariant: whenever FW is ready, host flags
    must accurately reflect FW's ground-truth state. -/
def stateSynced (s : SysState) : Bool :=
  if !s.host.fwReady then !s.fw.fwReady
  else
    s.fw.fwReady &&
    s.host.preActivated == s.fw.preActivated &&
    s.host.hdkConfigured == s.fw.hdkConfigured &&
    s.host.calibrated == s.fw.calibrated &&
    s.host.radioOn == s.fw.radioOn &&
    (match s.host.vif0 with
     | some v => v.vapAdded == s.fw.vapDb0 && v.vapActivated == s.fw.vapAct0
     | none   => !s.fw.vapDb0 && !s.fw.vapAct0) &&
    (match s.host.vif1 with
     | some v => v.vapAdded == s.fw.vapDb1 && v.vapActivated == s.fw.vapAct1
     | none   => !s.fw.vapDb1 && !s.fw.vapAct1)

/-- Idle-radio leak predicate: radio is STILL ON even though no AP, scan, CAC,
    or test_ap is running! -/
def isIdleRadioLeak (s : SysState) : Bool :=
  s.host.fwReady && s.host.radioOn &&
  !s.host.anyApStarted && !s.host.scanning && !s.host.cacActive && !s.host.testApActive

/-- Uncalibrated active AP predicate: AP is started & radio is ON, yet FW was
    never calibrated (thermal GET_TEMPERATURE permanently returns -ENODATA!). -/
def isUncalibratedAp (s : SysState) : Bool :=
  s.host.fwReady && s.host.anyApStarted && !s.host.calibrated

def allActions : List Action :=
  [ .bootFw
  , .addVif ⟨0, by decide⟩, .addVif ⟨1, by decide⟩
  , .delVif ⟨0, by decide⟩, .delVif ⟨1, by decide⟩
  , .startAp ⟨0, by decide⟩ false, .startAp ⟨0, by decide⟩ true
  , .startAp ⟨1, by decide⟩ false, .startAp ⟨1, by decide⟩ true
  , .stopAp ⟨0, by decide⟩, .stopAp ⟨1, by decide⟩
  , .scanStart ⟨0, by decide⟩, .scanStart ⟨1, by decide⟩
  , .scanDone
  , .startCac ⟨0, by decide⟩, .startCac ⟨1, by decide⟩
  , .endCac ⟨0, by decide⟩, .endCac ⟨1, by decide⟩
  , .testAp ⟨0, by decide⟩, .testAp ⟨1, by decide⟩, .testAp ⟨2, by decide⟩
  , .getTemp, .regNotifierTpc, .macFatal
  ]

structure AuditReport where
  statesVisited       : Nat := 0
  firstViolation      : Option (List Action × Violation) := none
  firstTeardownOff    : Option (List Action × Violation) := none
  firstDesync         : Option (List Action × SysState)  := none
  firstIdleRadioLeak  : Option (List Action × SysState)  := none
  firstUncalibratedAp : Option (List Action × SysState)  := none
  firstDummySsidAp    : Option (List Action × SysState)  := none
  deriving Repr

/-- Exhaustive multi-invariant BFS: continues exploring past individual findings
    so ALL distinct hidden bug classes are reported in a single run! -/
def bfsAudit (maxSteps : Nat := 30000) : AuditReport :=
  go maxSteps [(({} : SysState), [])] [({} : SysState)] {}
where
  go : Nat → List (SysState × List Action) → List SysState → AuditReport → AuditReport
  | 0, _, _, rep => rep
  | _, [], _, rep => rep
  | fuel + 1, (s, trace) :: rest, seen, rep =>
    let rec expand (acts : List Action) (q : List (SysState × List Action))
        (seen' : List SysState) (r : AuditReport) :
        List (SysState × List Action) × List SysState × AuditReport :=
      match acts with
      | [] => (q, seen', r)
      | a :: as =>
        let r0 :=
          if r.firstTeardownOff.isNone then
            match step s a true with
            | .error v@(.teardownWhileRadioOff _) => { r with firstTeardownOff := some (trace ++ [a], v) }
            | _ => r
          else r
        match step s a false with
        | .error v =>
          let r1 := if r0.firstViolation.isNone then { r0 with firstViolation := some (trace ++ [a], v) } else r0
          expand as q seen' r1
        | .ok s' =>
          let r1 := if r0.firstDesync.isNone && !stateSynced s' then
                      { r0 with firstDesync := some (trace ++ [a], s') } else r0
          let r2 := if r1.firstIdleRadioLeak.isNone && isIdleRadioLeak s' then
                      { r1 with firstIdleRadioLeak := some (trace ++ [a], s') } else r1
          let r3 := if r2.firstUncalibratedAp.isNone && isUncalibratedAp s' then
                      { r2 with firstUncalibratedAp := some (trace ++ [a], s') } else r2
          let r4 := if r3.firstDummySsidAp.isNone && s'.host.anyApHasDummySsid then
                      { r3 with firstDummySsidAp := some (trace ++ [a], s') } else r3
          if seen'.contains s' then
            expand as q seen' r4
          else
            expand as (q ++ [(s', trace ++ [a])]) (s' :: seen') r4
    let (q', seen', rep') := expand allActions rest seen { rep with statesVisited := rep.statesVisited + 1 }
    go fuel q' seen' rep'

/-! ### Kernel-Verified Counterexample Theorems for Real Hidden Bugs -/

def runTrace (acts : List Action) (strictRadioCheck : Bool := false) : StepM :=
  acts.foldlM (fun st a => step st a strictRadioCheck) ({} : SysState)

def isOkWith (p : SysState → Bool) : StepM → Bool
  | .ok s    => p s
  | .error _ => false

def isErrEq (v : Violation) : StepM → Bool
  | .error e => e == v
  | .ok _    => false

/-- HIDDEN BUG 1 (wav500_cfg.c:545,1310 — Stale `priv->op_freq` causes radio-on leak):
    `stop_ap` never clears `priv->op_freq`. When a scan runs afterwards
    (`startAp -> stopAp -> scanStart -> scanDone`), `wav500_scan_finish()` sees
    `priv->op_freq != 0` and takes the `umi_set_chan` branch instead of turning
    the radio off — leaving the radio and dummy VAP stuck powered ON forever! -/
theorem bug1_stale_op_freq_leaks_radio_on :
    isOkWith isIdleRadioLeak
      (runTrace [.startAp ⟨0, by decide⟩ false, .stopAp ⟨0, by decide⟩,
                 .scanStart ⟨0, by decide⟩, .scanDone]) = true := by
  decide

/-- HIDDEN BUG 2 (wav500_cfg.c:677,686 — VAP teardown sent AFTER `RADIO_MODE(false)`):
    During a pre-AP scan (or after `scanDone` / `endCac`), deleting the VIF via
    `del_virtual_intf()` calls `wav500_scan_finish()` (which sends `RADIO_MODE(false)`)
    BEFORE calling `wav500_umi_teardown_vap()` — sending `STOP_VAP_TRAFFIC` /
    `REMOVE_VAP` / `VAP_DB_DEL` while the radio is OFF! -/
theorem bug2_del_vif_tears_down_vap_while_radio_off :
    isErrEq (.teardownWhileRadioOff ⟨0, by decide⟩)
      (runTrace [.bootFw, .scanStart ⟨0, by decide⟩, .delVif ⟨0, by decide⟩] true) = true := by
  decide

/-- HIDDEN BUG 3 (wav500_ipc.c:1739 — `test_ap` mode=2 calls `SET_CHAN` before `RADIO_MODE(1)`):
    In `wav500_start_test_ap(priv, 2)`, `wav500_umi_set_chan()` (and
    `set_tx_power_offset()`) execute while `radio_on == false`. -/
theorem bug3_test_ap_mode2_set_chan_while_radio_off :
    isErrEq .setChanWhileRadioOff
      (runTrace [.bootFw, .testAp ⟨2, by decide⟩]) = true := by
  decide

/-- HIDDEN BUG 4 (wav500_ipc.c:1711 + wav500_cfg.c:424 — `test_ap` mode=0 leaves AP uncalibrated):
    Running `test_ap` with mode=0 turns `radio_on = true` without calling
    `CALIBRATE`. A subsequent `start_ap` skips the `if (!priv->radio_on)` block,
    so the AP runs permanently uncalibrated and `thermal_zone` `GET_TEMPERATURE`
    returns `-ENODATA` until reboot! -/
theorem bug4_test_ap_mode0_then_start_ap_skips_calibrate :
    isOkWith isUncalibratedAp
      (runTrace [.bootFw, .testAp ⟨0, by decide⟩, .startAp ⟨0, by decide⟩ false]) = true := by
  decide

/-- HIDDEN BUG 5 (wav500_cfg.c:410,1430 — Pre-AP scan/CAC dummy VAP persists into `start_ap`):
    `wav500_cfg_scan()` (ACS) and `wav500_cfg_start_radar_detection()` call
    `wav500_umi_activate_ap()` with empty SSID `""` and beacon_interval `100`,
    and do NOT tear down that temporary VAP when scan/CAC ends. The subsequent
    `wav500_cfg_start_ap()` sees `vif->vap_activated == true` and skips
    `wav500_umi_activate_ap()` with the real SSID/beacon_interval (and if
    `start_ap` later rolls back, `activated_vap` is `false` so the VAP leaks). -/
theorem bug5_pre_ap_scan_dummy_vap_persists_into_start_ap :
    isOkWith (fun s => s.host.anyApHasDummySsid)
      (runTrace [.bootFw, .scanStart ⟨0, by decide⟩, .scanDone,
                 .startAp ⟨0, by decide⟩ false]) = true := by
  decide

end BlueCaveVerify.Wav500Lifecycle
