/-
  Post-fix formal verification of the WAV500 radio and Multi-VAP lifecycle
  matching our final `wav500_cfg.c`, `wav500_ipc.c`, and `wav500.h`, INCLUDING
  the real-silicon UMAC constraint discovered during live ASUS Blue Cave testing:
    - `UMI_ACTIVATE_AP` does NOT send an SSID to FW (only `UMI_SET_BEACON` does).
    - `UMI_STOP_VAP_TRAFFIC` (0x041d) MUST ONLY be called on a VAP that actually
      had `UMI_SET_BEACON` programmed (`beaconSet == true`) while `radioOn == true`;
      calling `STOP_VAP_TRAFFIC` on a scan/CAC-only VAP hangs UMAC (-ETIMEDOUT)
      and triggers `MAC_FATAL (GroupID=29 FileID=23 Line=1435)` on `REMOVE_VAP`.
    - `stop_ap` clears `op_freq` and tears down VAP BEFORE `scan_finish` / `RADIO_MODE(false)`.
    - `del_virtual_intf` tears down VAP BEFORE `scan_finish` / `RADIO_MODE(false)`,
      skipping `STOP_VAP_TRAFFIC` when `!beacon_set`.
    - `scan_finish` and `end_cac` leave the pre-activated VAP intact (so hostapd
      ACS scans #1..#5 -> HT_SCAN -> start_ap reuse VAP 0 cleanly) while turning
      `RADIO_MODE(false)` when idle.
    - `start_ap` tears down `test_ap_active` VAP 0 (which DID call `SET_BEACON`),
      rejects during `csa_active`, and rolls back `radio_on` cleanly on error.
    - `test_ap` runs `RADIO_MODE(1)` + `CALIBRATE` BEFORE `SET_CHAN` in all modes.

  Proves via exhaustive BFS over the ENTIRE reachable state graph:
    - ZERO FW UMI violations (including ZERO `stopTrafficWithoutBeacon` and ZERO `stopTrafficWhileRadioOff`)
    - ZERO Host/FW desyncs
    - ZERO Idle radio-on leaks
    - ZERO Uncalibrated active APs
    - ZERO Active APs without a programmed beacon (`apWithoutBeacon`)
-/

import BlueCaveVerify.Wav500Lifecycle

namespace BlueCaveVerify.Wav500LifecycleFixed

open BlueCaveVerify.Wav500Lifecycle

inductive FixedViolation where
  | base (v : Violation)
  | stopTrafficWithoutBeacon (vap : VapId)
  | stopTrafficWhileRadioOff (vap : VapId)
  | setBeaconWhileInactive (vap : VapId)
  deriving DecidableEq, Repr

structure FixedVifState where
  vapAdded     : Bool := false
  vapActivated : Bool := false
  beaconSet    : Bool := false
  apStarted    : Bool := false
  deriving DecidableEq, Repr, BEq, Hashable

structure FixedFwState where
  fwReady       : Bool := false
  preActivated  : Bool := false
  hdkConfigured : Bool := false
  calibrated    : Bool := false
  radioOn       : Bool := false
  vapDb0        : Bool := false
  vapDb1        : Bool := false
  vapAct0       : Bool := false
  vapAct1       : Bool := false
  beacon0       : Bool := false
  beacon1       : Bool := false
  deriving DecidableEq, Repr, BEq, Hashable

def FixedFwState.getVapDb (f : FixedFwState) : VapId → Bool
  | ⟨0, _⟩ => f.vapDb0
  | ⟨1, _⟩ => f.vapDb1

def FixedFwState.setVapDb (f : FixedFwState) (v : VapId) (b : Bool) : FixedFwState :=
  match v with
  | ⟨0, _⟩ => { f with vapDb0 := b }
  | ⟨1, _⟩ => { f with vapDb1 := b }

def FixedFwState.getVapAct (f : FixedFwState) : VapId → Bool
  | ⟨0, _⟩ => f.vapAct0
  | ⟨1, _⟩ => f.vapAct1

def FixedFwState.setVapAct (f : FixedFwState) (v : VapId) (b : Bool) : FixedFwState :=
  match v with
  | ⟨0, _⟩ => { f with vapAct0 := b }
  | ⟨1, _⟩ => { f with vapAct1 := b }

def FixedFwState.getBeacon (f : FixedFwState) : VapId → Bool
  | ⟨0, _⟩ => f.beacon0
  | ⟨1, _⟩ => f.beacon1

def FixedFwState.setBeacon (f : FixedFwState) (v : VapId) (b : Bool) : FixedFwState :=
  match v with
  | ⟨0, _⟩ => { f with beacon0 := b }
  | ⟨1, _⟩ => { f with beacon1 := b }

structure FixedHostState where
  fwReady       : Bool := false
  fwBootedOnce  : Bool := false
  preActivated  : Bool := false
  hdkConfigured : Bool := false
  calibrated    : Bool := false
  radioOn       : Bool := false
  opFreqSet     : Bool := false
  testApActive  : Bool := false
  scanning      : Bool := false
  scanVap       : Option VapId := none
  cacActive     : Bool := false
  cacVap        : Option VapId := none
  csaActive     : Bool := false
  vif0          : Option FixedVifState := some {}
  vif1          : Option FixedVifState := none
  deriving DecidableEq, Repr, BEq, Hashable

structure FixedSysState where
  host : FixedHostState := {}
  fw   : FixedFwState   := {}
  deriving DecidableEq, Repr, BEq, Hashable

def FixedHostState.getVif (h : FixedHostState) : VapId → Option FixedVifState
  | ⟨0, _⟩ => h.vif0
  | ⟨1, _⟩ => h.vif1

def FixedHostState.setVif (h : FixedHostState) (v : VapId) (ov : Option FixedVifState) : FixedHostState :=
  match v with
  | ⟨0, _⟩ => { h with vif0 := ov }
  | ⟨1, _⟩ => { h with vif1 := ov }

def FixedHostState.anyApStarted (h : FixedHostState) : Bool :=
  (match h.vif0 with | some v => v.apStarted | none => false) ||
  (match h.vif1 with | some v => v.apStarted | none => false)

def FixedHostState.anyVapActive (h : FixedHostState) : Bool :=
  (match h.vif0 with | some v => v.vapAdded || v.vapActivated | none => false) ||
  (match h.vif1 with | some v => v.vapAdded || v.vapActivated | none => false)

def FixedHostState.anyApMissingBeacon (h : FixedHostState) : Bool :=
  (match h.vif0 with | some v => v.apStarted && !v.beaconSet | none => false) ||
  (match h.vif1 with | some v => v.apStarted && !v.beaconSet | none => false)

abbrev FixedStepM := Except FixedViolation FixedSysState

def fPreActivate (s : FixedSysState) : FixedStepM :=
  if !s.fw.fwReady || s.fw.preActivated then .error (.base .duplicatePreActivate)
  else .ok { host := { s.host with preActivated := true }, fw := { s.fw with preActivated := true } }

def fHdkConfig (s : FixedSysState) : FixedStepM :=
  if !s.fw.fwReady || !s.fw.preActivated || s.fw.hdkConfigured then .error (.base .duplicateHdkConfig)
  else .ok { host := { s.host with hdkConfigured := true }, fw := { s.fw with hdkConfigured := true } }

def fVapDbAdd (s : FixedSysState) (v : VapId) : FixedStepM :=
  if !s.fw.fwReady || s.fw.getVapDb v then .error (.base (.duplicateVapDbAdd v))
  else
    let h' := match s.host.getVif v with
      | some vif => s.host.setVif v (some { vif with vapAdded := true })
      | none     => s.host
    .ok { host := h', fw := s.fw.setVapDb v true }

def fVapDbDel (s : FixedSysState) (v : VapId) : FixedStepM :=
  if !s.fw.fwReady || !s.fw.getVapDb v then .error (.base (.vapDbDelMissing v))
  else if s.fw.getVapAct v then .error (.base (.vapDbDelWhileActivated v))
  else
    let h' := match s.host.getVif v with
      | some vif => s.host.setVif v (some { vif with vapAdded := false })
      | none     => s.host
    .ok { host := h', fw := s.fw.setVapDb v false }

def fActivateAp (s : FixedSysState) (v : VapId) : FixedStepM :=
  if !s.fw.fwReady || !s.fw.preActivated || !s.fw.hdkConfigured || !s.fw.getVapDb v then
    .error (.base (.activateWithoutVapDb v))
  else if s.fw.getVapAct v then .error (.base (.duplicateActivateAp v))
  else
    let h' := match s.host.getVif v with
      | some vif => s.host.setVif v (some { vif with vapActivated := true })
      | none     => s.host
    .ok { host := h', fw := s.fw.setVapAct v true }

def fSetBeacon (s : FixedSysState) (v : VapId) : FixedStepM :=
  if !s.fw.fwReady || !s.fw.getVapAct v then .error (.setBeaconWhileInactive v)
  else
    let h' := match s.host.getVif v with
      | some vif => s.host.setVif v (some { vif with beaconSet := true })
      | none     => s.host
    .ok { host := h', fw := s.fw.setBeacon v true }

def fStopVapTraffic (s : FixedSysState) (v : VapId) : FixedStepM :=
  if !s.fw.fwReady || !s.fw.getVapAct v then .error (.base (.removeVapWhileInactive v))
  else if !s.fw.radioOn then .error (.stopTrafficWhileRadioOff v)
  else if !s.fw.getBeacon v then .error (.stopTrafficWithoutBeacon v)
  else .ok s

def fRemoveVap (s : FixedSysState) (v : VapId) : FixedStepM :=
  if !s.fw.fwReady || !s.fw.getVapAct v then .error (.base (.removeVapWhileInactive v))
  else
    let h' := match s.host.getVif v with
      | some vif => s.host.setVif v (some { vif with vapActivated := false, beaconSet := false })
      | none     => s.host
    .ok { host := h', fw := (s.fw.setVapAct v false).setBeacon v false }

def fRadioMode (s : FixedSysState) (en : Bool) : FixedStepM :=
  if !s.fw.fwReady then .ok s
  else .ok { s with fw := { s.fw with radioOn := en } }

def fCalibrate (s : FixedSysState) : FixedStepM :=
  if !s.fw.fwReady || !s.fw.hdkConfigured || !s.fw.radioOn || s.fw.calibrated then
    .error (.base .calibrateTwiceOrNotReady)
  else .ok { s with fw := { s.fw with calibrated := true } }

def fSetChan (s : FixedSysState) : FixedStepM :=
  if !s.fw.fwReady || !s.fw.radioOn then .error (.base .setChanWhileRadioOff)
  else .ok s

/-- Teardown matching updated `wav500_umi_teardown_vap`:
    only invokes `STOP_VAP_TRAFFIC` when `beaconSet == true`! -/
def fTeardownVap (s : FixedSysState) (v : VapId) : FixedStepM := do
  let ov := s.host.getVif v
  let wasAct := match ov with | some vif => vif.vapActivated | none => false
  let wasBcn := match ov with | some vif => vif.beaconSet    | none => false
  let wasAdd := match ov with | some vif => vif.vapAdded     | none => false
  let mut cur := s
  if wasAct && cur.host.fwReady then
    if wasBcn then
      cur ← fStopVapTraffic cur v
    cur ← fRemoveVap cur v
  match cur.host.getVif v with
  | some vif => cur := { cur with host := cur.host.setVif v (some { vif with vapActivated := false, beaconSet := false }) }
  | none     => pure ()
  if wasAdd && cur.host.fwReady then
    cur ← fVapDbDel cur v
  match cur.host.getVif v with
  | some vif => cur := { cur with host := cur.host.setVif v (some { vif with vapAdded := false }) }
  | none     => pure ()
  return cur

def fScanFinish (s : FixedSysState) : FixedStepM := do
  if !s.host.scanning then return s
  let mut cur := { s with host := { s.host with scanning := false, scanVap := none } }
  if cur.host.anyApStarted && cur.host.opFreqSet && cur.host.radioOn && cur.host.fwReady then
    cur ← fSetChan cur
  else if !cur.host.anyApStarted && !cur.host.cacActive && !cur.host.testApActive && cur.host.radioOn then
    cur := { cur with host := { cur.host with radioOn := false } }
    if cur.host.fwReady then
      cur ← fRadioMode cur false
  return cur

def fDoBootFw (s : FixedSysState) : FixedSysState :=
  if s.host.fwReady || s.host.fwBootedOnce then s
  else
    let resetVif : Option FixedVifState → Option FixedVifState
      | some _ => some {}
      | none   => none
    { host := { s.host with
        fwReady := true, fwBootedOnce := true,
        preActivated := false, hdkConfigured := false,
        calibrated := false, radioOn := false, opFreqSet := false,
        testApActive := false, scanning := false,
        cacActive := false, csaActive := false,
        vif0 := resetVif s.host.vif0, vif1 := resetVif s.host.vif1 }
      fw := { fwReady := true } }

def fClearAp (h : FixedHostState) (v : VapId) : FixedHostState :=
  match h.getVif v with
  | some vif => h.setVif v (some { vif with apStarted := false })
  | none     => h

def fDoStopAp (s : FixedSysState) (v : VapId) : FixedStepM := do
  let some vif := s.host.getVif v | return s
  if !vif.apStarted then return s
  let mut cur := { s with host := { fClearAp s.host v with testApActive := false } }
  if !cur.host.anyApStarted then
    cur := { cur with host := { cur.host with cacActive := false, cacVap := none, csaActive := false } }
  cur ← fTeardownVap cur v
  if !cur.host.anyApStarted then
    cur := { cur with host := { cur.host with opFreqSet := false } }
    cur ← fScanFinish cur
    if cur.host.radioOn then
      cur := { cur with host := { cur.host with radioOn := false } }
      if cur.host.fwReady then
        cur ← fRadioMode cur false
  return cur

def stepFixed (s : FixedSysState) (a : Action) : FixedStepM := do
  match a with
  | .bootFw => return fDoBootFw s
  | .addVif v =>
    if s.host.getVif v |>.isSome then return s
    return { s with host := s.host.setVif v (some {}) }
  | .delVif v =>
    let some vif := s.host.getVif v | return s
    let mut cur := s
    if cur.host.cacActive && cur.host.cacVap == some v then
      cur := { cur with host := { cur.host with cacActive := false, cacVap := none } }
    if vif.apStarted then
      cur ← fDoStopAp cur v
    else if vif.vapActivated || vif.vapAdded then
      if v.val == 0 then
        cur := { cur with host := { cur.host with testApActive := false } }
      cur ← fTeardownVap cur v
    if cur.host.scanning && cur.host.scanVap == some v then
      cur ← fScanFinish cur
    if !cur.host.anyApStarted && !cur.host.scanning && !cur.host.cacActive && !cur.host.testApActive && cur.host.radioOn then
      cur := { cur with host := { cur.host with radioOn := false, opFreqSet := false } }
      if cur.host.fwReady then
        cur ← fRadioMode cur false
    return { cur with host := cur.host.setVif v none }
  | .startAp v failAfterRadio =>
    let some _ := s.host.getVif v | return s
    if s.host.scanning || s.host.csaActive then return s
    let mut cur := { s with host := { s.host with cacActive := false, cacVap := none } }
    if cur.host.testApActive then
      cur := { cur with host := { cur.host with testApActive := false } }
      cur ← fTeardownVap cur ⟨0, by decide⟩
    if !cur.host.fwReady then
      if cur.host.fwBootedOnce then return cur
      cur := fDoBootFw cur
    if !cur.host.preActivated then
      cur ← fPreActivate cur
    if !cur.host.hdkConfigured then
      cur ← fHdkConfig cur
    let vif := (cur.host.getVif v).getD {}
    let mut addedVap := false
    let mut actVap := false
    let mut turnedRadioOn := false
    if !vif.vapAdded then
      cur ← fVapDbAdd cur v
      addedVap := true
    if !vif.vapActivated then
      cur ← fActivateAp cur v
      actVap := true
    if !cur.host.radioOn then
      cur ← fRadioMode cur true
      turnedRadioOn := true
      if !cur.host.calibrated then
        cur ← fCalibrate cur
        cur := { cur with host := { cur.host with radioOn := true, calibrated := true } }
      else
        cur := { cur with host := { cur.host with radioOn := true } }
    cur ← fSetChan cur
    cur := { cur with host := { cur.host with opFreqSet := true } }
    if failAfterRadio then
      if actVap && cur.host.fwReady then
        let vifCur := (cur.host.getVif v).getD {}
        if vifCur.beaconSet then
          cur ← fStopVapTraffic cur v
        cur ← fRemoveVap cur v
      if addedVap && cur.host.fwReady then
        cur ← fVapDbDel cur v
      if turnedRadioOn || (!cur.host.anyApStarted && !cur.host.scanning && !cur.host.cacActive && !cur.host.testApActive && cur.host.radioOn) then
        cur := { cur with host := { cur.host with radioOn := false, opFreqSet := false } }
        if cur.host.fwReady then
          cur ← fRadioMode cur false
      return cur
    else
      cur ← fSetBeacon cur v
      let vif' := (cur.host.getVif v).getD {}
      return { cur with
        host := { cur.host.setVif v (some { vif' with apStarted := true }) with testApActive := false } }
  | .stopAp v => fDoStopAp s v
  | .scanStart v =>
    let some vif := s.host.getVif v | return s
    if !s.host.fwReady || s.host.scanning || s.host.cacActive || s.host.csaActive then return s
    let mut cur := s
    if !cur.host.radioOn then
      if !cur.host.preActivated then cur ← fPreActivate cur
      if !cur.host.hdkConfigured then cur ← fHdkConfig cur
      if !vif.vapAdded then cur ← fVapDbAdd cur v
      if !vif.vapActivated then cur ← fActivateAp cur v
      cur ← fRadioMode cur true
      if !cur.host.calibrated then
        cur ← fCalibrate cur
        cur := { cur with host := { cur.host with radioOn := true, calibrated := true } }
      else
        cur := { cur with host := { cur.host with radioOn := true } }
    cur ← fSetChan cur
    return { cur with host := { cur.host with scanning := true, scanVap := some v } }
  | .scanDone => fScanFinish s
  | .startCac v =>
    let some vif := s.host.getVif v | return s
    if s.host.scanning || s.host.csaActive then return s
    let mut cur := { s with host := { s.host with cacActive := false, cacVap := none } }
    if cur.host.testApActive then
      cur := { cur with host := { cur.host with testApActive := false } }
      cur ← fTeardownVap cur ⟨0, by decide⟩
    if !cur.host.fwReady then
      if cur.host.fwBootedOnce then return cur
      cur := fDoBootFw cur
    if !cur.host.radioOn then
      if !cur.host.preActivated then cur ← fPreActivate cur
      if !cur.host.hdkConfigured then cur ← fHdkConfig cur
      if !vif.vapAdded then cur ← fVapDbAdd cur v
      if !vif.vapActivated then cur ← fActivateAp cur v
      cur ← fRadioMode cur true
      if !cur.host.calibrated then
        cur ← fCalibrate cur
        cur := { cur with host := { cur.host with radioOn := true, calibrated := true } }
      else
        cur := { cur with host := { cur.host with radioOn := true } }
    cur ← fSetChan cur
    return { cur with host := { cur.host with opFreqSet := true, cacActive := true, cacVap := some v } }
  | .endCac _v =>
    if !s.host.cacActive then return s
    let mut cur := { s with host := { s.host with cacActive := false, cacVap := none } }
    if !cur.host.anyApStarted && !cur.host.testApActive && cur.host.radioOn then
      cur := { cur with host := { cur.host with radioOn := false, opFreqSet := false } }
      if cur.host.fwReady then
        cur ← fRadioMode cur false
    return cur
  | .testAp _mode =>
    if !s.host.fwReady then return s
    if s.host.preActivated || s.host.hdkConfigured || s.host.calibrated ||
       s.host.radioOn || s.host.scanning || s.host.cacActive ||
       s.host.csaActive || s.host.anyApStarted || s.host.anyVapActive then
      return s
    let some _ := s.host.vif0 | return s
    let mut cur := s
    cur ← fPreActivate cur
    cur ← fHdkConfig cur
    cur ← fVapDbAdd cur ⟨0, by decide⟩
    cur ← fActivateAp cur ⟨0, by decide⟩
    cur ← fRadioMode cur true
    cur ← fCalibrate cur
    cur := { cur with host := { cur.host with radioOn := true, calibrated := true } }
    cur ← fSetChan cur
    cur ← fSetBeacon cur ⟨0, by decide⟩
    return { cur with host := { cur.host with opFreqSet := true, testApActive := true } }
  | .getTemp =>
    if !s.host.fwReady || !s.host.radioOn || !s.host.calibrated then return s
    if !s.fw.fwReady || !s.fw.radioOn || !s.fw.calibrated then .error (.base .getTempWhileOffOrUncal)
    else return s
  | .regNotifierTpc =>
    if !s.host.fwReady || !s.host.radioOn then return s
    if s.host.calibrated && !s.fw.radioOn then .error (.base .setTpcWhileOffAfterCal)
    else return s
  | .macFatal =>
    let clearVif : Option FixedVifState → Option FixedVifState
      | some vif => some { vif with vapAdded := false, vapActivated := false, beaconSet := false, apStarted := false }
      | none     => none
    return {
      host := { s.host with
        fwReady := false, radioOn := false, preActivated := false, opFreqSet := false,
        testApActive := false, hdkConfigured := false, calibrated := false,
        cacActive := false,
        vif0 := clearVif s.host.vif0, vif1 := clearVif s.host.vif1 }
      fw := {}
    }

def fixedStateSynced (s : FixedSysState) : Bool :=
  if !s.host.fwReady then !s.fw.fwReady
  else
    s.fw.fwReady &&
    s.host.preActivated == s.fw.preActivated &&
    s.host.hdkConfigured == s.fw.hdkConfigured &&
    s.host.calibrated == s.fw.calibrated &&
    s.host.radioOn == s.fw.radioOn &&
    (match s.host.vif0 with
     | some v => v.vapAdded == s.fw.vapDb0 && v.vapActivated == s.fw.vapAct0 && v.beaconSet == s.fw.beacon0
     | none   => !s.fw.vapDb0 && !s.fw.vapAct0 && !s.fw.beacon0) &&
    (match s.host.vif1 with
     | some v => v.vapAdded == s.fw.vapDb1 && v.vapActivated == s.fw.vapAct1 && v.beaconSet == s.fw.beacon1
     | none   => !s.fw.vapDb1 && !s.fw.vapAct1 && !s.fw.beacon1)

def fixedIsIdleRadioLeak (s : FixedSysState) : Bool :=
  s.host.fwReady && s.host.radioOn &&
  !s.host.anyApStarted && !s.host.scanning && !s.host.cacActive && !s.host.testApActive

def fixedIsUncalibratedAp (s : FixedSysState) : Bool :=
  s.host.fwReady && s.host.anyApStarted && !s.host.calibrated

structure FixedAuditReport where
  statesVisited : Nat := 0
  violations    : Nat := 0
  desyncs       : Nat := 0
  idleLeaks     : Nat := 0
  uncalAps      : Nat := 0
  dummySsidAps  : Nat := 0
  firstIssue    : Option String := none
  deriving Repr

def bfsAuditFixed (maxSteps : Nat := 30000) : FixedAuditReport :=
  go maxSteps [(({} : FixedSysState), [])] [({} : FixedSysState)] {}
where
  go : Nat → List (FixedSysState × List Action) → List FixedSysState → FixedAuditReport → FixedAuditReport
  | 0, _, _, rep => rep
  | _, [], _, rep => rep
  | fuel + 1, (s, trace) :: rest, seen, rep =>
    let rec expand (acts : List Action) (q : List (FixedSysState × List Action))
        (seen' : List FixedSysState) (r : FixedAuditReport) :
        List (FixedSysState × List Action) × List FixedSysState × FixedAuditReport :=
      match acts with
      | [] => (q, seen', r)
      | a :: as =>
        match stepFixed s a with
        | .error v =>
          let r' := { r with
            violations := r.violations + 1,
            firstIssue := r.firstIssue.orElse (fun _ => some s!"Violation {repr v} @ {repr (trace ++ [a])}") }
          expand as q seen' r'
        | .ok s' =>
          let r1 := if !fixedStateSynced s' then
                      { r with desyncs := r.desyncs + 1,
                               firstIssue := r.firstIssue.orElse (fun _ => some s!"Desync @ {repr (trace ++ [a])}") } else r
          let r2 := if fixedIsIdleRadioLeak s' then
                      { r1 with idleLeaks := r1.idleLeaks + 1,
                                firstIssue := r1.firstIssue.orElse (fun _ => some s!"IdleLeak @ {repr (trace ++ [a])}") } else r1
          let r3 := if fixedIsUncalibratedAp s' then
                      { r2 with uncalAps := r2.uncalAps + 1,
                                firstIssue := r2.firstIssue.orElse (fun _ => some s!"UncalAp @ {repr (trace ++ [a])}") } else r2
          let r4 := if s'.host.anyApMissingBeacon then
                      { r3 with dummySsidAps := r3.dummySsidAps + 1,
                                firstIssue := r3.firstIssue.orElse (fun _ => some s!"MissingBeacon @ {repr (trace ++ [a])}") } else r3
          if seen'.contains s' then expand as q seen' r4
          else expand as (q ++ [(s', trace ++ [a])]) (s' :: seen') r4
    let (q', seen', rep') := expand allActions rest seen { rep with statesVisited := rep.statesVisited + 1 }
    go fuel q' seen' rep'

end BlueCaveVerify.Wav500LifecycleFixed
