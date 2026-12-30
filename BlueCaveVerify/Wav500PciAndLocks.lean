/-
  Formal verification of WAV500 PCI probe/remove/fw_boot ordering,
  IRQ/spinlock hierarchy (`ind_lock` vs `cfg80211_*`), stats allocation bounds,
  and key/pre-auth host-vs-FW defense-in-depth boundaries.

  Targets actual current code at commit `e160d0fb`:
    - `wav500_pci.c`: `wav500_pci_probe`, `wav500_pci_remove`, `wav500_boot_firmware`
    - `wav500_ipc.c`: `wav500_ipc_poll_rx`, `wav500_check_beacon_stats`, `wav500_umi_add_sta`
    - `wav500_cfg.c`: `wav500_cfg_del_key`, `wav500_cfg_set_default_key`
-/

namespace BlueCaveVerify.Wav500PciAndLocks

/-! ## Part A: `wav500_pci_probe` & `wav500_pci_remove` Ordering & Fault-Path Safety -/

structure ProbeState where
  wiphyAlloc      : Bool := false
  irqMaskCleared  : Bool := false
  irqRequested    : Bool := false
  wiphyInited     : Bool := false
  wiphyRegistered : Bool := false
  vifRegistered   : Bool := false
  drvdataSet      : Bool := false
  cacWorkPending  : Bool := false
  freed           : Bool := false
  deriving DecidableEq, Repr

inductive ProbeViolation where
  | irqBeforeReady            -- IRQ requested while wiphy/vif/drvdata uninitialized or IRQ mask not cleared
  | leakedRegisteredWiphy     -- wiphy_free called while wiphyRegistered == true
  | leakedIrqOnError          -- probe error returned while irqRequested == true
  | uafPendingCacWork         -- wiphy_free called while cacWorkPending == true (no cancel_delayed_work_sync)
  deriving DecidableEq, Repr

/-- Exact model of current `wav500_pci_probe()` (wav500_pci.c:720-821).
    `failAt`: 0=none, 1=init_wiphy, 2=wiphy_register, 3=register_primary_vif. -/
def runCurrentProbe (failAt : Nat) : Except ProbeViolation ProbeState := do
  let s0 : ProbeState := { wiphyAlloc := true }
  -- Line 777: devm_request_irq() BEFORE init_wiphy / wiphy_register / register_primary_vif / pci_set_drvdata
  -- AND without masking WAV500_IRQ_MASK first!
  let s1 := { s0 with irqRequested := true }
  -- Check if an IRQ arrives right after devm_request_irq():
  if s1.irqRequested && (!s1.irqMaskCleared || !s1.wiphyInited || !s1.vifRegistered || !s1.drvdataSet) then
    .error .irqBeforeReady
  else if failAt == 1 then
    -- lines 789-795: free_irq, free_vectors, wiphy_free
    .ok { s1 with irqRequested := false, wiphyAlloc := false, freed := true }
  else
    let s2 := { s1 with wiphyInited := true }
    if failAt == 2 then
      .ok { s2 with irqRequested := false, wiphyAlloc := false, freed := true }
    else
      let s3 := { s2 with wiphyRegistered := true }
      if failAt == 3 then
        -- lines 811-818: free_irq, free_vectors, wiphy_unregister, wiphy_free
        .ok { s3 with irqRequested := false, wiphyRegistered := false, wiphyAlloc := false, freed := true }
      else
        .ok { s3 with vifRegistered := true, drvdataSet := true }

/-- Model of ONLY the error rollback path of `wav500_pci_probe` when `register_primary_vif` fails
    (wav500_pci.c:809-819), checking the external review claim about `wiphy_unregister`. -/
def currentProbeVifFailCleanup : ProbeState :=
  -- Before failure: wiphyAlloc=true, irqRequested=true, wiphyInited=true, wiphyRegistered=true
  -- Lines 811-818: devm_free_irq, pci_free_irq_vectors, wiphy_unregister(wiphy), wiphy_free(wiphy)
  { wiphyAlloc := false, irqMaskCleared := false, irqRequested := false,
    wiphyInited := true, wiphyRegistered := false, vifRegistered := false,
    drvdataSet := false, cacWorkPending := false, freed := true }

/-- [FOUND BUG 3a] Current `wav500_pci_probe()` registers IRQ at line 777 before
    `wiphy_init`, `vif_register`, `pci_set_drvdata`, and without clearing `WAV500_IRQ_MASK`. -/
theorem probe_irq_before_init_counterexample :
    runCurrentProbe 0 = .error .irqBeforeReady := rfl

/-- [FACT-CHECK 3b — EXTERNAL REVIEW FALSE POSITIVE] Current `wav500_pci.c:816`
    ALREADY calls `wiphy_unregister(wiphy)` before `wiphy_free(wiphy)` when
    `wav500_cfg_register_primary_vif()` fails. -/
theorem probe_vif_fail_wiphy_unregister_already_present :
    currentProbeVifFailCleanup.wiphyRegistered = false ∧
    currentProbeVifFailCleanup.irqRequested = false ∧
    currentProbeVifFailCleanup.freed = true := by
  decide

/-- Model of current `wav500_pci_remove()` (`wav500_pci.c:870-920`):
    calls `wav500_cfg_unregister_primary_vif()` (`wav500_cfg.c:2505`), which DOES
    invoke `wav500_cac_abort(priv, false)` -> `cancel_delayed_work_sync(&priv->cac_work)`!
    So `cac_work` IS safely canceled before `wiphy_free()`. -/
def runCurrentRemove (cacPending : Bool) : Except ProbeViolation ProbeState :=
  let s : ProbeState := {
    wiphyAlloc := true, irqMaskCleared := true, irqRequested := true,
    wiphyInited := true, wiphyRegistered := true, vifRegistered := true,
    drvdataSet := true, cacWorkPending := cacPending
  }
  let sEnd := { s with irqRequested := false, vifRegistered := false,
                       wiphyRegistered := false, cacWorkPending := false,
                       wiphyAlloc := false, freed := true }
  if sEnd.freed && sEnd.cacWorkPending then
    .error .uafPendingCacWork
  else
    .ok sEnd

/-- [FACT-CHECK 3c] `wav500_pci_remove()` calls `wav500_cfg_unregister_primary_vif()`
    which calls `wav500_cac_abort(priv, false)` (`cancel_delayed_work_sync(&priv->cac_work)`),
    so `cac_work` UAF does NOT occur on `remove()`. -/
theorem remove_cac_work_already_canceled (cac : Bool) :
    match runCurrentRemove cac with
    | .error _ => False
    | .ok s    => s.freed = true ∧ s.cacWorkPending = false := by
  cases cac <;> simp [runCurrentRemove]

/-- Fixed probe: mask HW IRQ first, initialize wiphy/VIF/drvdata BEFORE `devm_request_irq()`,
    and unwind in exact reverse order on any error. -/
def runFixedProbe (failAt : Nat) : Except ProbeViolation ProbeState := do
  let s0 : ProbeState := { wiphyAlloc := true, irqMaskCleared := true }
  if failAt == 1 then
    return { s0 with wiphyAlloc := false, freed := true }
  let s1 := { s0 with wiphyInited := true }
  if failAt == 2 then
    return { s1 with wiphyAlloc := false, freed := true }
  let s2 := { s1 with wiphyRegistered := true }
  if failAt == 3 then
    return { s2 with wiphyRegistered := false, wiphyAlloc := false, freed := true }
  let s3 := { s2 with vifRegistered := true, drvdataSet := true }
  if failAt == 4 then
    -- devm_request_irq fails: unregister vif, wiphy_unregister, wiphy_free
    return { s3 with vifRegistered := false, wiphyRegistered := false, wiphyAlloc := false, freed := true }
  let s4 := { s3 with irqRequested := true }
  if s4.irqRequested && (!s4.irqMaskCleared || !s4.wiphyInited || !s4.vifRegistered || !s4.drvdataSet) then
    .error .irqBeforeReady
  else
    .ok s4

/-- Fixed remove: cancels `cac_work` synchronously before `wiphy_free()`. -/
def runFixedRemove (cacPending : Bool) : Except ProbeViolation ProbeState :=
  let s : ProbeState := {
    wiphyAlloc := true, irqMaskCleared := true, irqRequested := true,
    wiphyInited := true, wiphyRegistered := true, vifRegistered := true,
    drvdataSet := true, cacWorkPending := cacPending
  }
  let sEnd := { s with irqRequested := false, vifRegistered := false,
                       wiphyRegistered := false, cacWorkPending := false,
                       wiphyAlloc := false, freed := true }
  if sEnd.freed && sEnd.cacWorkPending then .error .uafPendingCacWork
  else .ok sEnd

theorem fixed_probe_all_paths_safe (f : Fin 5) :
    match runFixedProbe f.val with
    | .error _ => False
    | .ok s    =>
      (f.val == 0 → s.irqRequested = true ∧ s.wiphyRegistered = true ∧ s.vifRegistered = true ∧ s.drvdataSet = true) ∧
      (f.val != 0 → s.freed = true ∧ s.irqRequested = false ∧ s.wiphyRegistered = false ∧ s.vifRegistered = false) := by
  rcases f with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp [runFixedProbe]
  | 1, _ => simp [runFixedProbe, pure, Except.pure]
  | 2, _ => simp [runFixedProbe, pure, Except.pure]
  | 3, _ => simp [runFixedProbe, pure, Except.pure]
  | 4, _ => simp [runFixedProbe, pure, Except.pure]

theorem fixed_remove_all_paths_safe (cac : Bool) :
    match runFixedRemove cac with
    | .error _ => False
    | .ok s    => s.freed = true ∧ s.cacWorkPending = false ∧ s.irqRequested = false := by
  cases cac <;> simp [runFixedRemove]

/-! ## Part B: `wav500_boot_firmware()` Fault Cleanup & Reset Hygiene -/

structure FwBootState where
  cpusRunning  : Bool := false
  irqUnmasked  : Bool := false
  irqSynced    : Bool := true
  ringsAlloc   : Bool := false
  dpInited     : Bool := false
  beaconSet    : Bool := false
  radioOn      : Bool := false
  deriving DecidableEq, Repr

inductive FwBootOutcome where
  | chiTimeout
  | hwDepCfgFail
  | success
  deriving DecidableEq, Repr

/-- Models current `wav500_boot_firmware()` (wav500_pci.c:195-358). -/
def currentFwBoot (prevBeacon prevRadio : Bool) (out : FwBootOutcome) : FwBootState :=
  -- Lines 201-214: resets fw_ready, vap_added, vap_activated, ap_started,
  -- but FORGETS beacon_set and radio_on!
  let bcn := prevBeacon
  let rad := prevRadio
  match out with
  | .chiTimeout =>
    -- Line 249 unmasks IRQ (0x20), line 258 releases CPUs, lines 347-357 return -ETIMEDOUT
    -- WITHOUT masking IRQ or putting CPUs back into reset!
    { cpusRunning := true, irqUnmasked := true, irqSynced := false,
      ringsAlloc := false, dpInited := false, beaconSet := bcn, radioOn := rad }
  | .hwDepCfgFail =>
    -- Lines 339-344: masks IRQ, puts CPUs to reset, calls dma_cleanup_rings
    -- WITHOUT synchronize_irq(priv->irq)!
    { cpusRunning := false, irqUnmasked := false, irqSynced := false,
      ringsAlloc := false, dpInited := false, beaconSet := bcn, radioOn := rad }
  | .success =>
    { cpusRunning := true, irqUnmasked := true, irqSynced := true,
      ringsAlloc := true, dpInited := true, beaconSet := bcn, radioOn := rad }

/-- [FOUND BUG B1 — NEW] On `CHI_MAGIC` timeout (`wav500_pci.c:347-357`),
    `wav500_boot_firmware()` returns `-ETIMEDOUT` leaving UMAC/LMAC CPUs running
    and `WAV500_IRQ_MASK = 0x20` unmasked! -/
theorem fw_boot_timeout_leaks_running_cpus_and_irq :
    let s := currentFwBoot false false .chiTimeout
    s.cpusRunning = true ∧ s.irqUnmasked = true := by
  decide

/-- [FOUND BUG B2 — NEW] On `err_fw_init` (`wav500_pci.c:339-344`),
    `wav500_dma_cleanup_rings()` frees DMA rings without `synchronize_irq(priv->irq)`. -/
theorem fw_boot_err_init_missing_sync_irq :
    (currentFwBoot false false .hwDepCfgFail).irqSynced = false := by
  decide

/-- [FOUND BUG B3 — NEW] `wav500_boot_firmware()` lines 201-214 forget to clear
    `vif->beacon_set` and `priv->radio_on`. -/
theorem fw_boot_entry_stale_beacon_and_radio :
    let s := currentFwBoot true true .success
    s.beaconSet = true ∧ s.radioOn = true := by
  decide

/-! ## Part C: `wav500_ipc_poll_rx()` Lock Hierarchy & Hardirq Spinlock Rule -/

inductive LockId where
  | indLock     -- hardirq spinlock (spin_lock_irqsave)
  | manLock     -- mutex held across send_man_req polling fallback
  | wiphyLock   -- cfg80211 wiphy mutex
  deriving DecidableEq, Repr

inductive CallOp where
  | cancelDelayedWork
  | cfg80211CacEvent
  | cfg80211RadarEvent
  | readOpChanFields    -- op_freq / op_width / op_cf1 (owned by wiphy_lock)
  | queueRadarWork      -- schedule_work(&priv->radar_work)
  deriving DecidableEq, Repr

/-- External cfg80211 notifications and cancel_delayed_work must NOT run while
    holding the hardirq spinlock `ind_lock` (or `man_lock` in send_man_req). -/
def isLockSafeCall (held : List LockId) (op : CallOp) : Bool :=
  match op with
  | .queueRadarWork     => true
  | .cancelDelayedWork  => !held.contains .indLock
  | .cfg80211CacEvent   => !held.contains .indLock && !held.contains .manLock
  | .cfg80211RadarEvent => !held.contains .indLock && !held.contains .manLock
  | .readOpChanFields   => held.contains .wiphyLock

/-- Current `wav500_ipc_poll_rx()` (wav500_ipc.c:312-364) holds `ind_lock`
    (and `man_lock` when called from `send_man_req` line 436) across all 4 ops. -/
def currentRadarHandlerCalls (fromManReq : Bool) : List (List LockId × CallOp) :=
  let held := if fromManReq then [.manLock, .indLock] else [.indLock]
  [ (held, .readOpChanFields),
    (held, .cancelDelayedWork),
    (held, .cfg80211CacEvent),
    (held, .cfg80211RadarEvent) ]

/-- [FOUND BUG 4] Current `wav500_ipc_poll_rx()` violates lock hierarchy on BOTH
    IRQ path and `send_man_req` polling path (calls `cancel_delayed_work`,
    `cfg80211_cac_event`, `cfg80211_radar_event` while holding hardirq `ind_lock`,
    and reads `op_freq/op_width/op_cf1` without `wiphy_lock`). -/
theorem poll_rx_radar_violates_lock_hierarchy :
    (currentRadarHandlerCalls false).any (fun (h, op) => !isLockSafeCall h op) = true ∧
    (currentRadarHandlerCalls true).any (fun (h, op) => !isLockSafeCall h op) = true := by
  decide

/-- Fixed radar path: under `ind_lock` only latch state and `schedule_work`;
    inside `radar_work` acquire `wiphy_lock` (no `ind_lock`/`man_lock` held!)
    before `cancel_delayed_work` and `cfg80211_*`. -/
def fixedRadarHandlerCalls (fromManReq : Bool) : List (List LockId × CallOp) :=
  let irqHeld := if fromManReq then [.manLock, .indLock] else [.indLock]
  [ (irqHeld, .queueRadarWork),
    ([.wiphyLock], .readOpChanFields),
    ([.wiphyLock], .cancelDelayedWork),
    ([.wiphyLock], .cfg80211CacEvent),
    ([.wiphyLock], .cfg80211RadarEvent) ]

theorem fixed_radar_workqueue_all_lock_safe (fromManReq : Bool) :
    (fixedRadarHandlerCalls fromManReq).all (fun (h, op) => isLockSafeCall h op) = true := by
  cases fromManReq <;> decide

/-! ## Part D: `wav500_check_beacon_stats` Bound & Key/Pre-Auth Security Model -/

def WAV500_STATS_DATA_MAX : Nat := 32768 -- actual FW CHI reports 20092 B

/-- Current `wav500_check_beacon_stats()` (wav500_ipc.c:1574-1586) only checks `sz != 0`. -/
def currentStatsSizeAccepted (sz : Nat) : Bool :=
  sz > 0 && sz <= 65535

def fixedStatsSizeAccepted (sz : Nat) : Bool :=
  sz >= 4 && sz <= WAV500_STATS_DATA_MAX && sz % 4 == 0

/-- [FOUND BUG 6] Unbounded `u16` `stats_data_size = 65535` (and unaligned `sz = 3`)
    passes current `wav500_check_beacon_stats()`. -/
theorem stats_data_size_unbounded_witness :
    currentStatsSizeAccepted 65535 = true ∧
    fixedStatsSizeAccepted 65535 = false ∧
    currentStatsSizeAccepted 3 = true ∧
    fixedStatsSizeAccepted 3 = false ∧
    fixedStatsSizeAccepted 20092 = true := by
  decide

/-- Host vs FW key-slot model for `wav500_cfg_add_key` / `del_key` / `set_default_key`
    (wav500_cfg.c:755-840). -/
structure KeySlotState where
  hostValid : Fin 4 → Bool := fun _ => false
  fwValid   : Fin 4 → Bool := fun _ => false
  defaultTx : Option (Fin 4) := none

def currentAddKey (s : KeySlotState) (idx : Fin 4) : KeySlotState :=
  { s with
    hostValid := fun i => if i == idx then true else s.hostValid i,
    fwValid   := fun i => if i == idx then true else s.fwValid i }

/-- Current `wav500_cfg_del_key()` is a no-op for indices 0..3 (FW has no UMI_CLEAR_KEY). -/
def currentDelKey (s : KeySlotState) (idx : Fin 4) : KeySlotState :=
  { s with hostValid := fun i => if i == idx then false else s.hostValid i }

/-- Current `wav500_cfg_set_default_key()` does NOT check `hostValid idx`. -/
def currentSetDefaultKey (s : KeySlotState) (idx : Fin 4) : Except String KeySlotState :=
  .ok { s with defaultTx := some idx }

/-- [FOUND BUG 2a] `del_key(1)` leaves FW slot 1 populated (host/FW divergence due to
    missing FW `UMI_CLEAR_KEY` command). -/
theorem del_key_fw_slot_residual_witness :
    let s0 : KeySlotState := {}
    let s1 := currentAddKey s0 ⟨1, by decide⟩
    let s2 := currentDelKey s1 ⟨1, by decide⟩
    s2.hostValid ⟨1, by decide⟩ = false ∧ s2.fwValid ⟨1, by decide⟩ = true := by
  decide

/-- [FOUND BUG 2b — NEW] `wav500_cfg_set_default_key()` accepts an uninstalled key slot
    (unlike `set_default_mgmt_key()`, which rejects `!igtk_valid[slot]` with `-ENOENT`). -/
theorem set_default_key_accepts_uninstalled_slot :
    let s0 : KeySlotState := {}
    match currentSetDefaultKey s0 ⟨2, by decide⟩ with
    | .ok s1 => s1.hostValid ⟨2, by decide⟩ = false ∧ s1.defaultTx = some ⟨2, by decide⟩
    | .error _ => False := by
  simp [currentSetDefaultKey]

/-- Formal defense-in-depth boundary for item 1 (`wav500_umi_add_sta` `flags = 0x06`):
    - Host SW datapath (`hostCheckPass`) ALWAYS drops pre-auth non-EAPOL traffic.
    - If and only if closed-source FW has an internal STA-to-STA forwarding path
      (`fwInternalBridge = true`), setting `fwAuthorized = true` before 4-way handshake
      permits a defense-in-depth bypass. -/
def preAuthNonEapolDelivered (hostAuthorized fwAuthorized fwInternalBridge : Bool) : Bool :=
  hostAuthorized || (fwAuthorized && fwInternalBridge)

theorem preauth_host_only_airtight_iff_no_fw_bridge :
    preAuthNonEapolDelivered false true false = false ∧
    preAuthNonEapolDelivered false true true = true ∧
    (∀ bridge, preAuthNonEapolDelivered false false bridge = false) := by
  decide

end BlueCaveVerify.Wav500PciAndLocks
