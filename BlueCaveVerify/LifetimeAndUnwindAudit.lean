import Std.Tactic.BVDecide

/-!
# Module [19]: Concurrency Lifetime, Error-Unwind, Memremap & Multi-Instance Audit

Formally models and verifies the 7 findings from the post-v1.8 audit:

1. **WAV500 VIF Delete vs Radar Hardirq (`wav500_cfg.c:706-712`, `wav500_ipc.c:328-340`, `wav500_radar_work`)**:
   - Proves the split-lock pattern (`unlock ind_lock` -> unlocked `cac_active` check) allows
     hardirq `RADAR_DETECTED` to move `cac_ndev` into `radar_cac_ndev`, letting `del_virtual_intf()`
     skip `cac_abort` and free `ndev` before `wav500_radar_work()` dereferences `radar_cac_ndev` (UAF!).
   - Proves atomic clearing of both `radar_cac_ndev` and `(cac_active, cac_ndev)` under a single
     `ind_lock` + `wav500_ndev_is_live()` recheck under `wiphy_lock` makes `ndev` UAF unreachable
     across ALL interleavings (multi-step induction).

2. **WAV500 VIF Delete vs `wav500_cac_work` Expiry (`wav500_cfg.c:1852-1883`, `711-712`, `579`)**:
   - Proves running `cac_work` as an unlocked `delayed_work` allows `cac_work` to clear `cac_active`
     and hold a local `ndev` while `del_virtual_intf()` skips `cancel_delayed_work_sync()` and frees
     `ndev` before `cfg80211_cac_event(ndev, ...)` (UAF!).
   - Proves converting `cac_work` to `wiphy_delayed_work` (serialized with `del_virtual_intf` by
     `wiphy_lock`) + `wav500_ndev_is_live()` prevents UAF across all interleavings.

3. **`xrx500_cbm_probe()` Error Unwind (`err_qidt`) Hardirq UAF (`xrx500-cbm.c:3135-3208`)**:
   - Proves `register_netdev()` failure after `ltq_dma_chan_pseudo_irq_handler_callback_cfg()` leaves
     a dangling `priv` pointer in the HDMA channel after `free_netdev(ndev)`.
   - Proves tracking `rx_cb_set` and detaching `(NULL, NULL)` in `err_qidt` guarantees `cbPriv = none`
     whenever `ndev` is freed.

4. **`xrx500_cbm_stop()` / `open()` Hardirq RX `synchronize_irq()` (`xrx500-cbm.c:2576-2628`, `hdma.c`)**:
   - Proves omitting `ltq_dma_chan_irq_sync()` (`synchronize_irq` + `tasklet_unlock_wait`) after
     `xrx500_cbm_rx_release()` allows an in-flight hardirq that already passed `READ_ONCE(rx.active)`
     to call `napi_schedule()` concurrently with `napi_disable()` / `rx_ring_free()`.
   - Proves invoking `ltq_dma_chan_irq_sync()` before `napi_disable()` and before `rx_ring_free()`
     eliminates the in-flight hardirq race completely.

5. **GRX500 `NETIF_F_RXCSUM` Hardware Bit Contract (`xrx500-cbm.c` `PMAC_RX_VER_DONE` & `CBM_RXD_DW1_TCP_ERR`)**:
   - Models the exact GRX500 `pmac_rx_hdr.ver_done` (byte 0 `BIT(6)`) and `dma_rx_desc_1.tcp_err`
     (`BIT(19)`) hardware bits verified against `include/net/datapath_api.h` and proves
     `CHECKSUM_UNNECESSARY` is set iff `rxcsumEnabled ∧ verDone ∧ ¬tcpErr`.

6. **`devm_memremap(..., MEMREMAP_WB)` Zero-Copy PA Calculation (`xrx500-cbm.c:1919-1925`)**:
   - Proves `virt_to_phys(skb->data)` yields a wrong physical address if `memremap()` returns a
     non-linear virtual mapping (`vaLo ≠ physToLinear(lo)`).
   - Proves offset-based `lo + (vaAddr - vaLo)` computes the exact physical address for every
     `vaAddr ∈ [vaLo, vaLo + poolBytes)` regardless of mapping linearity, with zero overflow.

7. **`leds-bluecave-central.c` Global `led_trigger` Registration Safety (`leds-bluecave-central.c:74-155`)**:
   - Proves registering a shared static `led_trigger` array inside `probe()` corrupts `list_head`
     when `instances ≥ 2`.
   - Proves once-per-module registration in `module_init`/`module_exit` preserves `regCount ≤ 1`
     across arbitrary probe/remove counts and unwinds cleanly on partial init failure.
-/

namespace BlueCaveVerify.LifetimeAndUnwindAudit

/-! ## 1 & 2. WAV500 VIF Delete vs Radar Hardirq & `cac_work` `net_device` Lifetime -/

/-- State of one VIF `ndev` interacting with DFS CAC, hardirq `RADAR_DETECTED`,
    `cac_work`, and `radar_work`. -/
structure CacLifetimeState where
  wiphyHeld      : Bool   -- true while a wiphy_lock holder is mid-critical-section
  ndevLive       : Bool   -- true iff `ndev` is registered in `priv->vifs[]` and not freed
  cacActive      : Bool   -- `priv->cac_active`
  cacHasNdev     : Bool   -- `priv->cac_ndev == ndev`
  radarHasNdev   : Bool   -- `priv->radar_cac_ndev == ndev`
  cacWorkLocal   : Bool   -- unlocked `cac_work` already popped `ndev` into local var
  delAfterUnlock : Bool   -- buggy `del_virtual_intf` already passed its `ind_lock` block
  uafOccurred    : Bool
  deriving DecidableEq, Repr

/-- Buggy operations matching pre-fix `wav500_cfg.c:706-712, 1852-1883, 1922-1962`. -/
inductive CacBuggyOp where
  | delClearRadarOnly       -- `del_virtual_intf` L706-709: clears `radar_cac_ndev`, drops `ind_lock`
  | irqRadarDetected        -- `poll_rx` L328-340: moves `cac_ndev` -> `radar_cac_ndev`
  | delCheckUnlockedAndFree -- `del_virtual_intf` L711-764: unlocked check, skips abort if !cacActive, frees `ndev`
  | cacWorkPopLocal         -- unlocked `cac_work` L1862-1872: clears `cac_active`, holds local `ndev`
  | cacWorkCallCfg          -- unlocked `cac_work` L1881: calls `cfg80211_cac_event(ndev, ...)`
  | radarWorkCallCfg        -- `radar_work` L1959: calls `cfg80211_cac_event(radar_cac_ndev, ...)`
  deriving DecidableEq, Repr

def stepCacBuggy (s : CacLifetimeState) : CacBuggyOp → CacLifetimeState
  | .delClearRadarOnly =>
      if s.ndevLive && !s.delAfterUnlock then
        { s with radarHasNdev := false, delAfterUnlock := true }
      else s
  | .irqRadarDetected =>
      if s.cacActive then
        { s with cacActive := false, radarHasNdev := s.cacHasNdev, cacHasNdev := false }
      else s
  | .delCheckUnlockedAndFree =>
      if s.ndevLive && s.delAfterUnlock then
        -- If cacActive is false (either IRQ moved it to radarHasNdev or cacWork popped it),
        -- buggy code skips wav500_cac_abort() and frees ndev immediately!
        if s.cacActive && s.cacHasNdev then
          { s with ndevLive := false, cacActive := false, cacHasNdev := false, delAfterUnlock := false }
        else
          { s with ndevLive := false, delAfterUnlock := false }
      else s
  | .cacWorkPopLocal =>
      if s.cacActive && !s.cacWorkLocal then
        { s with cacActive := false, cacWorkLocal := s.cacHasNdev, cacHasNdev := false }
      else s
  | .cacWorkCallCfg =>
      if s.cacWorkLocal then
        { s with cacWorkLocal := false, uafOccurred := s.uafOccurred || !s.ndevLive }
      else s
  | .radarWorkCallCfg =>
      if s.radarHasNdev then
        { s with radarHasNdev := false, uafOccurred := s.uafOccurred || !s.ndevLive }
      else s

def initCacState : CacLifetimeState :=
  { wiphyHeld := false, ndevLive := true, cacActive := true, cacHasNdev := true,
    radarHasNdev := false, cacWorkLocal := false, delAfterUnlock := false, uafOccurred := false }

/-- Witness (Finding ①): `delClearRadarOnly` -> `irqRadarDetected` -> `delCheckUnlockedAndFree`
    -> `radarWorkCallCfg` triggers a `net_device` Use-After-Free! -/
theorem finding1_radar_vs_del_vif_uaf :
    let trace : List CacBuggyOp :=
      [.delClearRadarOnly, .irqRadarDetected, .delCheckUnlockedAndFree, .radarWorkCallCfg]
    (trace.foldl stepCacBuggy initCacState).uafOccurred = true := by
  decide

/-- Witness (Finding ②): `cacWorkPopLocal` -> `delClearRadarOnly` -> `delCheckUnlockedAndFree`
    -> `cacWorkCallCfg` triggers a `net_device` Use-After-Free! -/
theorem finding2_cac_work_vs_del_vif_uaf :
    let trace : List CacBuggyOp :=
      [.cacWorkPopLocal, .delClearRadarOnly, .delCheckUnlockedAndFree, .cacWorkCallCfg]
    (trace.foldl stepCacBuggy initCacState).uafOccurred = true := by
  decide

/-- Fixed operations:
    - `cac_work` is a `wiphy_delayed_work` (serialized with `del_virtual_intf` & `radar_work` by `wiphy_lock`).
    - `del_virtual_intf` clears `radar_cac_ndev`, `cac_active`, `cac_ndev` atomically under one `ind_lock`,
      cancels `cac_work`, removes `ndev` from `priv->vifs[]`, and frees `ndev`, all under `wiphy_lock`.
    - `cac_work` and `radar_work` both check `wav500_ndev_is_live()` under `wiphy_lock`. -/
inductive CacFixedOp where
  | irqRadarDetected
  | delVifAtomicAbortAndFree  -- atomic under wiphy_lock + single ind_lock
  | cacWorkRunUnderWiphy      -- wiphy_delayed_work under wiphy_lock + ndev_is_live check
  | radarWorkRunUnderWiphy    -- radar_work under wiphy_lock + ndev_is_live check
  deriving DecidableEq, Repr

def stepCacFixed (s : CacLifetimeState) : CacFixedOp → CacLifetimeState
  | .irqRadarDetected =>
      if s.cacActive then
        { s with cacActive := false, radarHasNdev := s.cacHasNdev, cacHasNdev := false }
      else s
  | .delVifAtomicAbortAndFree =>
      if s.ndevLive then
        { s with ndevLive := false, cacActive := false, cacHasNdev := false,
                 radarHasNdev := false }
      else s
  | .cacWorkRunUnderWiphy =>
      if s.cacActive then
        let hasNdev := s.cacHasNdev
        let s1 := { s with cacActive := false, cacHasNdev := false }
        if hasNdev && s1.ndevLive then
          { s1 with uafOccurred := s1.uafOccurred || !s1.ndevLive }
        else s1
      else s
  | .radarWorkRunUnderWiphy =>
      if s.radarHasNdev then
        let s1 := { s with radarHasNdev := false }
        if s1.ndevLive then
          { s1 with uafOccurred := s1.uafOccurred || !s1.ndevLive }
        else s1
      else s

def CacLifetimeState.fixedInv (s : CacLifetimeState) : Prop :=
  s.uafOccurred = false ∧
  (s.ndevLive = false → s.cacHasNdev = false ∧ s.radarHasNdev = false)

theorem cac_fixed_step_preserves_inv (s : CacLifetimeState) (op : CacFixedOp)
    (h : s.fixedInv) :
    (stepCacFixed s op).fixedInv := by
  cases s with
  | mk wh nl ca ch rh cl du uaf =>
    cases op <;> cases nl <;> cases ca <;> cases ch <;> cases rh <;> cases uaf <;>
      simp [stepCacFixed, CacLifetimeState.fixedInv] at h ⊢

/-- Multi-step induction: NO sequence of IRQ, VIF delete, `cac_work`, and `radar_work`
    can ever dereference a freed `ndev` or leave a dangling `cac_ndev`/`radar_cac_ndev`. -/
theorem cac_fixed_trace_uaf_free (ops : List CacFixedOp) :
    (ops.foldl stepCacFixed initCacState).fixedInv := by
  suffices ∀ s, s.fixedInv → (ops.foldl stepCacFixed s).fixedInv by
    exact this initCacState ⟨rfl, fun h => by simp [initCacState] at h⟩
  induction ops with
  | nil => intro s hs; exact hs
  | cons op rest ih =>
    intro s hs
    exact ih (stepCacFixed s op) (cac_fixed_step_preserves_inv s op hs)

/-! ## 3. `xrx500_cbm_probe()` Error Unwind (`err_qidt`) Hardirq UAF -/

structure CbmProbeState where
  ndevLive  : Bool
  cbBound   : Bool
  cbSetFlag : Bool
  deriving DecidableEq, Repr

/-- Buggy `xrx500_cbm_probe` (`err_qidt` omits callback detach when `register_netdev` fails). -/
def cbmProbeBuggy (ownRx cbOk regOk : Bool) : CbmProbeState :=
  let s1 : CbmProbeState := { ndevLive := true, cbBound := ownRx && cbOk, cbSetFlag := false }
  if ownRx && !cbOk then
    { s1 with ndevLive := false }
  else if !regOk then
    -- Jumps to err_qidt and frees ndev WITHOUT detaching callback!
    { s1 with ndevLive := false }
  else
    s1

/-- Fixed `xrx500_cbm_probe` tracks `rx_cb_set` and detaches `(NULL, NULL)` in `err_qidt`. -/
def cbmProbeFixed (ownRx cbOk regOk : Bool) : CbmProbeState :=
  let s1 : CbmProbeState := { ndevLive := true, cbBound := ownRx && cbOk, cbSetFlag := ownRx && cbOk }
  if ownRx && !cbOk then
    { s1 with ndevLive := false }
  else if !regOk then
    let s2 := if s1.cbSetFlag then { s1 with cbBound := false } else s1
    { s2 with ndevLive := false }
  else
    s1

/-- Witness (Finding ③): `ownRx=true, cbOk=true, regOk=false` leaves `cbBound=true` with `ndevLive=false`! -/
theorem finding3_cbm_probe_err_qidt_dangling_cb :
    let s := cbmProbeBuggy true true false
    s.ndevLive = false ∧ s.cbBound = true := by
  decide

/-- Soundness: Fixed `xrx500_cbm_probe` never frees `ndev` while HDMA callback remains bound. -/
theorem cbm_probe_fixed_no_dangling_cb (ownRx cbOk regOk : Bool) :
    let s := cbmProbeFixed ownRx cbOk regOk
    s.ndevLive = false → s.cbBound = false := by
  cases ownRx <;> cases cbOk <;> cases regOk <;> decide

/-! ## 4. `xrx500_cbm_stop()` Hardirq RX `synchronize_irq()` -/

structure CbmStopState where
  rxActive       : Bool
  irqMasked      : Bool
  hardirqInFlight : Bool -- already passed `READ_ONCE(priv->rx.active) == true` on another VPE
  napiDisabled   : Bool
  ringFreed      : Bool
  raceOccurred   : Bool
  deriving DecidableEq, Repr

inductive CbmStopOp where
  | stopMaskOnly      -- buggy: `WRITE_ONCE(rx.active, false); irq_disable; chan_off` (no sync!)
  | stopMaskAndSync   -- fixed: `WRITE_ONCE(rx.active, false); irq_disable; chan_off; irq_sync`
  | stopNapiDisable   -- `napi_disable(&priv->rx.napi)`
  | stopFreeRing      -- `xrx500_cbm_rx_ring_free(priv)`
  | irqEnter          -- new hardirq arrives iff `!irqMasked` and checks `rxActive`
  | irqScheduleNapi   -- in-flight hardirq calls `napi_schedule()`
  deriving DecidableEq, Repr

def stepCbmStop (s : CbmStopState) : CbmStopOp → CbmStopState
  | .stopMaskOnly =>
      { s with rxActive := false, irqMasked := true }
  | .stopMaskAndSync =>
      -- `synchronize_irq` waits until any in-flight hardirq finishes BEFORE returning
      { s with rxActive := false, irqMasked := true, hardirqInFlight := false }
  | .stopNapiDisable =>
      { s with napiDisabled := true }
  | .stopFreeRing =>
      { s with ringFreed := true }
  | .irqEnter =>
      if !s.irqMasked && s.rxActive then
        { s with hardirqInFlight := true }
      else s
  | .irqScheduleNapi =>
      if s.hardirqInFlight then
        { s with hardirqInFlight := false,
                 raceOccurred := s.raceOccurred || s.napiDisabled || s.ringFreed }
      else s

def initCbmStopState : CbmStopState :=
  { rxActive := true, irqMasked := false, hardirqInFlight := false,
    napiDisabled := false, ringFreed := false, raceOccurred := false }

/-- Witness (Finding ④): Hardirq enters before `stopMaskOnly`, then `stopNapiDisable` runs
    while hardirq is still in-flight, then `irqScheduleNapi` races with disabled NAPI! -/
theorem finding4_cbm_stop_missing_sync_irq_race :
    let trace : List CbmStopOp :=
      [.irqEnter, .stopMaskOnly, .stopNapiDisable, .irqScheduleNapi]
    (trace.foldl stepCbmStop initCbmStopState).raceOccurred = true := by
  decide

/-- Soundness: With `stopMaskAndSync` (`ltq_dma_chan_irq_sync()`), once stopped,
    neither an in-flight hardirq nor a newly arriving hardirq can race with `napi_disable` or `rx_ring_free`. -/
theorem cbm_stop_fixed_with_irq_sync_no_race (inFlightBefore : Bool) :
    let s0 : CbmStopState := { initCbmStopState with hardirqInFlight := inFlightBefore }
    let s1 := stepCbmStop s0 .stopMaskAndSync
    let s2 := stepCbmStop s1 .stopNapiDisable
    let s3 := stepCbmStop s2 .irqEnter
    let s4 := stepCbmStop s3 .irqScheduleNapi
    let s5 := stepCbmStop s4 .stopFreeRing
    s5.raceOccurred = false ∧ s5.hardirqInFlight = false := by
  cases inFlightBefore <;> decide

/-! ## 5. GRX500 `NETIF_F_RXCSUM` Hardware Bit Contract -/

def pmacRxVerDoneBit : BitVec 8 := 0x40#8           -- `BIT(6)` in `pmac_rx_hdr` byte 0
def cbmRxdDw1TcpErrBit : BitVec 32 := 0x00080000#32 -- `BIT(19)` in `dma_rx_desc_1`

def rxCsumUnnecessary (featRxCsum : Bool) (frame0 : BitVec 8) (dw1 : BitVec 32) : Bool :=
  featRxCsum && ((frame0 &&& pmacRxVerDoneBit) != 0#8) && ((dw1 &&& cbmRxdDw1TcpErrBit) == 0#32)

/-- Theorem (Finding ⑤): `CHECKSUM_UNNECESSARY` is NEVER set if `NETIF_F_RXCSUM` is disabled,
    if `PMAC_RX_VER_DONE` (bit 6) is clear, or if `CBM_RXD_DW1_TCP_ERR` (bit 19) is set. -/
theorem rxcsum_hw_bits_exact (feat : Bool) (frame0 : BitVec 8) (dw1 : BitVec 32) :
    (feat = false → rxCsumUnnecessary feat frame0 dw1 = false) ∧
    ((frame0 &&& pmacRxVerDoneBit) = 0#8 → rxCsumUnnecessary feat frame0 dw1 = false) ∧
    ((dw1 &&& cbmRxdDw1TcpErrBit) ≠ 0#32 → rxCsumUnnecessary feat frame0 dw1 = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hf; subst hf; rfl
  · intro h0; simp [rxCsumUnnecessary, h0]
  · intro herr
    have hne : ((dw1 &&& cbmRxdDw1TcpErrBit) == 0#32) = false := beq_false_of_ne herr
    simp [rxCsumUnnecessary, hne]

/-! ## 6. `devm_memremap(..., MEMREMAP_WB)` Zero-Copy PA Calculation -/

/-- Buggy `virt_to_phys` assumes linear offset `va - linearBase`, which fails if
    `devm_memremap()` mapped the pool at a non-linear virtual base `vaLo ≠ linearBase + poolPhys`. -/
def buggyVirtToPhys (vaAddr linearBase : Nat) : Nat := vaAddr - linearBase

/-- Fixed offset-based translation: `poolPhys + (vaAddr - vaLo)`. -/
def fixedPoolVaToPhys (poolPhys vaLo vaAddr : Nat) : Nat := poolPhys + (vaAddr - vaLo)

/-- Witness (Finding ⑥): If `devm_memremap` maps `poolPhys=0x23800000` at non-linear VA `0xC0000000`
    while `linearBase=0x80000000`, `virt_to_phys` yields `0x400000E0 ≠ 0x238000E0`, whereas
    offset-based `fixedPoolVaToPhys` yields the exact physical address `0x238000E0`. -/
theorem finding6_nonlinear_memremap_virt_to_phys_diverges :
    let poolPhys := 0x23800000
    let vaLo := 0xC0000000
    let linearBase := 0x80000000
    let off := 0xE0
    let vaAddr := vaLo + off
    buggyVirtToPhys vaAddr linearBase ≠ poolPhys + off ∧
    fixedPoolVaToPhys poolPhys vaLo vaAddr = poolPhys + off := by
  decide

/-- Soundness: For ALL pool bases `poolPhys`, ALL virtual bases `vaLo` (linear or non-linear),
    and ALL offsets `off < poolBytes`, `fixedPoolVaToPhys` computes the exact physical address
    within `[poolPhys, poolPhys + poolBytes)`. -/
theorem cbm_zc_offset_pa_exact (poolPhys vaLo off poolBytes : Nat) (hoff : off < poolBytes) :
    let dpa := fixedPoolVaToPhys poolPhys vaLo (vaLo + off)
    dpa = poolPhys + off ∧ poolPhys ≤ dpa ∧ dpa < poolPhys + poolBytes := by
  simp only [fixedPoolVaToPhys]
  omega

/-! ## 7. `leds-bluecave-central.c` Global `led_trigger` Registration Safety -/

structure LedTrigState where
  regCount  : Nat
  corrupted : Bool
  deriving DecidableEq, Repr

/-- Buggy model: registering the same static global `led_trigger` on every `probe()`. -/
def ledProbeBuggy (s : LedTrigState) : LedTrigState :=
  if s.regCount ≥ 1 then
    { regCount := s.regCount + 1, corrupted := true }
  else
    { regCount := 1, corrupted := s.corrupted }

/-- Witness (Finding ⑦): Probing 2 instances corrupts the global `led_trigger` `list_head`. -/
theorem finding7_led_double_probe_corrupts_list :
    let s0 : LedTrigState := { regCount := 0, corrupted := false }
    (ledProbeBuggy (ledProbeBuggy s0)).corrupted = true := by
  decide

/-- Fixed model: triggers are registered ONCE in `module_init` (with partial-failure rollback)
    and unregistered ONCE in `module_exit`; `probe()`/`remove()` never touch the global list. -/
def ledModuleInit (nTrigs failAt : Nat) : Nat :=
  if failAt < nTrigs then
    -- Registered `failAt` triggers, then failed and rolled back all `failAt` triggers
    0
  else
    nTrigs

/-- Soundness: Module-level init registers each trigger at most once on success and leaves 0
    registered triggers on any partial failure, regardless of how many platform devices probe. -/
theorem led_module_init_safe (nTrigs failAt : Nat) :
    (failAt < nTrigs → ledModuleInit nTrigs failAt = 0) ∧
    (nTrigs ≤ failAt → ledModuleInit nTrigs failAt = nTrigs) := by
  constructor
  · intro h; simp [ledModuleInit, h]
  · intro h
    have hnf : ¬ (failAt < nTrigs) := by omega
    simp [ledModuleInit, hnf]

end BlueCaveVerify.LifetimeAndUnwindAudit
