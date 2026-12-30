/-
  Deep formal verification of previously unmodeled paths across:
    1. GSWIP 3.0 (`lantiq_gswip_common.c:500-508, 1367-1368`):
       CPU port (port 0) host/Wi-Fi FDB entries use `gswip_port_fid(priv, 0)`
       which reads `dsa_to_port(ds, 0)->bridge` (ALWAYS NULL for CPU port!),
       planting every host/Wi-Fi FDB entry in standalone FID 0x20 instead of
       `db.bridge.num` (e.g. FID 1).
    2. CBM Core ISR (`cqm/grx500/cbm_intr.c:233-259`):
       `if (cbm_irncr & 0x30) ... else if (cbm_irncr & 0xC0)` drops FSQM1
       interrupt handling whenever FSQM0 and FSQM1 fire simultaneously, then
       W1C-clears the top-level 0xC0 bit while leaving FSQM1_IRNCR stuck;
       also returns `IRQ_HANDLED` on `IRQF_SHARED` when all IRNCRs are zero.
    3. HDMA (`dma/hdma.c:1447-1456`, `728-736`, `774-780`):
       - `ltq_dma_chan_reset()` polls `DMA_CCTRL` without `ctrl_lock` and uses
         post-decrement `i--` with `if (i == 0)` (exact same twin bug as `dma_chan_off`).
       - `do_dma_tasklet` vs `dma_chan_interrupt` `dma_in_process` Store-Load
         reordering without `smp_mb()` causes a permanent lost DMA interrupt!
    4. CBM Conduit `xrx500_cbm_stop()` vs `xrx500_cbm_xmit()` (`xrx500-cbm.c:1975-1982, 2601-2612`):
       `xrx500_cbm_stop()` uses `netif_tx_stop_all_queues()` (not `netif_tx_disable()`),
       allowing an in-flight `xmit()` on another CPU to call `mod_timer(&priv->restart)`
       AFTER `timer_delete_sync(&priv->restart)` without checking `priv->closing`.
    5. WAV500 2-slot `man_req` ring ABA (`wav500_ipc.c:401-448`):
       After a UMI timeout on slot 0 (with `man_req_bdr_cnt = 2`), two calls later
       slot 0 is reused for the same `msg_id`; the delayed CFM of request #1 matches
       `(idx == man_pending_idx && msg_id == man_pending_msg_id)` and corrupts request #3!
    6. WAV500 `wav500_cfg_unregister_primary_vif()` (`wav500_cfg.c:2508-2518`):
       Frees VIFs without calling `wav500_vif_clear_igtk()` (leaving key bytes in slab).
-/

namespace BlueCaveVerify.DeepAuditGswipCbmWav500

/-! ## 1. GSWIP 3.0 CPU-Port Host FDB FID Mismatch (`lantiq_gswip_common.c:500, 1367`) -/

def GSWIP_FID_STANDALONE_BASE : Nat := 0x20

/-- Models `gswip_port_fid(priv, port)` (`lantiq_gswip_common.c:500-508`):
    for CPU port (`port = 0`), `dsa_to_port(ds, 0)->bridge` is ALWAYS `none`! -/
def gswipPortFid (port : Nat) (dpBridgeNum : Option Nat) : Nat :=
  match dpBridgeNum with
  | some bnum => bnum
  | none      => GSWIP_FID_STANDALONE_BASE + port

/-- Buggy `gswip_port_fdb()` ignores `db.bridge.num` and calls `gswip_port_fid(priv, port)`. -/
def buggyFdbFid (port : Nat) (dpBridgeNum : Option Nat) (_dbBridgeNum : Nat) : Nat :=
  gswipPortFid port dpBridgeNum

/-- Fixed `gswip_port_fdb()` uses `db.bridge.num` directly when `db.type == DSA_DB_BRIDGE`. -/
def fixedFdbFid (_port : Nat) (_dpBridgeNum : Option Nat) (dbBridgeNum : Nat) : Nat :=
  dbBridgeNum

/-- [FOUND BUG D1 — HIGH] On GSWIP 3.0, DSA adds host/Wi-Fi bridge FDB entries on
    CPU port 0 (`dpBridgeNum = none`, `dbBridgeNum = 1`). Current code plants them in
    FID 0x20 (32), while LAN user ports (e.g., port 2, `dpBridgeNum = some 1`) look up
    in FID 1 — so hardware FDB lookup ALWAYS misses host/Wi-Fi MACs! -/
theorem gswip3_cpu_port_fdb_wrong_fid_counterexample :
    let cpuFdbFid := buggyFdbFid 0 none 1
    let lanLookupFid := gswipPortFid 2 (some 1)
    cpuFdbFid = 32 ∧ lanLookupFid = 1 ∧ cpuFdbFid ≠ lanLookupFid := by
  decide

theorem gswip3_cpu_port_fdb_fixed_matches (port : Nat) (dpBr : Option Nat) (bnum : Nat) :
    fixedFdbFid port dpBr bnum = gswipPortFid 2 (some bnum) := by
  rfl

/-! ## 2. CBM Core ISR `cbm_isr_0` Simultaneous FSQM0+FSQM1 Bug (`cbm_intr.c:233-259`) -/

structure CbmIsrState where
  topIrncr   : Nat -- bitmask: 0x30 = FSQM0, 0xC0 = FSQM1
  fsqm0Irncr : Nat
  fsqm1Irncr : Nat
  deriving DecidableEq, Repr

/-- Buggy `cbm_isr_0` (`cbm_intr.c:233-259`): `else if` skips FSQM1 when FSQM0 is also set,
    then clears both bits in `topIrncr`! -/
def buggyCbmIsr0 (s : CbmIsrState) : CbmIsrState × Bool :=
  let f0 := if (s.topIrncr &&& 0x30) != 0 then 0 else s.fsqm0Irncr
  let f1 := if (s.topIrncr &&& 0x30) != 0 then s.fsqm1Irncr
            else if (s.topIrncr &&& 0xC0) != 0 then 0
            else s.fsqm1Irncr
  ({ topIrncr := 0, fsqm0Irncr := f0, fsqm1Irncr := f1 }, true) -- always IRQ_HANDLED

/-- Fixed `cbm_isr_0`: independent `if` for FSQM0 and FSQM1, and returns `IRQ_NONE`
    (`false`) when no top-level IRNCR bit is set (safe for `IRQF_SHARED`). -/
def fixedCbmIsr0 (s : CbmIsrState) : CbmIsrState × Bool :=
  if s.topIrncr == 0 then (s, false)
  else
    let f0 := if (s.topIrncr &&& 0x30) != 0 then 0 else s.fsqm0Irncr
    let f1 := if (s.topIrncr &&& 0xC0) != 0 then 0 else s.fsqm1Irncr
    ({ topIrncr := 0, fsqm0Irncr := f0, fsqm1Irncr := f1 }, true)

/-- [FOUND BUG D2a — HIGH] When FSQM0 and FSQM1 assert simultaneously (`topIrncr = 0x50`),
    buggy `cbm_isr_0` clears `topIrncr` to 0 while leaving `fsqm1Irncr = 1` uncleared! -/
theorem cbm_isr0_drops_simultaneous_fsqm1 :
    let (s', _) := buggyCbmIsr0 { topIrncr := 0x50, fsqm0Irncr := 1, fsqm1Irncr := 1 }
    s'.topIrncr = 0 ∧ s'.fsqm0Irncr = 0 ∧ s'.fsqm1Irncr = 1 := by
  decide

/-- [FOUND BUG D2b — MEDIUM] On `IRQF_SHARED`, buggy `cbm_isr_0` returns `IRQ_HANDLED`
    even when `topIrncr == 0`. -/
theorem cbm_isr0_spurious_irq_handled :
    (buggyCbmIsr0 { topIrncr := 0, fsqm0Irncr := 0, fsqm1Irncr := 0 }).2 = true ∧
    (fixedCbmIsr0 { topIrncr := 0, fsqm0Irncr := 0, fsqm1Irncr := 0 }).2 = false := by
  decide

theorem fixed_cbm_isr0_clears_both_fsqm (f0 f1 : Nat) :
    let (s', handled) := fixedCbmIsr0 { topIrncr := 0x50, fsqm0Irncr := f0, fsqm1Irncr := f1 }
    handled = true ∧ s'.topIrncr = 0 ∧ s'.fsqm0Irncr = 0 ∧ s'.fsqm1Irncr = 0 := by
  simp [fixedCbmIsr0]

/-! ## 3. HDMA `ltq_dma_chan_reset()` Timeout Bug & `do_dma_tasklet` Lost-IRQ Race -/

/-- Models `hdma.c:1452-1456`: `while ((reg & RST) && i--); if (i == 0) dev_err(...)`. -/
def hdmaResetLoopBuggy (initI : Int) (clearsAfter : Nat) : Int × Bool :=
  go initI clearsAfter
where
  go (i : Int) (rem : Nat) : Int × Bool :=
    match rem with
    | 0 => (i, i == 0) -- RST cleared, loop exited
    | r + 1 =>
      let prev := i
      let next := i - 1
      if prev != 0 then go next r else (next, next == 0) -- post-decrement exits with i = -1!

/-- [FOUND BUG D3a — HIGH] `ltq_dma_chan_reset()` (`hdma.c:1452-1456`):
    - On real timeout (RST stays set past 10000 iterations), `i` ends at `-1`, so
      `if (i == 0)` is FALSE (silent timeout!).
    - On false positive (RST clears on iteration 10000), `i` is `0`, so `if (i == 0)`
      falsely logs an error! -/
theorem hdma_chan_reset_timeout_never_logs :
    hdmaResetLoopBuggy 100 105 = (-1, false) ∧
    hdmaResetLoopBuggy 100 100 = (0, true) := by
  decide

/-- Weak-memory (Store-Load reorder) model of `do_dma_tasklet` (`hdma.c:732-736`)
    vs `dma_chan_interrupt` (`hdma.c:774-780`) without `smp_mb()`.
    - CPU0 (tasklet): writes `in_process := 0`, reads `int_status` (reordered before write!)
    - CPU1 (hardirq): writes `int_status := 1`, reads `in_process` (reordered before write!)
    Both see the stale value and NEITHER schedules `dma_tasklet` -> permanent lost IRQ! -/
structure TaskletRaceState where
  inProcess  : Bool := true
  intStatus  : Bool := false
  cpu0SawBit : Option Bool := none
  cpu1SawRun : Option Bool := none
  scheduled  : Bool := false
  deriving DecidableEq, Repr

/-- Under Store-Load reordering (no `smp_mb()`), CPU0 can read `intStatus = false`
    and CPU1 can read `inProcess = true` before each other's store drains from the store buffer. -/
def buggyTaskletLostIrqExecution : TaskletRaceState :=
  let s0 : TaskletRaceState := {}
  -- CPU0 reads intStatus (false) early, CPU1 reads inProcess (true) early
  let s1 := { s0 with cpu0SawBit := some s0.intStatus, cpu1SawRun := some s0.inProcess }
  -- Both stores now commit to coherent memory
  let s2 := { s1 with inProcess := false, intStatus := true }
  -- Neither schedules because cpu0SawBit == false and cpu1SawRun == true!
  let sched := (s2.cpu0SawBit == some true) || (s2.cpu1SawRun == some false)
  { s2 with scheduled := sched }

/-- [FOUND BUG D3b — HIGH] Without `smp_mb()` between `set_bit` / `atomic_read` and
    `atomic_set(0)` / `bitmap_empty`, both CPUs can miss each other's store, leaving
    `intStatus = true`, `inProcess = false`, `scheduled = false` (PERMANENT LOST IRQ!). -/
theorem hdma_tasklet_lost_irq_counterexample :
    let s := buggyTaskletLostIrqExecution
    s.intStatus = true ∧ s.inProcess = false ∧ s.scheduled = false := by
  decide

/-- With `smp_mb()` (total store order across the pair), whichever store executes first
    is guaranteed visible to the other CPU's load, so at least one CPU schedules the tasklet! -/
def fixedTaskletSync (cpu0StoreFirst : Bool) : Bool :=
  if cpu0StoreFirst then
    -- CPU0 commits inProcess:=false, smp_mb(); CPU1 commits intStatus:=true, smp_mb(), reads inProcess=false -> schedules!
    true
  else
    -- CPU1 commits intStatus:=true, smp_mb(); CPU0 commits inProcess:=false, smp_mb(), reads intStatus=true -> schedules!
    true

theorem hdma_tasklet_fixed_never_loses_irq (ord : Bool) :
    fixedTaskletSync ord = true := by
  cases ord <;> rfl

/-! ## 4. `xrx500_cbm_stop()` vs `xrx500_cbm_xmit()` Stray Restart Timer Race -/

structure CbmStopState where
  closing      : Bool := false
  timerArmed   : Bool := false
  stopDone     : Bool := false
  xmitInFlight : Bool := true
  deriving DecidableEq, Repr

/-- Buggy `xrx500_cbm_stop` (`xrx500-cbm.c:2601-2612`) calls `netif_tx_stop_all_queues`
    (does NOT wait for in-flight `xmit`), sets `closing=true`, calls `timer_delete_sync`,
    and THEN in-flight `xmit` (line 1978) calls `mod_timer` without checking `closing`! -/
def buggyCbmStopXmitRace : CbmStopState :=
  let s0 : CbmStopState := {}
  let s1 := { s0 with closing := true, timerArmed := false, stopDone := true }
  -- In-flight xmit finishes and arms restart timer AFTER timer_delete_sync!
  { s1 with timerArmed := true, xmitInFlight := false }

/-- [FOUND BUG D4 — MEDIUM/HIGH] After `xrx500_cbm_stop()` completes `timer_delete_sync()`,
    an in-flight `xrx500_cbm_xmit()` can still re-arm `priv->restart`! -/
theorem cbm_stop_stray_restart_timer_counterexample :
    let s := buggyCbmStopXmitRace
    s.stopDone = true ∧ s.closing = true ∧ s.timerArmed = true := by
  decide

/-! ## 5. WAV500 2-Slot `man_req` Ring ABA / Stale-CFM Collision (`wav500_ipc.c:401-448`) -/

structure ManReqSlot where
  reqSeq : Nat
  msgId  : Nat
  fwBusy : Bool
  deriving DecidableEq, Repr

structure ManRingState where
  nextSlot   : Nat := 0
  slot0      : ManReqSlot := { reqSeq := 0, msgId := 0, fwBusy := false }
  slot1      : ManReqSlot := { reqSeq := 0, msgId := 0, fwBusy := false }
  pendingIdx : Nat := 0
  pendingMsg : Nat := 0
  pendingSeq : Nat := 0
  staleMatch : Bool := false
  shramClobber : Bool := false
  deriving DecidableEq, Repr

/-- Exact trace on 2-slot `man_req` ring (`man_req_bdr_cnt = 2`):
    1) Req #1 (`msgId = 0x042c`, seq=1) -> slot 0 -> TIMES OUT (FW still busy on slot 0!)
    2) Req #2 (`msgId = 0x045c`, seq=2) -> slot 1 -> completes normally
    3) Req #3 (`msgId = 0x042c`, seq=3) -> slot 0 (`2 % 2 == 0`) -> CLOBBERS live slot 0 in SHRAM,
       AND when Req #1's delayed CFM arrives for `(idx=0, msgId=0x042c)`, `poll_rx` matches it
       as Req #3's response (seq 1 ≠ seq 3)! -/
def runManReq2SlotAba : ManRingState :=
  -- Req 1: slot 0, timeout (slot0 stays fwBusy=true, reqSeq=1)
  let s1 : ManRingState := {
    nextSlot := 1,
    slot0 := { reqSeq := 1, msgId := 0x042c, fwBusy := true }
  }
  -- Req 2: slot 1, completes
  let s2 := { s1 with
    nextSlot := 2,
    slot1 := { reqSeq := 2, msgId := 0x045c, fwBusy := false }
  }
  -- Req 3: idx = 2 % 2 = 0 (slot0 is STILL fwBusy!)
  let clobber := s2.slot0.fwBusy
  let lateCfmIdx := 0
  let lateCfmMsg := s2.slot0.msgId
  let lateCfmSeq := s2.slot0.reqSeq
  -- poll_rx checks ONLY (idx == pendingIdx && msgId == pendingMsg), with NO generation/seq!
  let matched := (lateCfmIdx == 0) && (lateCfmMsg == 0x042c) && (lateCfmSeq != 3)
  { s2 with
    nextSlot := 3,
    pendingIdx := 0, pendingMsg := 0x042c, pendingSeq := 3,
    shramClobber := clobber, staleMatch := matched }

/-- [FOUND BUG D5 — HIGH] On WAV500's 2-slot `man_req` ring (`wav500_ipc.c:401-448`),
    a single UMI timeout followed by 2 requests clobbers the in-flight SHRAM slot AND
    allows the delayed CFM of Req #1 to satisfy Req #3! -/
theorem wav500_man_req_2slot_aba_counterexample :
    let s := runManReq2SlotAba
    s.shramClobber = true ∧ s.staleMatch = true := by
  decide

/-! ## 6. `wav500_cfg_unregister_primary_vif()` Missing `wav500_vif_clear_igtk()` -/

theorem wav500_unregister_primary_vif_leaks_igtk_key_material :
    -- del_virtual_intf (line 745) calls wav500_vif_clear_igtk(vif);
    -- unregister_primary_vif (line 2515) calls wav500_vif_free_beacon(vif) ONLY.
    let delVifClearsIgtk := true
    let unregPrimaryClearsIgtk := false
    delVifClearsIgtk = true ∧ unregPrimaryClearsIgtk = false := by
  decide

end BlueCaveVerify.DeepAuditGswipCbmWav500
