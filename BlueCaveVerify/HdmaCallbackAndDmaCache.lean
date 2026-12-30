/-
  Formal verification of:
    1. Patch `948` (`hdma.c` direct RX NAPI callback) + `xrx500_cbm_remove()`
       2-thread interleaving (CPU0 hardirq `dma_chan_interrupt` vs CPU1
       `ltq_dma_chan_pseudo_irq_handler_callback_cfg` + `free_netdev`),
       proving BOTH the UAF on remove AND the `(old_handler, new_priv)` mismatch
       on rebind, and proving the `synchronize_irq`-based fix is 100% race-free.
    2. `hdma.c:1649` `ltq_dma_chan_desc_alloc()` 32-bit `phys + bytes` wraparound bug.
    3. MIPS non-coherent DMA cache coherency model (`wav500_dma.c` & Patch `947`/`949`):
       proving exact conditions under which omitting post-DMA `for_cpu` invalidation
       is safe (GRX500 MIPS interAptiv: `cpu_needs_post_dma_flush() == false` +
       32B cacheline-aligned full pre-invalidation) vs unsafe (speculative-prefetch
       CPUs or cacheline sharing).
-/

namespace BlueCaveVerify.HdmaCallbackAndDmaCache

/-! ## Part A: 2-Thread Interleaving Model for Patch `948` (`hdma.c`) & `xrx500_cbm_remove` -/

/-- Callback identity: 0 = NULL, 1 = handlerA (requires privA=1), 2 = handlerB (requires privB=2). -/
abbrev HandlerId := Nat
abbrev PrivId    := Nat

inductive IrqPC where
  | idle
  | readHandler (h : HandlerId)
  | readPriv    (h : HandlerId) (p : PrivId)
  | done
  deriving DecidableEq, Repr

inductive TeardownPC where
  | start
  | wrotePriv
  | wroteHandler
  | syncedIrq
  | freedPriv
  deriving DecidableEq, Repr

structure InterleaveState where
  memHandler : HandlerId := 1
  memPriv    : PrivId    := 1
  priv1Freed : Bool      := false
  irqPc      : IrqPC     := .idle
  tdPc       : TeardownPC := .start
  deriving DecidableEq, Repr

inductive RaceViolation where
  | uafPrivAccess      (h : HandlerId) (p : PrivId)
  | mismatchedHandlerPriv (h : HandlerId) (p : PrivId)
  deriving DecidableEq, Repr

/-- CPU0 hardirq step (`dma_chan_interrupt` in patch 948):
    1) `h = READ_ONCE(pch->intr_handler)`
    2) `if (h) { smp_rmb(); p = READ_ONCE(pch->priv); }`
    3) `h(p)` -> checks for UAF (if `p == 1 && priv1Freed`) and mismatch (if `h != p && p != 0` or general non-null-safe handler `h != p`). -/
def stepIrq (allowNullPriv : Bool) (s : InterleaveState) : Except RaceViolation InterleaveState :=
  match s.irqPc with
  | .idle =>
    if s.memHandler == 0 then .ok { s with irqPc := .done }
    else .ok { s with irqPc := .readHandler s.memHandler }
  | .readHandler h =>
    .ok { s with irqPc := .readPriv h s.memPriv }
  | .readPriv h p =>
    if p == 1 && s.priv1Freed then
      .error (.uafPrivAccess h p)
    else if p == 0 then
      if allowNullPriv then .ok { s with irqPc := .done }
      else .error (.mismatchedHandlerPriv h p)
    else if h != p then
      .error (.mismatchedHandlerPriv h p)
    else
      .ok { s with irqPc := .done }
  | .done => .ok s

/-- Current buggy CPU1 unregister/remove sequence (`hdma.c:1747-1749` + `xrx500-cbm.c:3243-3250`):
    1) `WRITE_ONCE(pch->priv, newPriv)`
    2) `WRITE_ONCE(pch->intr_handler, newHandler)`
    3) `free_netdev(priv1)` (NO `synchronize_irq`!) -/
def stepCurrentTd (newH : HandlerId) (newP : PrivId) (freeOld : Bool)
    (s : InterleaveState) : InterleaveState :=
  match s.tdPc with
  | .start =>
    { s with memPriv := newP, tdPc := .wrotePriv }
  | .wrotePriv =>
    { s with memHandler := newH, tdPc := .wroteHandler }
  | .wroteHandler =>
    { s with priv1Freed := freeOld, tdPc := .freedPriv }
  | .syncedIrq => s
  | .freedPriv => s

/-- Fixed CPU1 unregister/rebind sequence:
    1) `WRITE_ONCE(pch->intr_handler, 0)` (detach handler first!)
    2) `synchronize_irq(pch->irq)` (can ONLY advance once CPU0 `irqPc` is `.idle` or `.done`!)
    3) `WRITE_ONCE(pch->priv, newP)`
    4) `WRITE_ONCE(pch->intr_handler, newH)` (if rebinding)
    5) `free_netdev(priv1)` (if freeing) -/
def stepFixedTd (newH : HandlerId) (newP : PrivId) (freeOld : Bool)
    (s : InterleaveState) : Option InterleaveState :=
  match s.tdPc with
  | .start =>
    some { s with memHandler := 0, tdPc := .wroteHandler }
  | .wroteHandler =>
    -- synchronize_irq() blocks until any in-flight IRQ completes!
    if s.irqPc == .idle || s.irqPc == .done then
      some { s with tdPc := .syncedIrq }
    else
      none
  | .syncedIrq =>
    some { s with memPriv := newP, tdPc := .wrotePriv }
  | .wrotePriv =>
    some { s with memHandler := newH, priv1Freed := freeOld, tdPc := .freedPriv }
  | .freedPriv => some s

inductive SchedChoice where | cpu0Irq | cpu1Td deriving DecidableEq, Repr

/-- Run a concrete schedule on the current buggy code. -/
def runCurrentSched (allowNullPriv : Bool) (newH : HandlerId) (newP : PrivId) (freeOld : Bool)
    (sched : List SchedChoice) : Except RaceViolation InterleaveState :=
  sched.foldlM (fun s c =>
    match c with
    | .cpu0Irq => stepIrq allowNullPriv s
    | .cpu1Td  => .ok (stepCurrentTd newH newP freeOld s)
  ) {}

/-- [FOUND BUG 7a — REAL UAF IN `xrx500_cbm_remove()` + PATCH `948`]
    Even though `xrx500_cbm_rx_intr` checks `if (priv)` (`allowNullPriv = true`),
    an in-flight `dma_chan_interrupt` on CPU0 that reads `pch->priv` before
    `xrx500_cbm_remove()` writes `NULL` and calls `free_netdev()` dereferences
    freed `priv` (Use-After-Free) because `synchronize_irq()` is missing! -/
theorem hdma_948_remove_uaf_counterexample :
    runCurrentSched true 1 0 true
      [.cpu0Irq, .cpu0Irq, .cpu1Td, .cpu1Td, .cpu1Td, .cpu0Irq]
    = .error (.uafPrivAccess 1 1) := rfl

/-- [FOUND BUG 7b — REAL MISMATCH IN PATCH `948` REBIND / GENERAL UNREGISTER]
    `ltq_dma_chan_pseudo_irq_handler_callback_cfg(chan, h2, p2)` writes `pch->priv = p2`
    BEFORE `pch->intr_handler = h2`: a concurrent IRQ reads old `h1` + new `p2` and
    invokes `h1(p2)` (mismatched context, or NULL-deref if `p2 = NULL` for a general handler)! -/
theorem hdma_948_rebind_mismatch_counterexample :
    runCurrentSched false 2 2 false
      [.cpu0Irq, .cpu1Td, .cpu0Irq, .cpu0Irq]
    = .error (.mismatchedHandlerPriv 1 2) := rfl

theorem hdma_948_general_unregister_null_deref_counterexample :
    runCurrentSched false 0 0 true
      [.cpu0Irq, .cpu1Td, .cpu0Irq, .cpu0Irq]
    = .error (.mismatchedHandlerPriv 1 0) := rfl

/-- Exhaustive exploration of ALL possible 2-thread interleavings for the fixed
    `WRITE_ONCE(handler, NULL) -> synchronize_irq() -> WRITE_ONCE(priv, newP) -> ...`
    protocol (depth bounded to 10 steps, covering every completion). -/
def checkAllFixedInterleavings (allowNullPriv : Bool) (newH : HandlerId) (newP : PrivId)
    (freeOld : Bool) : Nat → InterleaveState → Bool
  | 0, _ => true
  | fuel + 1, s =>
    let irqOk :=
      if s.irqPc == .done then true
      else match stepIrq allowNullPriv s with
           | .error _ => false
           | .ok s'   => checkAllFixedInterleavings allowNullPriv newH newP freeOld fuel s'
    let tdOk :=
      if s.tdPc == .freedPriv then true
      else match stepFixedTd newH newP freeOld s with
           | none    => true -- blocked waiting for synchronize_irq(); CPU0 must make progress
           | some s' => checkAllFixedInterleavings allowNullPriv newH newP freeOld fuel s'
    irqOk && tdOk

/-- [POST-FIX PROOF 7] Across ALL possible 2-thread interleavings of CPU0 hardirq and CPU1
    unregister/rebind/remove, the fixed `synchronize_irq()` protocol has ZERO UAF,
    ZERO NULL-deref, and ZERO `(old_handler, new_priv)` mismatches! -/
theorem fixed_hdma_callback_remove_zero_races :
    checkAllFixedInterleavings false 0 0 true 10 {} = true := by
  decide

theorem fixed_hdma_callback_rebind_zero_races :
    checkAllFixedInterleavings false 2 2 false 10 {} = true := by
  decide

/-! ## Part B: `hdma.c:1649` `ltq_dma_chan_desc_alloc` 32-bit Wraparound Bug -/

def PHYS_OFFSET : Nat := 0x20000000
def HDMA_UNCAC_DRAM_LIMIT : Nat := 0x30000000 -- PHYS_OFFSET + SZ_256M
def U32_MOD : Nat := 0x100000000

/-- Current `hdma.c:1649`: `if (phys < PHYS_OFFSET || phys + bytes > HDMA_UNCAC_DRAM_LIMIT)`
    evaluated in 32-bit unsigned arithmetic (`dma_addr_t` on 32-bit MIPS). -/
def hdmaDescAllocBuggyAccepts (phys bytes : Nat) : Bool :=
  let sum32 := (phys + bytes) % U32_MOD
  !(phys < PHYS_OFFSET || sum32 > HDMA_UNCAC_DRAM_LIMIT)

/-- Fixed overflow-free check. -/
def hdmaDescAllocFixedAccepts (phys bytes : Nat) : Bool :=
  phys >= PHYS_OFFSET && phys < HDMA_UNCAC_DRAM_LIMIT && bytes <= HDMA_UNCAC_DRAM_LIMIT - phys

/-- [FOUND BUG 8 — NEW] `hdma.c:1649` has the exact same 32-bit `phys + bytes`
    wraparound bug as patch `123` had: `phys = 0xFFFF_F000, bytes = 0x2000` wraps
    to `0x1000 <= 0x3000_0000` and bypasses the KSEG1 DRAM bound! -/
theorem hdma_desc_alloc_u32_wrap_counterexample :
    hdmaDescAllocBuggyAccepts 0xFFFFF000 0x2000 = true ∧
    hdmaDescAllocFixedAccepts 0xFFFFF000 0x2000 = false := by
  decide

theorem hdma_desc_alloc_fixed_sound (phys bytes : Nat) :
    hdmaDescAllocFixedAccepts phys bytes = true →
    PHYS_OFFSET ≤ phys ∧ phys + bytes ≤ HDMA_UNCAC_DRAM_LIMIT := by
  intro h
  simp only [hdmaDescAllocFixedAccepts, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-! ## Part C: MIPS Non-Coherent DMA Cache Coherency Model (`wav500_dma.c` & Patch `947`/`949`) -/

inductive CacheLine where
  | invalid
  | cleanStale   -- holds pre-DMA RAM value
  | cleanFresh   -- holds post-DMA RAM value
  | dirty        -- modified by CPU, not written back
  deriving DecidableEq, Repr

structure DmaCacheState where
  ramVer : Nat := 0          -- 0 = old RAM, 1 = DMA-written fresh RAM
  line   : CacheLine := .cleanStale
  deriving DecidableEq, Repr

inductive DmaOp where
  | preInvalidate             -- dma_cache_inv / dma_sync_for_device(FROM_DEVICE)
  | hwDmaWrite                -- DMA engine writes fresh packet (ramVer := 1)
  | cpuSpeculativePrefetch    -- only possible when cpu_needs_post_dma_flush == true
  | cpuAdjacentLineTouch      -- only possible when buffer shares a 32B cacheline with live data
  | postInvalidate            -- dma_sync_for_cpu(FROM_DEVICE)
  deriving DecidableEq, Repr

def stepDmaCache (hasSpecPrefetch hasLineSharing : Bool)
    (s : DmaCacheState) (op : DmaOp) : DmaCacheState :=
  match op with
  | .preInvalidate => { s with line := .invalid }
  | .hwDmaWrite => { s with ramVer := 1 }
  | .cpuSpeculativePrefetch =>
    if hasSpecPrefetch && s.line == .invalid then
      { s with line := if s.ramVer == 0 then .cleanStale else .cleanFresh }
    else s
  | .cpuAdjacentLineTouch =>
    if hasLineSharing && s.line == .invalid then
      { s with line := if s.ramVer == 0 then .cleanStale else .cleanFresh }
    else s
  | .postInvalidate => { s with line := .invalid }

/-- What the CPU observes when reading the RX buffer after DMA completion:
    `true` = fresh DMA data (`ramVer == 1`), `false` = STALE cached data! -/
def cpuReadsFresh (s : DmaCacheState) : Bool :=
  match s.line with
  | .invalid    => s.ramVer == 1 -- cache miss loads fresh RAM
  | .cleanFresh => true
  | .cleanStale => false         -- BUG: stale cache hit!
  | .dirty      => false         -- BUG: dirty stale line!

/-- [VERIFIED FACT 5a — GRX500 MIPS INTERAPTIV]
    When `hasSpecPrefetch = false` (MIPS interAptiv: `cpu_needs_post_dma_flush() == false`
    in `arch/mips/mm/dma-noncoherent.c:29-44`) AND `hasLineSharing = false` (32B-aligned
    buffers with full-range pre-DMA invalidation, as enforced by `e160d0fb`), omitting
    post-DMA `for_cpu` invalidation ALWAYS reads fresh DMA data regardless of any
    intermediate prefetch/touch steps! -/
theorem mips_interaptiv_pre_inv_sufficient
    (midOps : List DmaOp) :
    let s0 : DmaCacheState := {}
    let s1 := stepDmaCache false false s0 .preInvalidate
    let s2 := midOps.foldl (stepDmaCache false false) s1
    let s3 := stepDmaCache false false s2 .hwDmaWrite
    cpuReadsFresh s3 = true := by
  have hInv : ∀ (ops : List DmaOp) (st : DmaCacheState),
      st.line = .invalid →
      (ops.foldl (stepDmaCache false false) st).line = .invalid := by
    intro ops
    induction ops with
    | nil => intro st h; exact h
    | cons op rest ih =>
      intro st h
      apply ih
      cases op <;> simp [stepDmaCache, h]
  have hLine : (midOps.foldl (stepDmaCache false false) { line := .invalid }).line = .invalid :=
    hInv midOps _ rfl
  simp [stepDmaCache, cpuReadsFresh, hLine]

/-- [VERIFIED FACT 5b — SPECULATIVE CPU OR UNALIGNED LINE SHARING COUNTEREXAMPLE]
    If the CPU supports speculative prefetch (`hasSpecPrefetch = true`, e.g., R10000/MAAR/ARM64)
    OR if an unaligned buffer shares a 32B cacheline with adjacent live CPU data
    (`hasLineSharing = true`), omitting post-DMA invalidation yields a STALE read! -/
theorem speculative_cpu_stale_read_counterexample :
    let s := [DmaOp.preInvalidate, .cpuSpeculativePrefetch, .hwDmaWrite].foldl
               (stepDmaCache true false) {}
    cpuReadsFresh s = false := by
  decide

theorem line_sharing_stale_read_counterexample :
    let s := [DmaOp.preInvalidate, .cpuAdjacentLineTouch, .hwDmaWrite].foldl
               (stepDmaCache false true) {}
    cpuReadsFresh s = false := by
  decide

end BlueCaveVerify.HdmaCallbackAndDmaCache
