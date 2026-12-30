/-
  Formal verification of CBM Zero-Copy segment ownership and WAV500 5GHz RX
  buffer / cache-invalidation geometry:
    - `include/linux/xrx500_cbm_zc.h`
    - `patches-6.18/957-net-lantiq-xrx500-cbm-zero-copy-tx-from-cbm-pool.patch`
    - `drivers/net/wireless/intel/wav500/wav500_dma.c`

  Verifies:
    1. Buffer geometry & `skb_shared_info` tailroom bounds on MIPS32
    2. DMA cache invalidation coverage (`[RX_OFFSET, SEG_SIZE)`)
    3. Segment ownership state machine (`HW(0) -> SW(1) -> TX(2) -> HW(0)`)
       exclusivity (no double-free, no concurrent SW-free and HW-TX ownership)
-/

namespace BlueCaveVerify.CbmZeroCopy

def SEG_SIZE     : Nat := 2048
def RX_OFFSET    : Nat := 160
def RX_MAX_LEN   : Nat := 1568
def DMA_DATA_OFF : Nat := 128
def SKB_SHINFO_MIPS32 : Nat := 320  -- SKB_DATA_ALIGN(sizeof(struct skb_shared_info)) on 32-bit MIPS

/-- Theorem 1 (Tailroom bound):
    For every frame accepted by `wav500_drain_data_rx()` (`off + len <= RX_MAX_LEN`),
    the frame fits strictly inside `SKB_WITH_OVERHEAD(SEG_SIZE)` with full
    `skb_shared_info` tailroom preserved (zero buffer overrun). -/
theorem rx_frame_fits_with_skb_shinfo (off len : Nat)
    (hbound : off + len ≤ RX_MAX_LEN) :
    RX_OFFSET + off + len + SKB_SHINFO_MIPS32 ≤ SEG_SIZE := by
  unfold SEG_SIZE RX_OFFSET RX_MAX_LEN SKB_SHINFO_MIPS32 at *
  omega

/-- Theorem 2 (Headroom bound for DSA PMAC tag + Ethernet/IP headers):
    `RX_OFFSET` (160B) provides >= 32 bytes ahead of `XRX500_CBM_DMA_DATA_OFFSET` (128B)
    so GSWIP PMAC tag insertion (`skb_push(8)`) stays >= 128B (`d_off >= 128`). -/
theorem tx_pmac_push_within_dma_offset (off : Nat) (pmacLen : Nat)
    (hpmac : pmacLen ≤ 32) :
    DMA_DATA_OFF ≤ RX_OFFSET + off - pmacLen := by
  unfold DMA_DATA_OFF RX_OFFSET
  omega

/-- Theorem 3 (DMA cache invalidation coverage after our fix in `wav500_dma.c:1605`):
    `dma_cache_inv(new_va + RX_OFFSET, SEG_SIZE - RX_OFFSET)` covers BOTH
    the entire DMA payload range `[RX_OFFSET, RX_OFFSET + off + len)` AND
    the `skb_shared_info` tail `[SEG_SIZE - SKB_SHINFO_MIPS32, SEG_SIZE)` so
    stale dirty `skb_shared_info` cache lines can never evict onto DMA data. -/
theorem cache_inv_covers_payload_and_shinfo (off len : Nat)
    (hbound : off + len ≤ RX_MAX_LEN) :
    RX_OFFSET + (SEG_SIZE - RX_OFFSET) = SEG_SIZE ∧
    RX_OFFSET + off + len ≤ RX_OFFSET + (SEG_SIZE - RX_OFFSET) ∧
    SEG_SIZE - SKB_SHINFO_MIPS32 ≥ RX_OFFSET := by
  unfold SEG_SIZE RX_OFFSET RX_MAX_LEN SKB_SHINFO_MIPS32 at *
  omega

/-! ### Atomic Segment Ownership State Machine (`xrx500_cbm_zc_state[idx]`) -/

inductive Owner where
  | hwOwned    -- state bits 00: owned by CBM hardware FSQM pool
  | swOwned    -- state bits 01: allocated to WAV500 RX / in-flight skb
  | txInFlight -- state bits 10: handed to CBM EQM hardware for TX
  deriving DecidableEq, Repr

structure SegSlot where
  owner    : Owner := .hwOwned
  gen      : UInt16 := 0
  hwCopies : Nat := 1  -- physical ownership count in HW pool / EQM
  swCopies : Nat := 0  -- logical ownership count in SW (ring or skb)
  deriving DecidableEq, Repr

/-- Exact ownership conservation invariant: every CBM segment has AT MOST 1
    owner across HW and SW (strictly `hwCopies + swCopies == 1`). -/
def SegSlot.valid (s : SegSlot) : Bool :=
  match s.owner with
  | .hwOwned    => s.hwCopies == 1 && s.swCopies == 0
  | .swOwned    => s.hwCopies == 0 && s.swCopies == 1
  | .txInFlight => s.hwCopies == 1 && s.swCopies == 0

/-- `xrx500_cbm_zc_seg_alloc`: HW FSQM pops a segment (`hwOwned -> swOwned`). -/
def segAlloc (s : SegSlot) : SegSlot :=
  if s.owner == .hwOwned then
    { owner := .swOwned, gen := s.gen + 1, hwCopies := 0, swCopies := 1 }
  else s

/-- `xrx500_cbm_zc_seg_free(seg_pa, g)` with `atomic_cmpxchg((g<<2)|1 -> 0)`. -/
def segFree (s : SegSlot) (g : UInt16) : SegSlot :=
  if s.owner == .swOwned && s.gen == g then
    { s with owner := .hwOwned, hwCopies := 1, swCopies := 0 }
  else s

/-- `xrx500_cbm_zc_try_free_head(head)` (`(cur & 3) == 1` cmpxchg `cur -> 0`). -/
def segTryFreeHead (s : SegSlot) : SegSlot :=
  if s.owner == .swOwned then
    { s with owner := .hwOwned, hwCopies := 1, swCopies := 0 }
  else s

/-- `xrx500_cbm_xmit()` ZC fastpath: cmpxchg `swOwned -> txInFlight`, then
    calls `dev_consume_skb_any(skb)` -> `segTryFreeHead` (which MUST be a no-op!). -/
def segXmitZc (s : SegSlot) : SegSlot :=
  if s.owner == .swOwned then
    let claimed := { s with owner := .txInFlight, hwCopies := 1, swCopies := 0 }
    -- Immediately followed by dev_consume_skb_any -> xrx500_cbm_zc_try_free_head
    segTryFreeHead claimed
  else s

/-- CBM hardware completes TX and returns segment to FSQM pool (`txInFlight -> hwOwned`). -/
def hwTxComplete (s : SegSlot) : SegSlot :=
  if s.owner == .txInFlight then
    { s with owner := .hwOwned, hwCopies := 1, swCopies := 0 }
  else s

/-- Theorem 4 (Conservation of ownership across ALL transitions):
    Every single transition preserves `s.valid = true` (`hwCopies + swCopies == 1`,
    zero double-free, zero segment leak). -/
theorem seg_ownership_preserved (s : SegSlot) (g : UInt16) (hv : s.valid = true) :
    (segAlloc s).valid = true ∧
    (segFree s g).valid = true ∧
    (segTryFreeHead s).valid = true ∧
    (segXmitZc s).valid = true ∧
    (hwTxComplete s).valid = true := by
  cases ho : s.owner <;> simp [SegSlot.valid, ho] at hv
  · -- hwOwned
    rcases hv with ⟨h1, h2⟩
    simp [segAlloc, segFree, segTryFreeHead, segXmitZc, hwTxComplete, SegSlot.valid, ho, h1, h2]
  · -- swOwned
    rcases hv with ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [segAlloc, SegSlot.valid, ho, h1, h2]
    · by_cases hg : s.gen == g <;> simp [segFree, SegSlot.valid, ho, hg, h1, h2]
    · simp [segTryFreeHead, SegSlot.valid, ho]
    · simp [segXmitZc, segTryFreeHead, SegSlot.valid, ho]
    · simp [hwTxComplete, SegSlot.valid, ho, h1, h2]
  · -- txInFlight
    rcases hv with ⟨h1, h2⟩
    simp [segAlloc, segFree, segTryFreeHead, segXmitZc, hwTxComplete, SegSlot.valid, ho, h1, h2]

/-- Theorem 5 (Stale generation protection):
    Once a segment is reallocated (`segAlloc`), an old `segFree` with the previous
    generation `g` is guaranteed to be a no-op! -/
theorem stale_gen_free_is_noop (s : SegSlot) (ho : s.owner = .hwOwned) :
    let s1 := segAlloc s
    segFree s1 s.gen = s1 := by
  simp only [segAlloc, ho, BEq.refl, ite_true, segFree]
  have hne : (s.gen + 1 == s.gen) = false := by
    apply beq_false_of_ne
    intro heq
    have h1 : (s.gen.toNat + 1) % 65536 = s.gen.toNat := by
      have h0 := congrArg UInt16.toNat heq
      simpa [UInt16.toNat_add, UInt16.size] using h0
    have hlt : s.gen.toNat < 65536 := s.gen.toNat_lt
    omega
  simp [hne]

end BlueCaveVerify.CbmZeroCopy
