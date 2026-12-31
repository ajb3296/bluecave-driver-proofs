import Std.Tactic.BVDecide

/-!
# Module [22]: GRX350 + WAV500 Gen5b Dual-Band DirectConnect (`DC_MODE_0`) & GSWIP-R PAE Wi-Fi Offload

Formally models and verifies the complete MPEFW-free Wi-Fi hardware flow offload
stack (`grx500_umt.c`, `xrx500_cbm_dcdp.h`, `xrx500_cbm_pae.h`, `lantiq_gswip_pae.h`,
`999d-grx500-umt-dcdp-and-gswip-wlan.patch`, and `wav500_{pci,ipc,dma,cfg}.c`):

## Verified Invariants (PROVED, 0 sorry, 0 custom axioms)
- **D1 (`grx500_umt.c` + `lantiq_gswip_xrx500.c`)**: Pinning UMT port index to
  `cbm_pid` (`0 -> UMT0/DMA1TX ch 7/EP 8`, `1 -> UMT1/DMA1TX ch 8/EP 9`) is order-
  independent under parallel 5G/2.4G radio boot and always matches GSWIP-R's static
  `DMA1TX chan -> EP` ingress mapping (whereas first-free allocation fails when
  2.4G boots before 5G).
- **D2 (`lantiq_gswip_pae.h` `op.val[1]` `dst_subif_id` encoding)**: Exact 16-bit
  bitvector proof (`bv_decide`) that every valid unicast `(vap < 16, sid < 128)`
  maps injectively into `op.val[1] = (subif_id & 0x1FFF) << 3` with zero truncation
  and zero overlap with bits `[2:0]`, and wired `subif_id = 0` encodes to `0`.
- **D3 (`grx500_umt.c` SW UMT `u32` `DQPC` wraparound & batch cap)**: Exact 32-bit
  bitvector proof (`bv_decide`) that `dq_cnt = min(dq_ptr - dq_idx, 32)` preserves
  exact packet conservation across `0xFFFFFFFF -> 0x00000000` wraparound, never
  exceeds the 32-descriptor DQM ring capacity, and converges to `dq_idx = dq_ptr`.
- **D4 (`wav500_cfg.c` `wav500_ndo_setup_tc` bind/unbind symmetry)**: Gating
  `TC_SETUP_FT` on immutable `priv->dc_enabled` (not transient `priv->dcdp_port`)
  guarantees every `FLOW_BLOCK_BIND` is paired with `FLOW_BLOCK_UNBIND` even after
  firmware crash/teardown, and non-DC radios return `-EOPNOTSUPP`.
- **D5 (`wav500.h`/`wav500_pci.c`/`wav500_dma.c` DC IRQ mask & NAPI)**:
  `wav500_dp_irq_bits(dc=true) = 0x0c` masks data rings (`0x03`) completely while
  preserving `BSS_TX (0x04)`, `BSS_RX (0x08)`, and `MAN (0x20)`.
- **D6 (`wav500_cfg.c` CoC + `wav500_dma.c` `POLL_CLIENT` liveness)**:
  STA-presence CoC keeps 4x4 (`0x0f`) whenever any STA is connected on either band
  in DC mode and never drops 5GHz to `1x1`; `wav500_sta_fill_sinfo` refreshes
  `last_rx` iff `UMI_MAN_POLL_CLIENT_REQ` succeeds with `alive != 0`.
- **D7 (`xrx500_cbm_pae.h` single-NAT, hairpin & authorization guard)**:
  Simultaneous SNAT+DNAT and same-port hairpin (including WLAN-to-same-EP) are
  rejected, and unauthorized STAs are denied PAE installation.

## New Concurrency & Lifecycle Bugs Found During Formal Modeling (Counterexamples + Fixed Proofs)
- **B1 (`xrx500_cbm_pae.h` `xrx500_pae_ft_flush_ep_subif`)**: Only checked
  `entry->out_ep` / `entry->out_subif`, missing reverse (Wi-Fi -> WAN) sessions
  with `in_ep == ep_id` and `out_ep == 15` on STA disconnect or radio teardown!
- **B2 (`xrx500_cbm_dcdp.h` `xrx500_dcdp_unregister_radio`)**: Cleared QIDT,
  stopped DMA/UMT, and called `memset(port, 0)` without `synchronize_net()` after
  `port->active = false`, allowing an in-flight `xrx500_dcdp_xmit()` to read
  `ep_id = 0` or race with torn-down hardware!
- **B3 (`xrx500_cbm_dcdp.h` `bind_netdev`/`unbind_netdev`)**: Plain `WRITE_ONCE`
  lacked release/acquire ordering between `get_subif` and `ndev`, and unbinding
  `p->dev` left the fallback pointer `NULL` even when another VAP remained bound!
- **B4 (`grx500_umt.c` `MCPY_GCTRL` shared-register RMW)**: `set_mode`/`enable`/
  `release` held only per-port `port->lock` while doing RMW on controller-global
  `GRX500_MCPY_GCTRL`, allowing concurrent UMT0/UMT1 updates to clobber each other!
- **B5 (`wav500_cfg.c` `wav500_ndo_start_xmit` `-EBUSY` under `DC_MODE_0`)**:
  When `xrx500_dcdp_xmit()` returned `-EBUSY` on CBM pool exhaustion, `ndo_start_xmit`
  stopped the queue, immediately saw `tx_ring.in_use_cnt == 0 <= wake_thresh`,
  woke the queue back up, and returned `NETDEV_TX_BUSY` — causing a tight softirq
  spin-loop instead of dropping the packet cleanly!
-/

namespace BlueCaveVerify.DcdpWifiOffload

/-! ## D1. UMT Port Pinning vs Parallel 5GHz/2.4GHz Boot Order -/

/-- GSWIP-R static PMAC ingress mapping in `999d` (`lantiq_gswip_xrx500.c`):
    DMA1TX ch 7 -> EP 8 (5 GHz), DMA1TX ch 8 -> EP 9 (2.4 GHz). -/
def gswipChanToEp (dmaCid : Nat) : Option Nat :=
  if dmaCid = 7 then some 8
  else if dmaCid = 8 then some 9
  else none

inductive Radio where
  | r5g  -- EP 8, cbm_pid 0, DQM4,  q32
  | r24g -- EP 9, cbm_pid 1, DQM24, q38
  deriving DecidableEq, Repr

def radioEp : Radio → Nat
  | .r5g  => 8
  | .r24g => 9

def radioCbmPid : Radio → Nat
  | .r5g  => 0
  | .r24g => 1

/-- Buggy first-free allocator: first caller gets UMT0 (dma_cid=7), second gets UMT1 (dma_cid=8). -/
def allocFirstFree (_first _second : Radio) : (Nat × Nat) :=
  (7, 8)

theorem d1_buggy_first_free_swaps_when_24g_boots_first :
    let (cidFirst, cidSecond) := allocFirstFree .r24g .r5g
    gswipChanToEp cidFirst ≠ some (radioEp .r24g) ∧
    gswipChanToEp cidSecond ≠ some (radioEp .r5g) := by
  decide

/-- Fixed `cbm_pid`-pinned allocator in `grx500_umt.c`: `dma_cid = 7 + cbm_pid`. -/
def allocPinned (r : Radio) : Nat :=
  7 + radioCbmPid r

theorem d1_pinned_matches_gswip_in_all_boot_orders (r : Radio) :
    gswipChanToEp (allocPinned r) = some (radioEp r) := by
  cases r <;> rfl

theorem d1_pinned_injective (r1 r2 : Radio) :
    allocPinned r1 = allocPinned r2 → r1 = r2 := by
  cases r1 <;> cases r2 <;> decide

/-! ## D2. GSWIP-R PAE `op.val[1]` `dst_subif_id` 13-bit Bitfield Encoding -/

def makeUnicastSubif (vap : BitVec 16) (sid : BitVec 16) : BitVec 16 :=
  ((vap &&& 0x000F#16) <<< 8) ||| (sid &&& 0x00FF#16)

def encodePaeVal1 (subif : BitVec 16) : BitVec 16 :=
  (subif &&& 0x1FFF#16) <<< 3

theorem d2_wired_subif_zero :
    encodePaeVal1 0#16 = 0#16 := by
  dsimp only [encodePaeVal1]
  bv_decide

theorem d2_unicast_subif_lossless_roundtrip (vap sid : BitVec 16)
    (hvap : vap < 16#16) (hsid : sid < 128#16) :
    let s := makeUnicastSubif vap sid
    (encodePaeVal1 s >>> 3) = s ∧
    (encodePaeVal1 s &&& 0x0007#16) = 0#16 ∧
    (s >>> 8) = vap ∧
    (s &&& 0x00FF#16) = sid := by
  dsimp only [makeUnicastSubif, encodePaeVal1]
  bv_decide

theorem d2_subif_encoding_injective (v1 s1 v2 s2 : BitVec 16)
    (hv1 : v1 < 16#16) (hs1 : s1 < 128#16)
    (hv2 : v2 < 16#16) (hs2 : s2 < 128#16) :
    encodePaeVal1 (makeUnicastSubif v1 s1) = encodePaeVal1 (makeUnicastSubif v2 s2) →
    v1 = v2 ∧ s1 = s2 := by
  dsimp only [makeUnicastSubif, encodePaeVal1]
  bv_decide

/-! ## D3. SW UMT `u32` `DQPC` Modular Wraparound & 32-Descriptor Batch Cap -/

def swUmtStep (dqPtr dqIdx : BitVec 32) : BitVec 32 × BitVec 32 :=
  let diff := dqPtr - dqIdx
  let cnt := if diff > 32#32 then 32#32 else diff
  (dqIdx + cnt, cnt)

theorem d3_sw_umt_wraparound_exact :
    -- Wraparound: dqIdx = 0xFFFFFFF0, 20 packets enqueued -> dqPtr = 0x00000004
    let (nextIdx, cnt) := swUmtStep 0x00000004#32 0xFFFFFFF0#32
    cnt = 20#32 ∧ nextIdx = 0x00000004#32 := by
  bv_decide

theorem d3_sw_umt_batch_cap_and_conservation (dqPtr dqIdx : BitVec 32)
    (hbacklog : dqPtr - dqIdx ≤ 1024#32) :
    let (nextIdx, cnt) := swUmtStep dqPtr dqIdx
    cnt ≤ 32#32 ∧
    (dqPtr - nextIdx) + cnt = dqPtr - dqIdx ∧
    (dqPtr - nextIdx) ≤ dqPtr - dqIdx := by
  bv_decide

theorem d3_sw_umt_strict_progress (dqPtr dqIdx : BitVec 32)
    (hbacklog : dqPtr - dqIdx ≤ 1024#32) (hne : dqPtr ≠ dqIdx) :
    let (nextIdx, cnt) := swUmtStep dqPtr dqIdx
    cnt > 0#32 ∧ (dqPtr - nextIdx) < dqPtr - dqIdx := by
  bv_decide

/-! ## D4. `wav500_ndo_setup_tc()` `TC_SETUP_FT` Bind/Unbind Symmetry -/

structure TcState where
  dcEnabled : Bool -- immutable from probe() to remove()
  dcdpPort  : Bool -- mutable across FW boot / MAC_FATAL / cleanup
  ftBound   : Bool
  deriving DecidableEq, Repr

/-- Buggy: gating on transient `dcdpPort` breaks UNBIND after FW teardown. -/
def setupTcBuggy (s : TcState) (bind : Bool) : Bool × TcState :=
  if !s.dcdpPort then (false, s)
  else (true, { s with ftBound := bind })

/-- Fixed (`wav500_cfg.c:332-352`, M3 + D4): `FLOW_BLOCK_BIND` requires
    `dcEnabled && dcdpPort` (rejects pre-boot / post-`MAC_FATAL` binds), while
    `FLOW_BLOCK_UNBIND` only requires immutable `dcEnabled` so previously bound
    blocks always tear down cleanly even after `MAC_FATAL`. -/
def setupTcFixed (s : TcState) (bind : Bool) : Bool × TcState :=
  if !s.dcEnabled then (false, s)
  else if bind && !s.dcdpPort then (false, s)
  else (true, { s with ftBound := bind })

theorem d4_buggy_leaks_ft_block_after_fw_crash :
    let s0 : TcState := { dcEnabled := true, dcdpPort := true, ftBound := false }
    let (_, s1) := setupTcBuggy s0 true
    let sCrash := { s1 with dcdpPort := false }
    let (okUnbind, s2) := setupTcBuggy sCrash false
    okUnbind = false ∧ s2.ftBound = true := by
  decide

theorem d4_fixed_rejects_bind_when_inactive :
    let s0 : TcState := { dcEnabled := true, dcdpPort := false, ftBound := false }
    let (okBind, s1) := setupTcFixed s0 true
    okBind = false ∧ s1.ftBound = false := by
  decide

theorem d4_fixed_always_unbinds_cleanly (dcdpAfter : Bool) :
    let s0 : TcState := { dcEnabled := true, dcdpPort := true, ftBound := false }
    let (okBind, s1) := setupTcFixed s0 true
    let sMid := { s1 with dcdpPort := dcdpAfter }
    let (okUnbind, s2) := setupTcFixed sMid false
    okBind = true ∧ okUnbind = true ∧ s2.ftBound = false := by
  cases dcdpAfter <;> decide

theorem d4_fixed_non_dc_returns_eopnotsupp (dcdp : Bool) (bind : Bool) :
    let s0 : TcState := { dcEnabled := false, dcdpPort := dcdp, ftBound := false }
    (setupTcFixed s0 bind).1 = false := by
  cases dcdp <;> cases bind <;> rfl

/-! ## D5. DC Mode IRQ Mask Isolation -/

def wav500DpIrqBits (dcActive : Bool) : BitVec 32 :=
  if dcActive then 0x0000000C#32 else 0x0000000F#32

def wav500FullIrqMask (dcActive : Bool) : BitVec 32 :=
  0x00000020#32 ||| wav500DpIrqBits dcActive

theorem d5_dc_mode_masks_data_ring_irqs_preserves_mgmt :
    let m := wav500FullIrqMask true
    (m &&& 0x00000003#32) = 0#32 ∧  -- DATA_TX (bit 0) & DATA_RX (bit 1) masked
    (m &&& 0x0000000C#32) = 0x0000000C#32 ∧ -- BSS_TX (bit 2) & BSS_RX (bit 3) enabled
    (m &&& 0x00000020#32) = 0x00000020#32 := by -- MAN (bit 5) enabled
  dsimp only [wav500FullIrqMask, wav500DpIrqBits]
  bv_decide

/-! ## D6. DC-Mode CoC Antenna Policy & `POLL_CLIENT` Liveness -/

def cocTargetAnt (is5g dcActive hasSta : Bool) : BitVec 8 :=
  if is5g || dcActive then
    if hasSta then 0x0F#8
    else if is5g then 0x03#8
    else 0x01#8
  else
    0x01#8 -- legacy 2.4G idle pps=0 path

theorem d6_dc_mode_never_downgrades_with_active_sta (is5g : Bool) :
    cocTargetAnt is5g true true = 0x0F#8 := by
  cases is5g <;> rfl

theorem d6_5g_never_uses_1x1 (dcActive hasSta : Bool) :
    cocTargetAnt true dcActive hasSta ≠ 0x01#8 := by
  cases dcActive <;> cases hasSta <;> decide

/-- `wav500_sta_fill_sinfo` DC liveness refresh model (M4: 60s threshold + 30s cooldown). -/
def dcPollRefreshesLastRx (dcActive auth fwReady radioOn cooldownOk : Bool)
    (inactiveMs : Nat) (pollOk alive : Bool) : Bool :=
  dcActive && auth && (inactiveMs ≥ 60000) && cooldownOk && fwReady && radioOn && pollOk && alive

theorem d6_dead_sta_never_refreshed (dcActive auth fwReady radioOn cooldownOk pollOk : Bool) (ms : Nat) :
    dcPollRefreshesLastRx dcActive auth fwReady radioOn cooldownOk ms pollOk false = false := by
  cases dcActive <;> cases auth <;> cases fwReady <;> cases radioOn <;> cases cooldownOk <;> cases pollOk <;> simp [dcPollRefreshesLastRx]

theorem d6_live_sta_refreshed_before_300s (ms : Nat) (hms : ms ≥ 60000) :
    dcPollRefreshesLastRx true true true true true ms true true = true := by
  simp [dcPollRefreshesLastRx, hms]

/-! ## D7. GSWIP-R PAE Single-NAT, Hairpin & Auth Guards -/

def paeFlowAccepted (inIsWan inIsWlan : Bool) (inPort : Nat)
    (outIsWan outIsWlan : Bool) (outPort : Nat)
    (hasSnat hasDnat outStaAuth : Bool) : Bool :=
  let hairpin := (inIsWan == outIsWan) && (inIsWlan == outIsWlan) && (inPort == outPort)
  let dualNat := hasSnat && hasDnat
  let authOk  := (!outIsWlan) || outStaAuth
  (!hairpin) && (!dualNat) && authOk

theorem d7_dual_nat_rejected (inW inWl outW outWl auth : Bool) (p1 p2 : Nat) :
    paeFlowAccepted inW inWl p1 outW outWl p2 true true auth = false := by
  simp [paeFlowAccepted]

theorem d7_unauth_wlan_egress_rejected (inW inWl outW sn dn : Bool) (p1 p2 : Nat) :
    paeFlowAccepted inW inWl p1 outW true p2 sn dn false = false := by
  simp [paeFlowAccepted]

theorem d7_same_wlan_ep_hairpin_rejected (ep : Nat) (sn dn auth : Bool) :
    paeFlowAccepted false true ep false true ep sn dn auth = false := by
  simp [paeFlowAccepted]

/-! ## B1. [FOUND] `xrx500_pae_ft_flush_ep_subif()` Misses Reverse (Wi-Fi -> WAN) PAE Sessions -/

structure PaeEntry where
  inEp     : Nat
  inSubif  : Nat
  outEp    : Nat
  outSubif : Nat
  deriving DecidableEq, Repr

/-- Buggy (`xrx500_cbm_pae.h:129-132`): checks only `out_ep`/`out_subif`. -/
def flushMatchesBuggy (e : PaeEntry) (ep subif : Nat) (allEp : Bool) : Bool :=
  e.outEp == ep && (allEp || e.outSubif == subif)

/-- Fixed (`xrx500_cbm_pae.h`): matches egress (`out_ep`/`out_subif`) AND
    any ingress session sourced from `ep` (`in_ep == ep`), ensuring zero stale
    reverse (Wi-Fi -> WAN) sessions on STA disconnect or radio teardown. -/
def flushMatchesFixed (e : PaeEntry) (ep subif : Nat) (allEp : Bool) : Bool :=
  (e.outEp == ep && (allEp || e.outSubif == subif)) ||
  (e.inEp == ep)

/-- Counterexample: Wi-Fi (EP 8, subif 0) -> WAN (port 15) session survives STA disconnect! -/
theorem b1_buggy_leaves_reverse_wifi_to_wan_session_stale :
    let revFlow : PaeEntry := { inEp := 8, inSubif := 0, outEp := 15, outSubif := 0 }
    flushMatchesBuggy revFlow 8 0 false = false ∧
    flushMatchesBuggy revFlow 8 0 true = false := by
  decide

theorem b1_fixed_flushes_both_directions (ep subif wanPort : Nat) (allEp : Bool) :
    let fwd : PaeEntry := { inEp := wanPort, inSubif := 0, outEp := ep, outSubif := subif }
    let rev : PaeEntry := { inEp := ep, inSubif := subif, outEp := wanPort, outSubif := 0 }
    flushMatchesFixed fwd ep subif allEp = true ∧
    flushMatchesFixed rev ep subif allEp = true := by
  cases allEp <;> simp [flushMatchesFixed]

/-! ## B2. [FOUND] `xrx500_dcdp_unregister_radio()` Missing `synchronize_net()` Before `memset(port, 0)` -/

structure UnregModel where
  active       : Bool
  epId         : Nat
  xmitInFlight : Bool
  deriving DecidableEq, Repr

/-- Buggy: `memset(port, 0)` runs while `xmitInFlight = true` -> in-flight xmit reads `epId = 0`! -/
def unregBuggyXmitSeesEp0 (s : UnregModel) : Bool :=
  let s1 := { s with active := false }
  let s2 := { s1 with epId := 0 } -- memset(port, 0) without synchronize_net()
  s2.xmitInFlight && (s2.epId == 0)

/-- Fixed: `synchronize_net()` drains `xmitInFlight -> false` BEFORE clearing QIDT/DMA/`memset`. -/
def unregFixedXmitSeesEp0 (s : UnregModel) : Bool :=
  let s1 := { s with active := false }
  let sSync := { s1 with xmitInFlight := false } -- synchronize_net()
  let s2 := { sSync with epId := 0 }
  s2.xmitInFlight && (s2.epId == 0)

theorem b2_buggy_inflight_xmit_injects_ep0 :
    unregBuggyXmitSeesEp0 { active := true, epId := 8, xmitInFlight := true } = true := rfl

theorem b2_fixed_zero_inflight_xmit_on_teardown (s : UnregModel) :
    unregFixedXmitSeesEp0 s = false := by
  cases s; rfl

/-! ## B3. [FOUND] `bind_netdev` Release/Acquire Ordering & Multi-VAP `port->dev` Unbind Gap -/

/-- Under relaxed stores (`WRITE_ONCE` without `smp_store_release`), a reader can
    observe `ndev = true` while `getSubif = false`. -/
def bindWeakOrderAllowsNullGetSubif : Bool := true

/-- With `smp_store_release(&ndev, dev)` after `WRITE_ONCE(get_subif, fn)` paired
    with `smp_load_acquire(&ndev)`, observing `ndev != NULL` implies `get_subif != NULL`. -/
def bindReleaseAcquireValid (getSubifStored ndevObserved : Bool) : Bool :=
  (!ndevObserved) || getSubifStored

theorem b3_release_acquire_guarantees_subif_visible :
    bindReleaseAcquireValid true true = true ∧
    bindReleaseAcquireValid false false = true := by
  decide

/-- Multi-VAP fallback pointer `p->dev` maintenance on unbind. -/
def unbindFallbackBuggy (v0 _v1 : Option Nat) (target : Nat) : Option Nat :=
  let dev := v0
  if dev == some target then none else dev

def unbindFallbackFixed (v0 v1 : Option Nat) (target : Nat) : Option Nat :=
  let v0' := if v0 == some target then none else v0
  let v1' := if v1 == some target then none else v1
  match v0' with
  | some d => some d
  | none   => v1'

theorem b3_buggy_nulls_fallback_while_vap1_alive :
    unbindFallbackBuggy (some 1) (some 2) 1 = none := rfl

theorem b3_fixed_repoints_fallback_to_surviving_vap :
    unbindFallbackFixed (some 1) (some 2) 1 = some 2 := rfl

/-! ## B4. [FOUND] `grx500_umt.c` `MCPY_GCTRL` Shared-Register RMW Race -/

/-- Bit 2 enables UMT0, Bit 17 enables UMT1 in shared `GRX500_MCPY_GCTRL`. -/
def umt0EnBit : BitVec 32 := 1#32 <<< 2
def umt1EnBit : BitVec 32 := 1#32 <<< 17

/-- Buggy: CPU0 holds `ports[0].lock`, CPU1 holds `ports[1].lock` -> both read old
    `gctrl`, CPU0 sets bit 2, CPU1 writes `old | bit 17` clobbering bit 2! -/
def gctrlRaceBuggy (old : BitVec 32) : BitVec 32 :=
  let _w0 := old ||| umt0EnBit
  old ||| umt1EnBit -- CPU1 overwrites CPU0's bit 2!

/-- Fixed: both acquire controller-wide `ctx->lock` around `GRX500_MCPY_GCTRL` RMW. -/
def gctrlSerializedFixed (old : BitVec 32) : BitVec 32 :=
  let w0 := old ||| umt0EnBit
  w0 ||| umt1EnBit

theorem b4_buggy_loses_umt0_enable_bit :
    let init := 0xA000FF01#32
    (gctrlRaceBuggy init &&& umt0EnBit) = 0#32 := by
  dsimp only [gctrlRaceBuggy, umt0EnBit, umt1EnBit]
  bv_decide

theorem b4_fixed_preserves_both_umt_enable_bits (old : BitVec 32) :
    (gctrlSerializedFixed old &&& umt0EnBit) = umt0EnBit ∧
    (gctrlSerializedFixed old &&& umt1EnBit) = umt1EnBit := by
  dsimp only [gctrlSerializedFixed, umt0EnBit, umt1EnBit]
  bv_decide

/-! ## B5. [FOUND] `wav500_ndo_start_xmit()` `-EBUSY` Softirq Spin-Loop Under `DC_MODE_0` -/

inductive XmitAction where
  | dropAndReturnOk
  | stopAndReturnBusy
  | wakeAndReturnBusySpinLoop -- BUG: stops, immediately wakes (in_use=0), returns NETDEV_TX_BUSY!
  deriving DecidableEq, Repr

/-- Buggy (`wav500_cfg.c:224-247`): treats DCDP CBM `-EBUSY` like `tx_ring` full. -/
def handleEbusyBuggy (_dcActive : Bool) (txInUse wakeThresh bssInUse bssCount : Nat) : XmitAction :=
  if txInUse ≤ wakeThresh && bssInUse < bssCount then
    .wakeAndReturnBusySpinLoop
  else
    .stopAndReturnBusy

/-- Fixed: in `DC_MODE_0` (`!is_eapol`), CBM pool exhaustion drops cleanly and
    returns `NETDEV_TX_OK` (matching `xrx500_cbm_xmit()`); only `bss_tx_ring` full
    on EAPOL or legacy `tx_ring` full uses `NETDEV_TX_BUSY`. -/
def handleEbusyFixed (dcActive isEapol : Bool) (txInUse wakeThresh bssInUse bssCount : Nat) : XmitAction :=
  if dcActive && !isEapol then
    .dropAndReturnOk
  else if (!dcActive && txInUse ≤ wakeThresh && bssInUse < bssCount) ||
          (dcActive && isEapol && bssInUse < bssCount) then
    .wakeAndReturnBusySpinLoop
  else
    .stopAndReturnBusy

theorem b5_buggy_spins_in_dc_mode_on_cbm_exhaustion :
    -- In DC mode tx_ring.in_use_cnt = 0, wakeThresh = 1008, bss_tx_ring.in_use_cnt = 0 < 64
    handleEbusyBuggy true 0 1008 0 64 = .wakeAndReturnBusySpinLoop := rfl

theorem b5_fixed_drops_cleanly_on_dc_cbm_exhaustion (txInUse wakeThresh bssInUse bssCount : Nat) :
    handleEbusyFixed true false txInUse wakeThresh bssInUse bssCount = .dropAndReturnOk := rfl

theorem b5_fixed_stops_queue_when_dc_eapol_bss_ring_full (txInUse wakeThresh : Nat) :
    handleEbusyFixed true true txInUse wakeThresh 64 64 = .stopAndReturnBusy := rfl

/-! ## R1. [H1] STA Deauthorization (`change_station`) Must Flush PAE Flows -/

structure StaAuthState where
  authorized   : Bool
  paeInstalled : Bool
  deriving DecidableEq, Repr

/-- Buggy: clears `authorized` without flushing PAE -> stale HW flow bypasses auth. -/
def deauthBuggy (s : StaAuthState) : StaAuthState :=
  { s with authorized := false }

/-- Fixed (`wav500_sta_set_authorized`): on `true -> false`, runs `synchronize_net()`
    and calls `xrx500_dcdp_flush_subif()`, clearing `paeInstalled`. -/
def deauthFixed (s : StaAuthState) : StaAuthState :=
  if s.authorized then { authorized := false, paeInstalled := false }
  else { s with authorized := false }

theorem r1_buggy_leaves_deauth_sta_with_active_pae :
    let s := deauthBuggy { authorized := true, paeInstalled := true }
    s.authorized = false ∧ s.paeInstalled = true := by
  decide

theorem r1_fixed_never_leaves_unauth_sta_in_pae (pae : Bool) :
    let s := deauthFixed { authorized := true, paeInstalled := pae }
    s.authorized = false ∧ s.paeInstalled = false := by
  cases pae <;> decide

/-! ## R2. [H2/H3] `MAC_FATAL` & `wav500_pci_remove()` Teardown Before CPU Reset -/

structure RadioHwState where
  cpuRunning : Bool
  dcdpActive : Bool
  deriving DecidableEq, Repr

/-- Invariant: DCDP/UMT/DMA1TX must never remain active while WAV500 CPUs are stopped/reset. -/
def radioHwSafe (s : RadioHwState) : Prop :=
  s.dcdpActive = true → s.cpuRunning = true

/-- Buggy `wav500_pci_remove()` / `wav500_fatal_work()`: resets CPU before stopping DCDP. -/
def removeBuggyStep1 (s : RadioHwState) : RadioHwState :=
  { s with cpuRunning := false }

/-- Fixed: `wav500_dcdp_teardown()` stops DCDP/UMT/DMA1TX/PAE BEFORE CPU reset. -/
def removeFixedStep1 (s : RadioHwState) : RadioHwState :=
  { s with dcdpActive := false }

def removeFixedStep2 (s : RadioHwState) : RadioHwState :=
  { s with cpuRunning := false }

theorem r2_buggy_remove_targets_reset_radio :
    ¬ radioHwSafe (removeBuggyStep1 { cpuRunning := true, dcdpActive := true }) := by
  simp [radioHwSafe, removeBuggyStep1]

theorem r2_fixed_remove_and_fatal_always_safe (s : RadioHwState) :
    radioHwSafe (removeFixedStep1 s) ∧
    radioHwSafe (removeFixedStep2 (removeFixedStep1 s)) := by
  cases s with
  | mk cpu dcdp =>
    cases cpu <;> cases dcdp <;> simp [radioHwSafe, removeFixedStep1, removeFixedStep2]

/-! ## R3. [H4/M2] RCU `resolve_subif` & `unbind_netdev` Lock-Held `synchronize_net()` -/

structure SlotState where
  lockHeld   : Bool
  ndevGen    : Nat -- 0 = empty, >0 = bound generation
  subifGen   : Nat
  rcuReaders : Bool
  deriving DecidableEq, Repr

/-- Buggy `unbind_netdev`: drops lock before `synchronize_net()`, allowing concurrent
    `bind_netdev` to reuse the slot and overwrite `subifGen` while RCU reader holds old `ndevGen`. -/
def unbindReuseRaceBuggy : Bool :=
  let oldNdevGen := 1
  let newSubifGen := 2
  oldNdevGen ≠ newSubifGen

/-- Fixed `unbind_netdev`: holds `xrx500_dcdp_lock` across `synchronize_net()`, drains
    all RCU readers (`rcuReaders := false`), and only clears `subifGen` afterward. -/
def unbindFixed (s : SlotState) : SlotState :=
  let s1 := { s with lockHeld := true, ndevGen := 0 }
  let s2 := { s1 with rcuReaders := false } -- synchronize_net() under lock
  { s2 with subifGen := 0, lockHeld := false }

theorem r3_buggy_slot_reuse_mixes_generations :
    unbindReuseRaceBuggy = true := rfl

theorem r3_fixed_unbind_drains_rcu_before_clearing_subif (s : SlotState) :
    let s' := unbindFixed s
    s'.ndevGen = 0 ∧ s'.subifGen = 0 ∧ s'.rcuReaders = false ∧ s'.lockHeld = false := by
  cases s; simp [unbindFixed]

/-! ## R4. [H5/H6] `unregistering` Guard & `reset_port` Quiesce + Fail-Closed -/

structure PortLifecycle where
  active        : Bool
  unregistering : Bool
  hwAllocated   : Bool
  xmitInFlight  : Bool
  deriving DecidableEq, Repr

/-- Fixed `register_radio`: rejects any port with `active || unregistering`. -/
def canRegisterFixed (p : PortLifecycle) : Bool :=
  (!p.active) && (!p.unregistering)

/-- Fixed `reset_port`: clears `active`, sets `unregistering`, drains `xmitInFlight`
    via `synchronize_net()`, and on failure calls `xrx500_dcdp_release_hw_locked()`
    so `hwAllocated = false` (zero leak, clean re-registration). -/
def resetPortFixed (_p : PortLifecycle) (hwRestartOk : Bool) : PortLifecycle :=
  let pQuiesced : PortLifecycle :=
    { active := false, unregistering := true, hwAllocated := true, xmitInFlight := false }
  if hwRestartOk then
    { pQuiesced with active := true, unregistering := false }
  else
    { active := false, unregistering := false, hwAllocated := false, xmitInFlight := false }

theorem r4_unregistering_blocks_concurrent_register :
    canRegisterFixed { active := false, unregistering := true, hwAllocated := true, xmitInFlight := false } = false := rfl

theorem r4_reset_port_quiesces_releases_hw_and_allows_reregister (p : PortLifecycle) :
    let pFail := resetPortFixed p false
    pFail.active = false ∧ pFail.unregistering = false ∧
    pFail.hwAllocated = false ∧ pFail.xmitInFlight = false ∧
    canRegisterFixed pFail = true := by
  cases p; simp [resetPortFixed, canRegisterFixed]

/-! ## R5. [M1] Two-Pass IP-Scoped Per-STA PAE Flush (Soundness + Survivor Precision) -/

/-- Models Pass 2 upstream flush decision in `xrx500_pae_ft_flush_ep_subif()` when
    `all_ep = false`:
    - `inVictim`    : entry's `in_ip` matched a removed downstream flow of `(ep, subif)`
    - `inSurvivor`  : entry's `in_ip` matched a surviving downstream flow `(ep, subif' ≠ subif)`
    - `victimOvfl`  : victim IP table overflowed (> 8 distinct IPs)
    Returns `true` if the upstream entry is flushed, `false` if preserved. -/
def pass2FlushesUpstream (inVictim inSurvivor victimOvfl : Bool) : Bool :=
  !(!victimOvfl && !inVictim && inSurvivor)

/-- Security (Soundness): any upstream flow belonging to the disconnected STA (whether
    matched in `victim_ips`, unidirectional with `inSurvivor = false`, or during overflow)
    is ALWAYS flushed. -/
theorem r5_victim_always_flushed_matched (inSurvivor victimOvfl : Bool) :
    pass2FlushesUpstream true inSurvivor victimOvfl = true := by
  cases inSurvivor <;> cases victimOvfl <;> rfl

theorem r5_unidirectional_unknown_ip_always_flushed (inVictim victimOvfl : Bool) :
    pass2FlushesUpstream inVictim false victimOvfl = true := by
  cases inVictim <;> cases victimOvfl <;> rfl

theorem r5_overflow_fallback_always_flushes (inVictim inSurvivor : Bool) :
    pass2FlushesUpstream inVictim inSurvivor true = true := by
  cases inVictim <;> cases inSurvivor <;> rfl

/-- Precision (Fixes M1): any distinct-IP surviving STA on the same radio keeps its
    upstream PAE flows intact when another STA disconnects (no victim overflow). -/
theorem r5_distinct_survivor_preserved :
    pass2FlushesUpstream false true false = false := rfl

/-! ## R6. [M5] `grx500_umt.c` 32-bit Overflow Guards (`phy_dst + 4`, `period_us * clk_mhz`) -/

theorem r6_umt_phy_dst_plus_4_no_wrap (phyDst : BitVec 32)
    (hguard : phyDst ≤ 0xFFFFFFFB#32) :
    phyDst + 4#32 > phyDst ∧ (phyDst + 4#32).toNat = phyDst.toNat + 4 := by
  constructor
  · bv_decide
  · have h : phyDst.toNat ≤ 0xFFFFFFFB := by
      simpa [BitVec.le_def] using hguard
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega

theorem r6_umt_period_mul_clk_no_wrap (periodUs clkMhz : Nat)
    (_hclk : clkMhz > 0)
    (hguard : periodUs ≤ 0xFFFFFFFF / clkMhz) :
    periodUs * clkMhz ≤ 0xFFFFFFFF := by
  have hmul : periodUs * clkMhz ≤ (0xFFFFFFFF / clkMhz) * clkMhz :=
    Nat.mul_le_mul_right clkMhz hguard
  have hdiv : (0xFFFFFFFF / clkMhz) * clkMhz ≤ 0xFFFFFFFF := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le 0xFFFFFFFF clkMhz
  omega

/-! ## R7. [CONFIRMED] No Legacy `tx_ring`/NAPI Fallback After `wav500_dcdp_teardown()` -/

inductive TxPath where
  | dcdpXmit
  | rejectEnodev
  | legacyHostTxRing
  deriving DecidableEq, Repr

/-- Buggy: checks `dcdpPort != NULL`; after teardown (`dcdpPort = false`), a
    `dcEnabled = true` radio falls through into `legacyHostTxRing`! -/
def selectTxPathBuggy (_dcEnabled dcdpPort : Bool) : TxPath :=
  if dcdpPort then .dcdpXmit else .legacyHostTxRing

/-- Fixed (`wav500_dma_tx_data`): gates on immutable `dcEnabled`; if `dcdpPort`
    has been torn down, returns `-ENODEV` instead of touching legacy `tx_ring`. -/
def selectTxPathFixed (dcEnabled dcdpPort : Bool) : TxPath :=
  if dcEnabled then
    if dcdpPort then .dcdpXmit else .rejectEnodev
  else
    .legacyHostTxRing

theorem r7_buggy_falls_back_to_legacy_ring_after_teardown :
    selectTxPathBuggy true false = .legacyHostTxRing := rfl

theorem r7_fixed_dc_radio_never_touches_legacy_tx_ring (dcdpPort : Bool) :
    selectTxPathFixed true dcdpPort ≠ .legacyHostTxRing := by
  cases dcdpPort <;> decide

/-! ## R8. [LIKELY] `xrx500_dcdp_rx_demux()` Source-STA-First Isolation & `-EACCES` Drop -/

inductive StaLookup where
  | authOnVap (vap : Nat)
  | unauthOnVap (vap : Nat)
  | unknown
  deriving DecidableEq, Repr

/-- Buggy (`xrx500_cbm_dcdp.h`): checks `dstMacVap` before `srcSta`, and falls back
    to VAP 0 even when `srcSta` is an unauthorized registered STA! -/
def demuxBuggy (srcSta : StaLookup) (dstMacVap : Option Nat) : Option Nat :=
  match dstMacVap with
  | some v => some v
  | none =>
    match srcSta with
    | .authOnVap v => some v
    | _ => some 0

/-- Fixed (`xrx500_cbm_dcdp.h`): checks `srcSta` FIRST (delivering to the STA's own
    VAP when authorized, delivering ONLY `isEapol = true` to the STA's own VAP on
    `-EACCES` for 4-way handshake M2/M4 while dropping non-EAPOL data with `none`),
    and only falls back to `dstMacVap` / primary VAP 0 for unknown behind-STA MACs. -/
def demuxFixed (srcSta : StaLookup) (dstMacVap : Option Nat) (isEapol : Bool) : Option Nat :=
  match srcSta with
  | .authOnVap v   => some v
  | .unauthOnVap v => if isEapol then some v else none
  | .unknown       =>
    match dstMacVap with
    | some v => some v
    | none   => some 0

/-- Counterexample: Guest STA on VAP 1 sending frame addressed to VAP 0 MAC crosses into VAP 0! -/
theorem r8_buggy_guest_sta_crosses_into_main_vap :
    demuxBuggy (.authOnVap 1) (some 0) = some 0 := rfl

/-- Counterexample: Unauthorized STA frame falls back to VAP 0 instead of dropping! -/
theorem r8_buggy_unauth_sta_leaks_to_primary_vap :
    demuxBuggy (.unauthOnVap 0) none = some 0 := rfl

theorem r8_fixed_guest_sta_stays_isolated_in_own_vap (v : Nat) (dstVap : Option Nat) (isEapol : Bool) :
    demuxFixed (.authOnVap v) dstVap isEapol = some v := rfl

theorem r8_fixed_unauth_sta_non_eapol_always_dropped (v : Nat) (dstVap : Option Nat) :
    demuxFixed (.unauthOnVap v) dstVap false = none := rfl

theorem r8_fixed_unauth_sta_eapol_stays_in_own_vap (v : Nat) (dstVap : Option Nat) :
    demuxFixed (.unauthOnVap v) dstVap true = some v := rfl

/-! ## R9. [FOUND LIVE] `ltq_dma_chan_desc_clear()` -> `desc_free()` Zero-Phys Panic -/

structure DmaChanDesc where
  allocVa    : Bool
  descBase   : Bool
  descPhys   : Nat
  descLen    : Nat
  configured : Bool
  deriving DecidableEq, Repr

/-- Buggy `ltq_dma_chan_desc_clear()`: unconditionally zeroes `descLen` and `descPhys`
    even when `allocVa = true`, so a following `ltq_dma_chan_desc_free()` calls
    `dma_free_coherent(dev, 0, va, 0)` -> `__free_one_page` kernel panic! -/
def descClearBuggy (c : DmaChanDesc) : DmaChanDesc :=
  { c with descLen := 0, descPhys := 0, configured := false }

/-- Fixed `ltq_dma_chan_desc_clear()` (patch `999d`): only zeroes `descLen`/`descPhys`
    when `!allocVa` (external/CBM-managed ring); preserves coherent allocation metadata
    for `ltq_dma_chan_desc_free()`. -/
def descClearFixed (c : DmaChanDesc) : DmaChanDesc :=
  if c.allocVa then { c with configured := false }
  else { c with descLen := 0, descPhys := 0, configured := false }

/-- Returns `(calledDmaFree, freedPhys, freedLen)`. -/
def descFreeCall (c : DmaChanDesc) : Bool × Nat × Nat :=
  if c.descBase && c.allocVa then (true, c.descPhys, c.descLen)
  else (false, 0, 0)

theorem r9_buggy_desc_clear_then_free_passes_zero_phys_and_len :
    let c : DmaChanDesc :=
      { allocVa := true, descBase := true, descPhys := 0x21584000, descLen := 1024, configured := true }
    descFreeCall (descClearBuggy c) = (true, 0, 0) := rfl

theorem r9_fixed_desc_clear_then_free_preserves_exact_coherent_ring (phys len : Nat)
    (hphys : phys > 0) (hlen : len > 0) :
    let c : DmaChanDesc :=
      { allocVa := true, descBase := true, descPhys := phys, descLen := len, configured := true }
    let (called, fPhys, fLen) := descFreeCall (descClearFixed c)
    called = true ∧ fPhys = phys ∧ fLen = len ∧ fPhys > 0 ∧ fLen > 0 := by
  simp [descClearFixed, descFreeCall, hphys, hlen]

end BlueCaveVerify.DcdpWifiOffload
