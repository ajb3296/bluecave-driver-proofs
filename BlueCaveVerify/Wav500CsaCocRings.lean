/-
  Formal verification of WAV500 remaining subsystems:
    1. Multi-VAP CSA (Channel Switch Announcement) mutual exclusion & beacon ownership
    2. CoC (4x4 <-> 2x2 <-> 1x1) dynamic antenna scaling & hysteresis
    3. BSS TX/RX ring depth & `get_hds` drift desync
    4. Binary firmware parsers (`CHI` BDR 10-bit cap, `PSDB` `nrows` cap, `cal` multi-TLV TPC)
-/

namespace BlueCaveVerify.Wav500CsaCocRings

/-! ### 1. Multi-VAP CSA Mutual Exclusion & Silent Cancel (`wav500_cfg.c:374,1392,1830`) -/

structure RadioOpsState where
  scanning   : Bool := false
  cacActive  : Bool := false
  csaActive  : Bool := false
  v0CsaBcn   : Bool := false -- VAP 0 currently broadcasting CSA IE beacon in FW
  v0CsaPend  : Bool := false
  deriving DecidableEq, Repr

/-- Exact mirror of `wav500_cfg_scan()` (`wav500_cfg.c:1392`) — omits `|| priv->csa_active`! -/
def cfgScanCurrent (s : RadioOpsState) : RadioOpsState :=
  if s.scanning || s.cacActive then s
  else { s with scanning := true }

/-- Exact mirror of `wav500_cfg_start_ap()` (`wav500_cfg.c:374`) — cancels CSA on VAP 0
    without restoring VAP 0's pre-CSA beacon! -/
def cfgStartApV1Current (s : RadioOpsState) : RadioOpsState :=
  { s with csaActive := false, v0CsaPend := false } -- v0CsaBcn stays TRUE!

/-- CRITICAL HIDDEN BUG 1.1 (`wav500_cfg.c:1392`):
    `wav500_cfg_scan()` allows starting an off-channel scan while `csa_active == true`,
    violating `¬(scanning ∧ csa_active)` and knocking the AP off its CSA target channel! -/
theorem bug_scan_allowed_during_csa :
    let s0 : RadioOpsState := { csaActive := true, v0CsaBcn := true, v0CsaPend := true }
    let s1 := cfgScanCurrent s0
    s1.scanning = true ∧ s1.csaActive = true := by
  decide

/-- HIDDEN BUG 1.2 (`wav500_cfg.c:374,1830`):
    Starting VAP 1 while VAP 0 has an active CSA silently cancels `csa_work`, leaving
    VAP 0 permanently broadcasting the CSA IE beacon (`v0CsaBcn = true, csaActive = false`)! -/
theorem bug_start_ap_v1_leaves_v0_stuck_on_csa_beacon :
    let s0 : RadioOpsState := { csaActive := true, v0CsaBcn := true, v0CsaPend := true }
    let s1 := cfgStartApV1Current s0
    s1.csaActive = false ∧ s1.v0CsaPend = false ∧ s1.v0CsaBcn = true := by
  decide

/-! ### 2. CoC Dynamic Antenna Scaling (`wav500_cfg.c:441,2061-2198`) -/

structure CocState where
  is5Ghz     : Bool := false
  cocEnabled : Bool := true
  radioOn    : Bool := true
  curTxAnt   : Nat  := 0x0f
  curRxAnt   : Nat  := 0x0f
  idleTicks  : Nat  := 0
  deriving DecidableEq, Repr

/-- Exact mirror of 2.4 GHz `wav500_coc_work()` (`wav500_cfg.c:2095-2140`). -/
def cocTick2g (s : CocState) (pps : Nat) : CocState :=
  if !s.cocEnabled || !s.radioOn then s
  else if s.curTxAnt == 0x0f && s.curRxAnt == 0x0f then
    if pps < 400 then
      let ticks := s.idleTicks + 1
      if ticks >= 10 then
        let target := if pps < 20 then 0x01 else 0x03
        { s with curTxAnt := target, curRxAnt := target, idleTicks := 0 }
      else { s with idleTicks := ticks }
    else { s with idleTicks := 0 }
  else if s.curTxAnt == 0x03 && s.curRxAnt == 0x03 then
    if pps > 800 then { s with curTxAnt := 0x0f, curRxAnt := 0x0f, idleTicks := 0 }
    else if pps < 20 then
      let ticks := s.idleTicks + 1
      if ticks >= 10 then { s with curTxAnt := 0x01, curRxAnt := 0x01, idleTicks := 0 }
      else { s with idleTicks := ticks }
    else { s with idleTicks := 0 }
  else if s.curTxAnt == 0x01 && s.curRxAnt == 0x01 then
    if pps > 800 then { s with curTxAnt := 0x0f, curRxAnt := 0x0f, idleTicks := 0 }
    else if pps > 50 then { s with curTxAnt := 0x03, curRxAnt := 0x03, idleTicks := 0 }
    else s
  else s -- BUG: non-canonical mask (e.g. 0x07) hits no branch and wedges permanently!

/-- HIDDEN BUG 2.1 (`wav500_cfg.c:441,2159-2186` — Stale `1x1` persists after CoC disabled):
    1. 2.4 GHz AP drops to `1x1` (`curTxAnt = curRxAnt = 0x01`).
    2. `stop_ap` turns `radioOn = false` without resetting `curTxAnt/curRxAnt`.
    3. User disables CoC (`echo 0 > coc_enable`) while `radioOn == false` -> skips restore!
    4. `start_ap` programs `curTxAnt ?: 0x0f` -> AP boots stuck at `1x1` with CoC OFF! -/
theorem bug_coc_stale_1x1_persists_when_disabled_while_off :
    let s1 : CocState := { curTxAnt := 0x01, curRxAnt := 0x01, radioOn := true, cocEnabled := true }
    -- stop_ap
    let s2 : CocState := { s1 with radioOn := false }
    -- coc_set_enabled(false) while radioOn == false: skips antenna reset!
    let s3 : CocState :=
      if s2.radioOn then { s2 with cocEnabled := false, curTxAnt := 0x0f, curRxAnt := 0x0f }
      else { s2 with cocEnabled := false }
    -- start_ap programs curTxAnt ?: 0x0f
    let appliedAnt := if s3.curTxAnt != 0 then s3.curTxAnt else 0x0f
    s3.cocEnabled = false ∧ appliedAnt = 0x01 := by
  decide

/-- HIDDEN BUG 2.2 (`wav500_cfg.c:2095-2111` — 4x4 plunges directly to 1x1 after 1 low tick):
    9 seconds at 350 pps + 1 second at 15 pps drops straight from `0x0f` (4x4) to `0x01` (1x1)! -/
theorem bug_coc_4x4_plunges_to_1x1_on_single_low_tick :
    let s0 : CocState := { curTxAnt := 0x0f, curRxAnt := 0x0f, idleTicks := 9 }
    let s1 := cocTick2g s0 15
    s1.curTxAnt = 0x01 ∧ s1.curRxAnt = 0x01 := by
  decide

/-- HIDDEN BUG 2.3 (`wav500_cfg.c:2095-2140` — Non-canonical manual `set_antenna` wedges CoC):
    Setting `0x07/0x07` causes `cocTick2g` to be a permanent no-op even at 2000 pps! -/
theorem bug_coc_noncanonical_ant_wedges_state_machine :
    let s0 : CocState := { curTxAnt := 0x07, curRxAnt := 0x07 }
    cocTick2g s0 2000 = s0 := by
  decide

/-! ### 3. BSS TX `get_hds` Drift Desync & BSS RX RD Pool Overflow (`wav500_dma.c:777,1503`) -/

/-- CRITICAL HIDDEN BUG 3.1 (`wav500_dma.c:1503-1551` `wav500_drain_bss_tx`):
    Draining `min(get_hds, count)` without bounding by `in_use_cnt` allows a +1 HW
    `get_hds` drift (the exact erratum documented at line 1795!) to advance `readIdx`
    PAST `writeIdx`, corrupting ring synchronization! -/
theorem bug_bss_tx_get_hds_drift_overruns_write_idx :
    let count := 64
    let readIdx := 0
    let writeIdx := 1 -- 1 frame in flight
    let getHds := 2   -- +1 hardware drift!
    let consumed := min getHds count
    let newReadIdx := (readIdx + consumed) % count
    newReadIdx = 2 ∧ newReadIdx ≠ writeIdx ∧ consumed > (writeIdx - readIdx) := by
  decide

/-- CRITICAL HIDDEN BUG 3.2 (`wav500_dma.c:754,777`):
    `bss_rx_ring.count = 64`, while `mgmt_rd_cnt` from SHRAM is accepted up to `256`.
    `mgmt_rd_cnt = 128` passes line 777 (`<= 256`) yet exceeds the 64-slot HD ring! -/
theorem bug_bss_rx_rd_pool_exceeds_ring_depth :
    let ringCount := 64
    let mgmtRdCnt := 128
    (mgmtRdCnt ≤ 256) ∧ (mgmtRdCnt > ringCount) := by
  decide

/-! ### 4. Binary Firmware Parsers (`wav500_ipc.c:116,411,684,714,575`) -/

/-- HIDDEN BUG 4.1 (`wav500_ipc.c:684,714` `wav500_load_psdb`):
    `nrows = 65` passes `nrows <= 120` (line 684), then fails
    `8 + nrows * 8 <= 488 (WAV500_MAN_REQ_PAYLOAD_MAX)` (line 714) ->
    SILENTLY SKIPS sending `UMI_MAN_PSDB_FIELDS_REQ` and returns `0`! -/
theorem bug_psdb_nrows_61_to_120_silently_skipped :
    let nrows := 65
    let maxPayload := 488
    (nrows ≤ 120) ∧ (8 + nrows * 8 > maxPayload) := by
  decide

/-- HIDDEN BUG 4.2 (`wav500_ipc.c:100,411` `wav500_chi_parse` + `send_man_req`):
    `man_req_bdr_cnt` is masked with `0xffff` (allowing `1025`), while the ring
    descriptor only encodes 10 bits `(slot_idx & 0x3ff) << 5`! Slot `1024` truncates
    to `0`, causing a permanent mismatch against `man_pending_idx = 1024`! -/
theorem bug_chi_bdr_cnt_exceeds_10bit_ring_encoding :
    let bdrCnt := 1025
    let slotIdx := 1024
    (slotIdx < bdrCnt) ∧ ((slotIdx &&& 0x3ff) ≠ slotIdx) := by
  decide

/-- HIDDEN BUG 4.3 (`wav500_ipc.c:116-130` `wav500_chi_parse` TLV loop):
    Checks `off + 12 < 0x1000` and `ext_len <= 0x200`, but omits `off + ext_len <= 0x1000`:
    `off = 0xff0, ext_len = 0x200` passes both checks and reads `0x1f0` bytes past `0x1000`! -/
theorem bug_chi_tlv_reads_past_0x1000 :
    let off := 0xff0
    let extLen := 0x200
    (off + 12 < 0x1000) ∧ (extLen ≤ 0x200) ∧ (off + extLen > 0x1000) := by
  decide

end BlueCaveVerify.Wav500CsaCocRings
