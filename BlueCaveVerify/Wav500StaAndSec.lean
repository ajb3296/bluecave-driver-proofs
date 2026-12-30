/-
  Formal verification of WAV500 STA table / port-control and 802.11w MFP IGTK
  BIP-CMAC-128 security state machines:
    - `wav500_cfg.c` (`add_station`, `del_one_sta`, `ndo_fill_forward_path`,
                      `add_key`, `del_key`, `set_default_mgmt_key`, `mgmt_tx`,
                      `wav500_is_robust_mgmt_bcast`)
    - `wav500_dma.c` (`wav500_sta_register`, `wav500_sta_touch_tx`, `wav500_sta_touch_rx`)
    - `wav500_ipc.c` (`wav500_umi_set_key`, `wav500_umi_set_default_key`)
-/

namespace BlueCaveVerify.Wav500StaAndSec

/-! ### 1. STA Deletion Quiesce Order (`wav500_cfg.c:889-901`) -/

structure StaDelState where
  hostRegistered : Bool := true
  fwActive       : Bool := true
  txAfterFwStop  : Bool := false -- CSM GroupID=10 MAC_FATAL hazard!
  deriving DecidableEq, Repr

/-- Exact mirror of current `wav500_del_one_sta()` (`wav500_cfg.c:889-901`):
    sends `UMI_STOP_TRAFFIC` / `UMI_STA_REMOVE` BEFORE `wav500_sta_unregister()`.
    A concurrent TX on another CPU observes `hostRegistered = true` after `fwActive = false`! -/
theorem bug_del_one_sta_tx_races_fw_remove :
    let s0 : StaDelState := { hostRegistered := true, fwActive := true }
    -- Step 1: del_one_sta sends UMI_STOP_TRAFFIC + UMI_STA_REMOVE
    let s1 : StaDelState := { s0 with fwActive := false }
    -- Step 2: concurrent CPU runs wav500_dma_tx_data() -> sees hostRegistered == true!
    let s2 : StaDelState :=
      if s1.hostRegistered then { s1 with txAfterFwStop := !s1.fwActive } else s1
    -- Step 3: del_one_sta finally calls wav500_sta_unregister()
    let s3 : StaDelState := { s2 with hostRegistered := false }
    s3.txAfterFwStop = true := by
  decide

/-- Theorem 1.2 (Fixed quiesce order): Unregistering host STA FIRST (plus RCU/lock
    drain) makes `txAfterFwStop = true` impossible! -/
theorem fixed_del_one_sta_prevents_post_stop_tx (s0 : StaDelState)
    (hclean : s0.txAfterFwStop = false) :
    let s1 : StaDelState := { s0 with hostRegistered := false }
    let s2 : StaDelState :=
      if s1.hostRegistered then { s1 with txAfterFwStop := !s1.fwActive } else s1
    let s3 : StaDelState := { s2 with fwActive := false }
    s3.txAfterFwStop = false := by
  simp [hclean]

/-! ### 2. `add_station` SID >= 128 Bounds & `sta_by_sid` Bijection (`wav500_dma.c:957,989`) -/

def WAV500_MAX_SID : Nat := 128

/-- HIDDEN BUG 2.1 (`wav500_cfg.c:858`, `wav500_dma.c:989`):
    If FW returns `sid = 128` (`WAV500_MAX_SID`), `sta_register` succeeds without
    writing `sta_by_sid[sid]`, while RX lookup requires `sid < 128 && sid != 0x80`
    -> 100% of RX frames for that STA are silently dropped! -/
def staRegisterAcceptsSid (_sid : Nat) : Bool := true -- no bounds check in current code!
def rxLookupAcceptsSid (sid : Nat) : Bool := (sid < WAV500_MAX_SID) && (sid != 0x80)

theorem bug_add_station_sid128_breaks_rx :
    staRegisterAcceptsSid 128 = true ∧ rxLookupAcceptsSid 128 = false := by
  decide

/-! ### 3. Lockless `wav500_sta_touch_tx` vs `wav500_sta_touch_rx` Lost-Reset Race -/

structure StaCounterRace where
  txPkts      : Nat := 50
  txNoRxSince : Nat := 100
  deriving DecidableEq, Repr

/-- HIDDEN BUG 3.1 (`wav500_dma.c:426-448, 2101`):
    `wav500_sta_touch_tx()` runs AFTER `spin_unlock(&priv->tx_lock)` and performs a
    non-atomic `WRITE_ONCE(tx_pkts_since_rx, READ_ONCE(tx_pkts_since_rx) + 1)` that
    races with RX's `WRITE_ONCE(tx_pkts_since_rx, 0)`: RX resets to `0`, then TX
    writes back stale `51` (lost reset!). -/
theorem bug_sta_touch_tx_rx_lost_reset_race :
    let s0 : StaCounterRace := { txPkts := 50, txNoRxSince := 100 }
    -- CPU 0 (TX) reads txPkts = 50
    let txRead := s0.txPkts
    -- CPU 1 (RX) resets both fields to 0
    let s1 : StaCounterRace := { txPkts := 0, txNoRxSince := 0 }
    -- CPU 0 (TX) writes back txRead + 1 = 51!
    let s2 : StaCounterRace := { s1 with txPkts := txRead + 1 }
    s2.txPkts = 51 ∧ s2.txNoRxSince = 0 := by
  decide

/-! ### 4. `wav500_ndo_fill_forward_path` Ignores `sta->authorized` (`wav500_cfg.c:275-291`) -/

/-- HIDDEN BUG 4.1: `ndo_fill_forward_path` checks only `sta_find_sid` (exists),
    ignoring `authorized`, violating fail-closed 802.1X/WPA port control! -/
def currentOffloadAllows (staExists _staAuthorized : Bool) : Bool := staExists
def strictPortAllows (staExists staAuthorized : Bool) : Bool := staExists && staAuthorized

theorem bug_flow_offload_bypasses_preauth_port_control :
    currentOffloadAllows true false = true ∧ strictPortAllows true false = false := by
  decide

/-! ### 5. 802.11w MFP IGTK BIP-CMAC-128 Security State Machine (`wav500_cfg.c:810,1015-1131`) -/

structure IgtkState where
  valid4 : Bool := false
  valid5 : Bool := false
  active : Nat  := 0 -- 0=none, 4=slot0, 5=slot1
  ipn4   : Nat  := 0
  ipn5   : Nat  := 0
  deriving DecidableEq, Repr

def IgtkState.activeIsValid (s : IgtkState) : Bool :=
  match s.active with
  | 4 => s.valid4
  | 5 => s.valid5
  | _ => false

/-- Exact mirror of current `wav500_cfg_set_default_mgmt_key()` (`wav500_cfg.c:810-824`):
    sets `igtk_active = key_index` WITHOUT checking `igtk_valid[key_index - 4]`! -/
def setDefaultMgmtKeyBuggy (s : IgtkState) (idx : Nat) : IgtkState :=
  if idx == 4 || idx == 5 then { s with active := idx } else s

/-- Exact mirror of fixed `set_default_mgmt_key()` (requires installed valid slot). -/
def setDefaultMgmtKeyFixed (s : IgtkState) (idx : Nat) : IgtkState :=
  if idx == 4 && s.valid4 then { s with active := 4 }
  else if idx == 5 && s.valid5 then { s with active := 5 }
  else s

/-- CRITICAL SECURITY BUG 5.1 (`wav500_cfg.c:810-824, 1067`):
    With IGTK 4 installed and active, calling `set_default_mgmt_key(5)` when slot 5
    is NOT installed sets `igtk_active = 5`. Subsequent broadcast Deauth/Disassoc
    frames see `igtk_valid[1] == false` and transmit **UNSIGNED (fail-OPEN)**! -/
theorem bug_igtk_set_default_uninstalled_causes_fail_open :
    let s0 : IgtkState := { valid4 := true, valid5 := false, active := 4 }
    let s1 := setDefaultMgmtKeyBuggy s0 5
    s0.activeIsValid = true ∧ s1.active = 5 ∧ s1.activeIsValid = false := by
  decide

/-- Theorem 5.2 (Fixed `set_default_mgmt_key` preserves `active ∈ {4,5} → activeIsValid`): -/
theorem fixed_igtk_preserves_valid (s : IgtkState) (idx : Nat)
    (hinv : s.active == 4 || s.active == 5 → s.activeIsValid = true) :
    let s' := setDefaultMgmtKeyFixed s idx
    (s'.active == 4 || s'.active == 5) → s'.activeIsValid = true := by
  unfold setDefaultMgmtKeyFixed IgtkState.activeIsValid at *
  split <;> rename_i h1
  · simp_all
  · split <;> rename_i h2
    · simp_all
    · exact hinv

/-- CRITICAL SECURITY BUG 5.3 (`wav500_cfg.c:1069` — 48-bit IPN silent wraparound):
    `ipn = ++vif->igtk_ipn[slot] & 0xffffffffffffULL;`
    When `igtk_ipn[slot] == 2^48 - 1`, incrementing wraps `ipn` silently to `0`
    (reusing nonce `0` under the same IGTK key!). -/
def IPN_MAX : Nat := 0xffffffffffff -- 2^48 - 1

theorem bug_igtk_48bit_ipn_silent_wrap_to_zero :
    let ipnPrev := IPN_MAX
    let ipnSent := (ipnPrev + 1) &&& IPN_MAX
    ipnSent = 0 ∧ ipnSent ≤ ipnPrev := by
  decide

/-- Theorem 5.4 (Fixed 48-bit IPN guard): Rejecting TX when `ipnPrev ≥ IPN_MAX`
    guarantees strict monotonicity `ipnPrev < ipnSent ≤ IPN_MAX` (zero nonce reuse!). -/
theorem fixed_igtk_ipn_strictly_monotonic (ipnPrev : Nat) (h : ipnPrev < IPN_MAX) :
    let ipnSent := ipnPrev + 1
    ipnPrev < ipnSent ∧ ipnSent ≤ IPN_MAX := by
  unfold IPN_MAX at *
  omega

/-- HIDDEN BUG 5.5 (`wav500_cfg.c:1030` `wav500_is_robust_mgmt_bcast`):
    Line 1030 returns `true` for `ieee80211_has_protected(fc) == true`, violating
    IEEE 802.11-2020 §12.5.4.3.2 (BIP applies ONLY to `Protected == 0` frames!). -/
def isRobustBcastBuggy (isMcast hasProtected : Bool) : Bool :=
  if !isMcast then false
  else if hasProtected then true -- BUG! Should be `false`!
  else true

def isRobustBcastSpec (isMcast hasProtected : Bool) : Bool :=
  isMcast && !hasProtected

theorem bug_bip_signs_protected_frames :
    isRobustBcastBuggy true true = true ∧ isRobustBcastSpec true true = false := by
  decide

end BlueCaveVerify.Wav500StaAndSec
