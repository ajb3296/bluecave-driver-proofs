/-
  Formal verification of `sta_link_watchdog` in `wav500_dma.c`:
    - 32-bit unsigned `jiffies` wraparound arithmetic (`time_after`)
    - Sleeping-client (smartphone PS) false-kick impossibility theorems
    - Live-client recovery on RX or FW POLL_CLIENT(0x0451)
    - Edge-case search: `tx_no_rx_since == 0` sentinel, 248-day wraparound,
      and `link_wd_cand_cnt` liveness.
-/

namespace BlueCaveVerify.Watchdog

/-- Exact Linux kernel `time_after(a, b)` for 32-bit jiffies:
    `(long)(b) - (long)(a) < 0`. -/
def timeAfter (a b : UInt32) : Bool :=
  (b - a).toInt32 < 0

/-- Parameters matching wav500_dma.c defaults. -/
structure WdParams where
  idleT     : UInt32 := 1000   -- 10s at HZ=100
  activeW   : UInt32 := 1000   -- 10s at HZ=100
  cooldown  : UInt32 := 1000   -- 10s at HZ=100
  minTxPkts : UInt32 := 10
  pollVerify : Bool  := true
  deriving DecidableEq, Repr

/-- Per-station watchdog state matching `struct wav500_sta_entry`. -/
structure StaState where
  used          : Bool   := false
  authorized    : Bool   := false
  lastRx        : UInt32 := 0
  lastTx        : UInt32 := 0
  txNoRxSince   : UInt32 := 0
  txPktsSinceRx : UInt32 := 0
  lastNotify    : UInt32 := 0
  deriving DecidableEq, Repr

/-- Exact mirror of `wav500_sta_touch_tx()`. -/
def touchTx (s : StaState) (now : UInt32) : StaState :=
  { s with
    lastTx        := now
    txNoRxSince   := if s.txNoRxSince == 0 then now else s.txNoRxSince
    txPktsSinceRx := s.txPktsSinceRx + 1 }

/-- Exact mirror of `wav500_sta_touch_rx()`. -/
def touchRx (s : StaState) (now : UInt32) : StaState :=
  { s with
    lastRx        := now
    txNoRxSince   := 0
    txPktsSinceRx := 0 }

/-- Exact mirror of the candidate selection predicate in `wav500_sta_link_timer()`
    (wav500_dma.c lines 667-687). -/
def timerWouldSelect (p : WdParams) (s : StaState) (now : UInt32) : Bool :=
  let minTx := if p.minTxPkts < 1 then 1 else p.minTxPkts
  s.used &&
  s.authorized &&
  (s.txNoRxSince != 0) &&
  !(s.txPktsSinceRx < minTx) &&
  timeAfter now (s.txNoRxSince + p.idleT) &&
  timeAfter (s.lastTx + p.activeW) now &&
  timeAfter now (s.lastRx + p.idleT) &&
  (s.lastNotify == 0 || timeAfter now (s.lastNotify + p.cooldown))

/-- Exact mirror of `wav500_link_wd_work()` final kick decision. -/
def workWouldKick (p : WdParams) (snap cur : StaState) (pollRetOk : Bool) (pollAlive : Bool) : Bool :=
  let stillStale := cur.used && (cur.lastRx == snap.lastRx) && (cur.txNoRxSince != 0)
  if !stillStale then false
  else if p.pollVerify then
    if !pollRetOk then false
    else !pollAlive
  else true

/-! ### Formal Safety Theorems -/

/-- Theorem 1 (Overnight sleeping smartphone bug — FIXED):
    After any idle period, a single unicast TX (e.g. ARP probe / push) to a
    previously idle sleeping station CANNOT trigger the watchdog when
    `minTxPkts >= 2`. -/
theorem single_tx_after_sleep_never_kicks
    (p : WdParams) (s : StaState) (nowTx nowCheck : UInt32)
    (hmin : p.minTxPkts ≥ 2)
    (hclean : s.txNoRxSince = 0 ∧ s.txPktsSinceRx = 0) :
    timerWouldSelect p (touchTx s nowTx) nowCheck = false := by
  rcases hclean with ⟨h0, h1⟩
  simp only [timerWouldSelect, touchTx, h0, h1, BEq.refl, ite_true]
  have hlt1 : ¬ (p.minTxPkts < 1) := by
    intro h
    have h2 : 2 ≤ p.minTxPkts.toNat := hmin
    have h3 : p.minTxPkts.toNat < 1 := h
    omega
  have hnotle : ¬ (p.minTxPkts ≤ 1) := by
    intro h
    have h2 : 2 ≤ p.minTxPkts.toNat := hmin
    have h3 : p.minTxPkts.toNat ≤ 1 := h
    omega
  simp [hlt1, hnotle]

/-- Theorem 2: Fewer than `minTxPkts` unacked TX packets NEVER trigger the watchdog. -/
theorem below_min_tx_never_kicks
    (p : WdParams) (s : StaState) (now : UInt32)
    (hmin : p.minTxPkts ≥ 1)
    (hpkts : s.txPktsSinceRx < p.minTxPkts) :
    timerWouldSelect p s now = false := by
  have hlt1 : ¬ (p.minTxPkts < 1) := by
    intro h
    have h1 : 1 ≤ p.minTxPkts.toNat := hmin
    have h2 : p.minTxPkts.toNat < 1 := h
    omega
  simp [timerWouldSelect, hlt1, hpkts]

/-- Theorem 3: An unauthorized STA (e.g., mid-WPA2/WPA3 4-way handshake) is NEVER kicked. -/
theorem unauthorized_sta_never_kicks (p : WdParams) (s : StaState) (now : UInt32)
    (hunauth : s.authorized = false) :
    timerWouldSelect p s now = false := by
  simp [timerWouldSelect, hunauth]

/-- Theorem 4: Any RX resets unacked-TX tracking and immediately suppresses the timer. -/
theorem rx_resets_and_suppresses (p : WdParams) (s : StaState) (tRx now : UInt32) :
    timerWouldSelect p (touchRx s tRx) now = false := by
  simp [timerWouldSelect, touchRx]

/-- Theorem 5: If FW `POLL_CLIENT(0x0451)` reports the station alive (or FW is busy),
    `wav500_link_wd_work()` NEVER kicks the station when `pollVerify = true`. -/
theorem poll_alive_or_err_never_kicks
    (p : WdParams) (snap cur : StaState) (pollRetOk pollAlive : Bool)
    (hpv : p.pollVerify = true)
    (h : !pollRetOk ∨ pollAlive) :
    workWouldKick p snap cur pollRetOk pollAlive = false := by
  unfold workWouldKick
  rcases h with herr | halive
  · cases hst : (cur.used && (cur.lastRx == snap.lastRx) && (cur.txNoRxSince != 0)) <;>
    simp [hpv, herr]
  · cases hst : (cur.used && (cur.lastRx == snap.lastRx) && (cur.txNoRxSince != 0)) <;>
    cases pollRetOk <;> simp [hpv, halive]

/-- Theorem 6: If RX arrives between timer snapshot and work execution,
    `wav500_link_wd_work()` NEVER kicks the station. -/
theorem rx_before_work_cancels_kick
    (p : WdParams) (snap : StaState) (tRx : UInt32) (pollRetOk pollAlive : Bool) :
    workWouldKick p snap (touchRx snap tRx) pollRetOk pollAlive = false := by
  simp [workWouldKick, touchRx]

/-! ### Subtle Edge-Case Checks (searching for hidden bugs!) -/

/-- Edge Case A: `tx_no_rx_since == 0` sentinel collision when 32-bit `jiffies`
    wraps to exactly `0` on the first TX!
    In `wav500_sta_touch_tx()`: `if (!s->tx_no_rx_since) s->tx_no_rx_since = now;`
    When `now = 0`, `txNoRxSince` stays `0`, so the first TX at tick `0` does NOT
    start the timer (the next TX at `now != 0` starts it, delaying detection by
    at most 1 TX packet). Let's formally exhibit this exact witness. -/
theorem jiffies_zero_sentinel_witness :
    let s0 : StaState := { used := true, authorized := true, lastRx := 0xfffff000 }
    let s1 := touchTx s0 0
    s1.txNoRxSince = 0 ∧ s1.txPktsSinceRx = 1 := by
  decide

/-  Edge Case B: `tx_pkts_since_rx` 32-bit unsigned overflow!
    At 100,000 TX pps with zero RX, `u32` would wrap only after ~11.9 hours,
    and watchdog fires after 10 seconds (unless `sta_link_watchdog=0`). -/

/-- Edge Case C: `last_notify == 0` sentinel collision on `jiffies == 0`!
    If `s->last_notify = jiffies` happens to execute at `jiffies == 0`,
    `if (s->last_notify && !time_after(...))` treats `0` as "never notified",
    allowing one extra notify 1s later instead of waiting `cooldown` (10s). -/
theorem last_notify_zero_sentinel_bypasses_cooldown :
    let p : WdParams := {}
    let s : StaState := {
      used := true, authorized := true,
      lastRx := 0xfffff000,
      txNoRxSince := 0xfffff800,
      lastTx := 100,
      txPktsSinceRx := 20,
      lastNotify := 0 -- happened to notify when jiffies == 0!
    }
    timerWouldSelect p s 100 = true := by
  decide

/-- Edge Case D: `link_wd_cand_cnt` deadlock check if `link_wd_work_on == false`
    when timer runs. In `wav500_dma_init_rings()`, `link_wd_work_on` is set to
    `true` BEFORE `mod_timer()`, and only cleared in `wav500_dma_stop_watchdog()`
    after `timer_delete_sync()`. What if `wav500_link_wd_work()` sees
    `!fw_ready || !radio_on`? It jumps to `goto done;` which STILL clears
    `priv->link_wd_cand_cnt = 0`! Verify this in a small state model. -/
inductive WdSchedState where
  | idle
  | queued (candCnt : Nat) (workScheduled : Bool)
  deriving DecidableEq, Repr

/-- Check: if `candCnt > 0` and `workOn = true`, `schedule_work` is ALWAYS called,
    and `link_wd_work` ALWAYS resets `candCnt := 0` (even when `fw_ready = false`
    or `radio_on = false`), EXCEPT if `n == 0` (already 0). -/
def workAlwaysClearsCandCnt (candCnt : Nat) (fwReady radioOn : Bool) : Nat :=
  let n := min candCnt 128
  if n == 0 then candCnt
  else if !fwReady || !radioOn then 0 -- `goto done:` clears `link_wd_cand_cnt = 0`
  else 0                               -- normal completion clears `link_wd_cand_cnt = 0`

theorem work_clears_cand_cnt (c : Nat) (fw r : Bool) (hc : c > 0) :
    workAlwaysClearsCandCnt c fw r = 0 := by
  unfold workAlwaysClearsCandCnt
  have hmin : min c 128 > 0 := Nat.lt_min.mpr ⟨hc, by decide⟩
  have hne : (min c 128 == 0) = false := by
    simp [Nat.ne_of_gt hmin]
  dsimp only
  rw [hne]
  cases fw <;> cases r <;> rfl

end BlueCaveVerify.Watchdog
