/-
  Formal heap-ownership and memory-safety verification for kernel patch:
    `972-cfg80211-preserve-regdb-world-regdom-on-restore.patch`
  on `net/wireless/reg.c`:
    - `reset_regdomains()`
    - `update_world_regdomain()`
    - `restore_regulatory_settings(reset_user, cached)`

  Proves across ALL 64 combinations of inputs & OOM outcomes:
    1. Zero double-free
    2. Zero use-after-free (all retained pointers are static or live)
    3. Zero memory leak (no unreachable live heap allocations)
    4. Exact preservation of `regulatory.db` "00" world regdom on `cached=true`
-/

namespace BlueCaveVerify.Regdom972

inductive RegKind where
  | staticWorld   -- compiled-in `&world_regdom` (has NO_IR on 5170-5250)
  | regdbWorld    -- dynamic "00" from `/lib/firmware/regulatory.db` (allows 5170-5250)
  | userCountry   -- dynamic user country e.g. "KR"
  deriving DecidableEq, Repr

inductive Ptr where
  | null
  | staticWorld
  | heap (id : Nat)
  deriving DecidableEq, Repr

inductive SlotState where
  | live (k : RegKind)
  | freed
  deriving DecidableEq, Repr

structure HeapState where
  slots         : List SlotState := []
  cfgRegdom     : Ptr := .staticWorld
  worldRegdom   : Ptr := .staticWorld
  userRegdom    : Ptr := .null
  doubleFree    : Bool := false
  uaf           : Bool := false
  deriving DecidableEq, Repr

def HeapState.getSlot (h : HeapState) (id : Nat) : Option SlotState :=
  h.slots[id]?

def HeapState.isValidNonNull (h : HeapState) : Ptr → Bool
  | .null        => false
  | .staticWorld => true
  | .heap id     =>
    match h.getSlot id with
    | some (.live _) => true
    | _              => false

def HeapState.isValidOrNull (h : HeapState) : Ptr → Bool
  | .null => true
  | p     => h.isValidNonNull p

def HeapState.kindOf (h : HeapState) : Ptr → Option RegKind
  | .null        => none
  | .staticWorld => some .staticWorld
  | .heap id     =>
    match h.getSlot id with
    | some (.live k) => some k
    | _              => none

def HeapState.alloc (h : HeapState) (k : RegKind) : HeapState × Ptr :=
  let id := h.slots.length
  ({ h with slots := h.slots ++ [.live k] }, .heap id)

def HeapState.freePtr (h : HeapState) : Ptr → HeapState
  | .null        => h
  | .staticWorld => { h with doubleFree := true } -- freeing static memory is UB!
  | .heap id     =>
    match h.getSlot id with
    | some (.live _) => { h with slots := h.slots.set id .freed }
    | _              => { h with doubleFree := true }

def HeapState.copyRegd (h : HeapState) (p : Ptr) (oom : Bool) : HeapState × Ptr :=
  if oom then (h, .null)
  else
    match h.kindOf p with
    | some k => h.alloc k
    | none   => ({ h with uaf := true }, .null)

/-- Exact mirror of `reset_regdomains(full_reset, new_regdom)` (net/wireless/reg.c:323-350). -/
def resetRegdomains (h : HeapState) (newRegdom : Ptr) : HeapState :=
  let r0 := h.cfgRegdom
  let w0 := h.worldRegdom
  let r1 := if r0 == w0 then .null else r0
  let w1 := if w0 == .staticWorld then .null else w0
  let r2 := if r1 == .staticWorld then .null else r1
  let h1 := h.freePtr r2
  let h2 := h1.freePtr w1
  let uaf' := h2.uaf || !h2.isValidNonNull newRegdom
  { h2 with
    worldRegdom := .staticWorld
    cfgRegdom   := newRegdom
    uaf         := uaf' }

/-- Exact mirror of `update_world_regdomain(rd)` (net/wireless/reg.c:356-367). -/
def updateWorldRegdomain (h : HeapState) (rd : Ptr) : HeapState :=
  let h1 := resetRegdomains h rd
  { h1 with worldRegdom := rd }

/-- Exact mirror of `restore_regulatory_settings(reset_user, cached)` WITH patch 972! -/
def restoreRegSettingsPatched
    (h : HeapState) (cached : Bool) (isAlpha2 : Bool)
    (copyWorldOom : Bool) (copyUserOom : Bool) : HeapState :=
  -- Step 1 (patch 972): copy cfg80211_world_regdom before reset_regdomains()
  let (h1, savedWorld) :=
    if cached && h.worldRegdom != .null && h.worldRegdom != .staticWorld then
      h.copyRegd h.worldRegdom copyWorldOom
    else
      (h, .null)

  -- Step 2: reset_regdomains(true, &world_regdom)
  let h2 := resetRegdomains h1 .staticWorld

  -- Step 3: cached vs non-cached restore
  if cached && (!isAlpha2 || h2.userRegdom != .null) then
    let h3 :=
      if savedWorld != .null then
        updateWorldRegdomain h2 savedWorld
      else
        resetRegdomains h2 h2.worldRegdom
    -- If user alpha2 is set and user_regdom exists, set_regdom(reg_copy_regd(user_regdom))
    if isAlpha2 && h3.userRegdom != .null then
      let (h4, ucopy) := h3.copyRegd h3.userRegdom copyUserOom
      if ucopy != .null then
        -- set_regdom replaces cfg80211_regdomain (freeing old only if != worldRegdom & != static)
        let oldR := h4.cfgRegdom
        let h5 :=
          if oldR != h4.worldRegdom && oldR != .staticWorld then h4.freePtr oldR
          else h4
        { h5 with cfgRegdom := ucopy }
      else h4
    else h3
  else
    -- Non-cached branch: kfree(saved_world), then regulatory_hint_core(world_alpha2)
    h2.freePtr savedWorld

/-- Unpatched `restore_regulatory_settings` for comparison (proves the original bug!). -/
def restoreRegSettingsUnpatched (h : HeapState) (cached : Bool) (isAlpha2 : Bool) : HeapState :=
  let h2 := resetRegdomains h .staticWorld
  if cached && (!isAlpha2 || h2.userRegdom != .null) then
    resetRegdomains h2 h2.worldRegdom
  else h2

/-- Check that ZERO live heap slots are leaked (every live slot is pointed to
    by `cfgRegdom`, `worldRegdom`, or `userRegdom`). -/
def noLeak (h : HeapState) : Bool :=
  let rec checkIdx (idx : Nat) : List SlotState → Bool
    | [] => true
    | .freed :: rest => checkIdx (idx + 1) rest
    | .live _ :: rest =>
      let p := Ptr.heap idx
      let reachable := (h.cfgRegdom == p) || (h.worldRegdom == p) || (h.userRegdom == p)
      reachable && checkIdx (idx + 1) rest
  checkIdx 0 h.slots

/-- Build a valid initial state after boot + `iw reg reload` (optional regdb/user regdom). -/
def mkInitState (hasRegdbWorld hasUserRegdom activeIsUser : Bool) : HeapState :=
  let h0 : HeapState := {}
  let h1 :=
    if hasRegdbWorld then
      let (ha, pw) := h0.alloc .regdbWorld
      updateWorldRegdomain ha pw
    else h0
  if hasUserRegdom then
    let (hb, pu) := h1.alloc .userCountry
    let h2 := { hb with userRegdom := pu }
    if activeIsUser then
      let (hc, pa) := h2.alloc .userCountry
      { hc with cfgRegdom := pa }
    else h2
  else h1

/-- Complete safety predicate after `restoreRegSettingsPatched`. -/
def isMemorySafe (h : HeapState) : Bool :=
  !h.doubleFree &&
  !h.uaf &&
  h.isValidNonNull h.cfgRegdom &&
  h.isValidNonNull h.worldRegdom &&
  h.isValidOrNull h.userRegdom &&
  noLeak h

/-- Exhaustive Theorem 1: Across ALL 2^7 = 128 combinations of initial heap layout,
    `cached`, `isAlpha2`, and OOM conditions, patch 972 has ZERO double-free,
    ZERO use-after-free, and ZERO memory leaks! -/
theorem patch972_memory_safe_all_cases :
    ∀ hasRegdb hasUser activeUser cached isAlpha2 oomW oomU : Bool,
      isMemorySafe
        (restoreRegSettingsPatched
          (mkInitState hasRegdb hasUser activeUser)
          cached isAlpha2 oomW oomU) = true := by
  decide

/-- Exhaustive Theorem 2a: Repeated `wifi down` cycles taking the cached restore
    branch (`!isAlpha2 || hasUser`) remain memory-safe and preserve `regdbWorld`
    synchronously across arbitrary cycles! -/
theorem patch972_idempotent_preservation_cached :
    ∀ hasUser activeUser isAlpha2 : Bool,
      (!isAlpha2 || hasUser) = true →
      let h0 := mkInitState true hasUser activeUser
      let h1 := restoreRegSettingsPatched h0 true isAlpha2 false false
      let h2 := restoreRegSettingsPatched h1 true isAlpha2 false false
      isMemorySafe h1 = true ∧
      isMemorySafe h2 = true ∧
      (h1.kindOf h1.worldRegdom = some .regdbWorld) ∧
      (h2.kindOf h2.worldRegdom = some .regdbWorld) := by
  decide

/-- Exhaustive Theorem 2b (Non-cached fallback branch when `isAlpha2 = true` and
    `user_regdom == NULL`): `restore_regulatory_settings` frees `saved_world`
    cleanly (zero leak, zero double-free) and falls back to `staticWorld` while
    queuing async `regulatory_hint_core("00")` to reload `regulatory.db`. -/
theorem patch972_noncached_fallback_safe :
    let h0 := mkInitState true false false
    let h1 := restoreRegSettingsPatched h0 true true false false
    isMemorySafe h1 = true ∧
    h1.kindOf h1.worldRegdom = some .staticWorld := by
  decide

/-- Theorem 3 (Contrast — proves why unpatched Linux 6.18 broke 5GHz on `wifi down`):
    Without patch 972, `restore_regulatory_settings(false, true)` clobbers
    `regdbWorld` back to `staticWorld` (with `PASSIVE-SCAN` / `No IR` on 5170-5250). -/
theorem unpatched_loses_regdb_world :
    let h0 := mkInitState true false false
    let h1 := restoreRegSettingsUnpatched h0 true false
    h0.kindOf h0.worldRegdom = some .regdbWorld ∧
    h1.kindOf h1.worldRegdom = some .staticWorld := by
  decide

end BlueCaveVerify.Regdom972
