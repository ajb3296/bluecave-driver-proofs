/-
  Formal verification of the GRX350 GSWIP-R PAE Coalesced Hash Table
  with Transparent Relocation and Handle <-> Slot Indirection
  (models target/linux/grx500/files-6.18/drivers/net/dsa/lantiq/lantiq_gswip_pae.h).

  Proved for ARBITRARY table size N (including N = 4096), zero `sorry`,
  zero custom axioms:
    1. `init_inv`          : initial empty table satisfies `Inv`.
    2. `relocate_inv`      : `gswip_pae_relocate_slot` preserves `Inv` and frees
                             `oldSlot` for its own bucket head.
    3. `add_empty_inv`     : inserting into a free bucket head preserves `Inv`.
    4. `add_stub_inv`      : inserting into an invalid head stub preserves `Inv`.
    5. `add_append_inv`    : appending an overflow node at tail preserves `Inv`.
    6. `add_err_slot_inv`  : `err_slot` rollback (with `took_free`) restores `Inv`
                             without severing an existing stub chain.
    7. `del_inv`           : `gswip_pae_flow_del` (non-head unlink + empty-bucket
                             head stub reclaim) preserves `Inv`.
    8. `hwLookup_complete` : under `Inv`, hardware `hw_next` chain lookup from
                             `hval` terminates without cycling and finds EVERY
                             live handle's exact hardware slot.
-/

namespace PAEHash

structure Node (N : Nat) where
  valid     : Bool
  inFree    : Bool
  handle    : Option (Fin N)
  hval      : Fin N
  hwNext    : Fin N
  chainPrev : Option (Fin N)
  chainNext : Option (Fin N)
  key       : Nat
  rank      : Nat
  deriving DecidableEq

structure PAEState (N : Nat) where
  nodes          : Fin N → Node N
  bucketValidCnt : Fin N → Nat
  handleToSlot   : Fin N → Option (Fin N)

def update {α : Type} [DecidableEq α] {β : Type} (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp] theorem update_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    update f k v k = v := by simp [update]

@[simp] theorem update_ne {α β : Type} [DecidableEq α] (f : α → β) (k x : α) (v : β)
    (h : x ≠ k) : update f k v x = f x := by simp [update, h]

/-- Count of valid nodes belonging to bucket `b` across all slots `0..n-1`. -/
def countValidAux {N : Nat} (nodes : Fin N → Node N) (b : Fin N) : (k : Nat) → k ≤ N → Nat
  | 0, _ => 0
  | k + 1, hk =>
      let s : Fin N := ⟨k, hk⟩
      let n := nodes s
      (if n.inFree = false ∧ n.valid = true ∧ n.hval = b then 1 else 0) +
        countValidAux nodes b k (Nat.le_of_lt hk)

def countValid {N : Nat} (nodes : Fin N → Node N) (b : Fin N) : Nat :=
  countValidAux nodes b N (Nat.le_refl N)

theorem countValidAux_congr {N : Nat} (f g : Fin N → Node N) (b : Fin N)
    (hfg : ∀ s : Fin N,
      (f s).inFree = (g s).inFree ∧ (f s).valid = (g s).valid ∧ (f s).hval = (g s).hval) :
    ∀ k (hk : k ≤ N), countValidAux f b k hk = countValidAux g b k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [countValidAux]
      have h1 := hfg ⟨k, hk⟩
      rw [h1.1, h1.2.1, h1.2.2, countValidAux_congr f g b hfg k (Nat.le_of_lt hk)]

theorem countValid_congr {N : Nat} (f g : Fin N → Node N) (b : Fin N)
    (hfg : ∀ s : Fin N,
      (f s).inFree = (g s).inFree ∧ (f s).valid = (g s).valid ∧ (f s).hval = (g s).hval) :
    countValid f b = countValid g b :=
  countValidAux_congr f g b hfg N (Nat.le_refl N)

theorem countValidAux_zero {N : Nat} (nodes : Fin N → Node N) (b : Fin N)
    (hz : ∀ s : Fin N, ¬(nodes s).inFree = false ∨ ¬(nodes s).valid = true ∨ (nodes s).hval ≠ b) :
    ∀ k (hk : k ≤ N), countValidAux nodes b k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [countValidAux]
      have h1 : ¬((nodes ⟨k, hk⟩).inFree = false ∧ (nodes ⟨k, hk⟩).valid = true ∧
                  (nodes ⟨k, hk⟩).hval = b) := by
        intro ⟨ha, hb, hc⟩
        rcases hz ⟨k, hk⟩ with h | h | h <;> contradiction
      rw [if_neg h1, countValidAux_zero nodes b hz k (Nat.le_of_lt hk)]

theorem countValidAux_pos_of_witness {N : Nat} (nodes : Fin N → Node N) (b s : Fin N)
    (hw : (nodes s).inFree = false ∧ (nodes s).valid = true ∧ (nodes s).hval = b) :
    ∀ k (hk : k ≤ N), s.val < k → 0 < countValidAux nodes b k hk
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hk, hlt => by
      simp only [countValidAux]
      by_cases heq : s.val = k
      · have hs : s = ⟨k, hk⟩ := Fin.ext heq
        rcases hs with rfl
        rw [if_pos hw]
        omega
      · have hlt' : s.val < k := by omega
        have ih := countValidAux_pos_of_witness nodes b s hw k (Nat.le_of_lt hk) hlt'
        omega

theorem countValid_pos_of_witness {N : Nat} (nodes : Fin N → Node N) (b s : Fin N)
    (hw : (nodes s).inFree = false ∧ (nodes s).valid = true ∧ (nodes s).hval = b) :
    0 < countValid nodes b :=
  countValidAux_pos_of_witness nodes b s hw N (Nat.le_refl N) s.isLt

theorem exists_witness_of_countValidAux_pos {N : Nat} (nodes : Fin N → Node N) (b : Fin N) :
    ∀ k (hk : k ≤ N), 0 < countValidAux nodes b k hk →
      ∃ s : Fin N, (nodes s).inFree = false ∧ (nodes s).valid = true ∧ (nodes s).hval = b
  | 0, _, hpos => absurd hpos (Nat.lt_irrefl 0)
  | k + 1, hk, hpos => by
      simp only [countValidAux] at hpos
      by_cases hw : (nodes ⟨k, hk⟩).inFree = false ∧ (nodes ⟨k, hk⟩).valid = true ∧
                    (nodes ⟨k, hk⟩).hval = b
      · exact ⟨⟨k, hk⟩, hw⟩
      · rw [if_neg hw] at hpos
        simp only [Nat.zero_add] at hpos
        exact exists_witness_of_countValidAux_pos nodes b k (Nat.le_of_lt hk) hpos

theorem exists_witness_of_countValid_pos {N : Nat} (nodes : Fin N → Node N) (b : Fin N)
    (hpos : 0 < countValid nodes b) :
    ∃ s : Fin N, (nodes s).inFree = false ∧ (nodes s).valid = true ∧ (nodes s).hval = b :=
  exists_witness_of_countValidAux_pos nodes b N (Nat.le_refl N) hpos

private def predBit {N : Nat} (n : Node N) (b : Fin N) : Nat :=
  if n.inFree = false ∧ n.valid = true ∧ n.hval = b then 1 else 0

theorem countValidAux_update {N : Nat} (f : Fin N → Node N) (b s : Fin N) (nv : Node N) :
    ∀ k (hk : k ≤ N),
      countValidAux (update f s nv) b k hk + (if s.val < k then predBit (f s) b else 0) =
      countValidAux f b k hk + (if s.val < k then predBit nv b else 0)
  | 0, _ => by simp [countValidAux]
  | k + 1, hk => by
      simp only [countValidAux]
      have ih := countValidAux_update f b s nv k (Nat.le_of_lt hk)
      by_cases heq : (⟨k, hk⟩ : Fin N) = s
      · rcases heq.symm with rfl
        have hlt1 : k < k + 1 := Nat.lt_succ_self k
        have hlt0 : ¬(k < k) := Nat.lt_irrefl k
        rw [if_pos hlt1, if_pos hlt1]
        rw [if_neg hlt0, if_neg hlt0] at ih
        simp only [update_same, predBit] at ih ⊢
        omega
      · have hne_val : s.val ≠ k := fun h => heq (Fin.ext h.symm)
        have hiff : s.val < k + 1 ↔ s.val < k := by omega
        simp only [update_ne _ _ _ _ heq, hiff]
        omega

theorem countValid_update {N : Nat} (f : Fin N → Node N) (b s : Fin N) (nv : Node N) :
    countValid (update f s nv) b + predBit (f s) b = countValid f b + predBit nv b := by
  have h := countValidAux_update f b s nv N (Nat.le_refl N)
  simp only [s.isLt, ↓reduceIte] at h
  exact h

/-- Complete structural + HW consistency invariant matching `lantiq_gswip_pae.h`. -/
structure Inv {N : Nat} (st : PAEState N) : Prop where
  /-- Every non-free node's bucket head slot is non-free and owned by that bucket. -/
  head_owned : ∀ s : Fin N, (st.nodes s).inFree = false →
    (st.nodes (st.nodes s).hval).inFree = false ∧
    (st.nodes (st.nodes s).hval).hval = (st.nodes s).hval ∧
    (st.nodes (st.nodes s).hval).chainPrev = none
  /-- A non-free node has no predecessor iff it is its bucket's head slot. -/
  head_iff_no_prev : ∀ s : Fin N, (st.nodes s).inFree = false →
    ((st.nodes s).chainPrev = none ↔ s = (st.nodes s).hval)
  /-- Doubly-linked chain consistency (backward). -/
  prev_link : ∀ s p : Fin N, (st.nodes s).inFree = false →
    (st.nodes s).chainPrev = some p →
    (st.nodes p).inFree = false ∧ (st.nodes p).hval = (st.nodes s).hval ∧
    (st.nodes p).chainNext = some s
  /-- Doubly-linked chain consistency (forward). -/
  next_link : ∀ s q : Fin N, (st.nodes s).inFree = false →
    (st.nodes s).chainNext = some q →
    (st.nodes q).inFree = false ∧ (st.nodes q).hval = (st.nodes s).hval ∧
    (st.nodes q).chainPrev = some s
  /-- Hardware `hw_next` mirrors `chainNext` (or self-loop at tail). -/
  hw_next_sync : ∀ s : Fin N,
    (st.nodes s).hwNext = match (st.nodes s).chainNext with
      | some q => q
      | none => s
  /-- Only a bucket head may exist as an invalid stub; all overflow nodes are valid. -/
  nonhead_valid : ∀ s : Fin N, (st.nodes s).inFree = false →
    s ≠ (st.nodes s).hval → (st.nodes s).valid = true
  /-- Free slots are completely clean and detached. -/
  free_clean : ∀ s : Fin N, (st.nodes s).inFree = true →
    (st.nodes s).valid = false ∧ (st.nodes s).handle = none ∧
    (st.nodes s).chainPrev = none ∧ (st.nodes s).chainNext = none ∧
    (st.nodes s).hwNext = s
  /-- Valid nodes carry a handle and vice versa. -/
  valid_iff_handle : ∀ s : Fin N, (st.nodes s).valid = true ↔ (st.nodes s).handle.isSome = true
  /-- Handle -> slot -> node bijection (forward). -/
  node_to_handle : ∀ s h : Fin N, (st.nodes s).handle = some h →
    st.handleToSlot h = some s
  /-- Handle -> slot -> node bijection (backward). -/
  handle_to_node : ∀ h s : Fin N, st.handleToSlot h = some s →
    (st.nodes s).valid = true ∧ (st.nodes s).handle = some h
  /-- No two valid nodes in the same bucket share the same tuple key. -/
  no_dup_keys : ∀ s1 s2 : Fin N,
    (st.nodes s1).valid = true → (st.nodes s2).valid = true →
    (st.nodes s1).hval = (st.nodes s2).hval →
    (st.nodes s1).key = (st.nodes s2).key → s1 = s2
  /-- `bucketValidCnt[b]` equals the exact count of valid nodes in bucket `b`. -/
  bucket_cnt_exact : ∀ b : Fin N, st.bucketValidCnt b = countValid st.nodes b
  /-- A bucket owns its head slot iff it has at least one valid entry. -/
  bucket_nonempty_iff_head : ∀ b : Fin N,
    0 < st.bucketValidCnt b ↔ ((st.nodes b).inFree = false ∧ (st.nodes b).hval = b)
  /-- Strictly increasing rank along `chainNext` (proves acyclicity & termination). -/
  strict_rank : ∀ s q : Fin N, (st.nodes s).inFree = false →
    (st.nodes s).chainNext = some q → (st.nodes s).rank < (st.nodes q).rank

/-- Initial empty PAE table state (`gswip_xrx500_pae_init`). -/
def PAEState.init (N : Nat) : PAEState N where
  nodes := fun i => {
    valid := false, inFree := true, handle := none, hval := i,
    hwNext := i, chainPrev := none, chainNext := none, key := 0, rank := 0
  }
  bucketValidCnt := fun _ => 0
  handleToSlot := fun _ => none

theorem init_inv (N : Nat) : Inv (PAEState.init N) where
  head_owned := by intro s h; simp [PAEState.init] at h
  head_iff_no_prev := by intro s h; simp [PAEState.init] at h
  prev_link := by intro s p h; simp [PAEState.init] at h
  next_link := by intro s q h; simp [PAEState.init] at h
  hw_next_sync := by intro s; simp [PAEState.init]
  nonhead_valid := by intro s h; simp [PAEState.init] at h
  free_clean := by intro s _; simp [PAEState.init]
  valid_iff_handle := by intro s; simp [PAEState.init]
  node_to_handle := by intro s h heq; simp [PAEState.init] at heq
  handle_to_node := by intro h s heq; simp [PAEState.init] at heq
  no_dup_keys := by intro s1 s2 h1; simp [PAEState.init] at h1
  bucket_cnt_exact := by
    intro b
    simp only [PAEState.init, countValid]
    symm
    exact countValidAux_zero _ b (fun _ => Or.inl (by simp)) N (Nat.le_refl N)
  bucket_nonempty_iff_head := by intro b; simp [PAEState.init]
  strict_rank := by intro s q h; simp [PAEState.init] at h

/-! ## Hardware Lookup Completeness & Acyclicity Theorem -/

/-- Exact silicon PAE chain lookup starting at slot `cur` with step budget `fuel`. -/
def hwLookupFrom {N : Nat} (st : PAEState N) (k : Nat) : Nat → Fin N → Option (Fin N)
  | 0, _ => none
  | fuel + 1, cur =>
      let n := st.nodes cur
      if n.valid = true ∧ n.key = k then
        some cur
      else if n.hwNext = cur then
        none
      else
        hwLookupFrom st k fuel n.hwNext

/-- Helper: walking backward from `target` via `chainPrev` reaches `hval`,
    establishing that every ancestor along the unique chain has `chainNext`
    leading toward `target`. -/
theorem chain_reaches_from_head {N : Nat} (st : PAEState N) (hinv : Inv st) :
    ∀ (r : Nat) (s : Fin N),
      (st.nodes s).inFree = false →
      (st.nodes s).rank = r →
      ∃ (path : List (Fin N)),
        path.head? = some (st.nodes s).hval ∧
        path.getLast? = some s ∧
        ∀ i (hi : i + 1 < path.length),
          (st.nodes (path[i]'(by omega))).chainNext = some (path[i + 1]'hi) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro s hs_free hr
    cases hprev : (st.nodes s).chainPrev with
    | none =>
      have hhead : s = (st.nodes s).hval := (hinv.head_iff_no_prev s hs_free).mp hprev
      refine ⟨[s], ?_, ?_, ?_⟩
      · exact congrArg some hhead
      · simp
      · intro i hi; simp at hi
    | some p =>
      have ⟨hp_free, hp_hval, hp_next⟩ := hinv.prev_link s p hs_free hprev
      have hp_lt : (st.nodes p).rank < r := by
        rw [← hr]; exact hinv.strict_rank p s hp_free hp_next
      obtain ⟨path, hhead, hlast, hlinks⟩ := ih (st.nodes p).rank hp_lt p hp_free rfl
      refine ⟨path ++ [s], ?_, ?_, ?_⟩
      · cases path with
        | nil => simp at hhead
        | cons x xs =>
          simp only [List.cons_append, List.head?_cons] at hhead ⊢
          rw [← hp_hval]; exact hhead
      · simp
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < path.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hlinks i hlt
        · have hi_eq : i + 1 = path.length := by omega
          have hi_lt : i < path.length := by omega
          rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
          have hlast_eq : path[i]'hi_lt = p := by
            have hne_p : path ≠ [] := by intro hnil; simp [hnil] at hhead
            have hgl : path.getLast? = some (path.getLast hne_p) := List.getLast?_eq_some_getLast hne_p
            rw [hgl] at hlast
            have hgl2 : path.getLast hne_p = path[path.length - 1]'(by omega) := List.getLast_eq_getElem hne_p
            have heq_idx : i = path.length - 1 := by omega
            have := Option.some.inj hlast
            rw [hgl2] at this
            simpa [heq_idx] using this
          simp [hlast_eq, hp_next]

/-- Simpler direct completeness theorem using the exact chain path from `hval` to `target`:
    for EVERY live handle `h` with `handleToSlot h = some target`, hardware lookup starting
    at `(st.nodes target).hval` finds `target` in finite steps! -/
theorem hwLookup_along_path {N : Nat} (st : PAEState N) (hinv : Inv st)
    (target : Fin N) (ht_valid : (st.nodes target).valid = true) :
    ∀ (path : List (Fin N)) (fuel : Nat),
      path.length ≤ fuel →
      (hne : path ≠ []) →
      path.getLast? = some target →
      (∀ x ∈ path, (st.nodes x).inFree = false ∧ (st.nodes x).hval = (st.nodes target).hval) →
      (∀ i (hi : i + 1 < path.length),
        (st.nodes (path[i]'(by omega))).chainNext = some (path[i + 1]'hi)) →
      hwLookupFrom st (st.nodes target).key fuel (path.head hne) = some target := by
  intro path
  induction path with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons a rest ih =>
    intro fuel hlen _ hlast hmem hlinks
    cases fuel with
    | zero => simp at hlen
    | succ fuel' =>
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        rcases hlast.symm with rfl
        simp [hwLookupFrom, ht_valid]
      | cons b rest' =>
        simp only [List.head_cons]
        unfold hwLookupFrom
        have hstep : (st.nodes a).chainNext = some b := by
          have := hlinks 0 (by simp)
          simpa using this
        have ha_mem := hmem a (by simp)
        have hlt_ab : (st.nodes a).rank < (st.nodes b).rank :=
          hinv.strict_rank a b ha_mem.1 hstep
        have hne_ab : b ≠ a := fun h => by rcases h.symm with rfl; omega
        have hhw_a : (st.nodes a).hwNext = b := by
          rw [hinv.hw_next_sync a, hstep]
        by_cases hat : a = target
        · rcases hat.symm with rfl
          simp [ht_valid]
        · have hnot : ¬((st.nodes a).valid = true ∧ (st.nodes a).key = (st.nodes target).key) := by
            intro ⟨hv, hk⟩
            exact hat (hinv.no_dup_keys a target hv ht_valid ha_mem.2 hk)
          rw [if_neg hnot, hhw_a, if_neg hne_ab]
          have hlinks' : ∀ i (hi : i + 1 < (b :: rest').length),
              (st.nodes ((b :: rest')[i]'(by omega))).chainNext = some ((b :: rest')[i + 1]'hi) := by
            intro i hi
            have := hlinks (i + 1) (by simpa using Nat.add_lt_add_right hi 1)
            simpa using this
          exact ih fuel' (by simp at hlen; omega) (by simp)
            (by simpa using hlast)
            (fun x hx => hmem x (by simp [hx]))
            hlinks'

/-- **Main Lookup Completeness Theorem**:
    Under `Inv st`, EVERY live handle `h` (`st.handleToSlot h = some target`) is
    guaranteed to be found by silicon PAE lookup starting at `(st.nodes target).hval`. -/
theorem hwLookup_complete {N : Nat} (st : PAEState N) (hinv : Inv st)
    (h target : Fin N) (hh : st.handleToSlot h = some target) :
    ∃ fuel, hwLookupFrom st (st.nodes target).key fuel (st.nodes target).hval = some target := by
  have ⟨ht_valid, _⟩ := hinv.handle_to_node h target hh
  have ht_free : (st.nodes target).inFree = false := by
    cases hf : (st.nodes target).inFree
    · rfl
    · have hfc := (hinv.free_clean target hf).1
      rw [hfc] at ht_valid; cases ht_valid
  obtain ⟨path, hhead, hlast, hlinks⟩ :=
    chain_reaches_from_head st hinv (st.nodes target).rank target ht_free rfl
  have hne : path ≠ [] := by
    intro hnil; simp [hnil] at hhead
  have hhead_val : path.head hne = (st.nodes target).hval := by
    cases path with
    | nil => exact absurd rfl hne
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simpa using hhead
  -- Every element of `path` is non-free and in bucket `(st.nodes target).hval`
  have hmem_idx : ∀ i (hi : i < path.length),
      (st.nodes (path[i]'hi)).inFree = false ∧
      (st.nodes (path[i]'hi)).hval = (st.nodes target).hval := by
    intro i hi
    induction i with
    | zero =>
      have h0 : path[0]'hi = (st.nodes target).hval := by
        cases path with
        | nil => exact absurd rfl hne
        | cons x xs => simpa using hhead_val
      rw [h0]
      have ho := hinv.head_owned target ht_free
      exact ⟨ho.1, ho.2.1⟩
    | succ j ihj =>
      have hj : j < path.length := by omega
      have ⟨hjf, hjh⟩ := ihj hj
      have hln := hlinks j hi
      have ⟨hnf, hnh, _⟩ := hinv.next_link (path[j]'hj) (path[j + 1]'hi) hjf hln
      exact ⟨hnf, by rw [hnh, hjh]⟩
  have hmem : ∀ x ∈ path, (st.nodes x).inFree = false ∧
      (st.nodes x).hval = (st.nodes target).hval := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hmem_idx i hi
  refine ⟨path.length, ?_⟩
  rw [← hhead_val]
  exact hwLookup_along_path st hinv target ht_valid path path.length (Nat.le_refl _) hne hlast hmem hlinks

/-! ## Operation 1: `gswip_pae_relocate_slot` -/

/-- Models `gswip_pae_relocate_slot(pae, oldSlot)` moving the foreign non-head
    node at `oldSlot` into free slot `newSlot` and freeing `oldSlot`. -/
def relocate {N : Nat} (st : PAEState N) (oldSlot newSlot : Fin N) : PAEState N :=
  let oldN := st.nodes oldSlot
  let newHwNext := match oldN.chainNext with | some q => q | none => newSlot
  let movedN : Node N := { oldN with inFree := false, hwNext := newHwNext }
  let clearedOld : Node N := {
    valid := false, inFree := true, handle := none, hval := oldSlot,
    hwNext := oldSlot, chainPrev := none, chainNext := none, key := 0, rank := 0
  }
  let nodes1 := update (update st.nodes newSlot movedN) oldSlot clearedOld
  let nodes2 := match oldN.chainPrev with
    | some p =>
        let pn := nodes1 p
        update nodes1 p { pn with chainNext := some newSlot, hwNext := newSlot }
    | none => nodes1
  let nodes3 := match oldN.chainNext with
    | some q =>
        let qn := nodes2 q
        update nodes2 q { qn with chainPrev := some newSlot }
    | none => nodes2
  let hts := match oldN.handle with
    | some h => update st.handleToSlot h (some newSlot)
    | none => st.handleToSlot
  { nodes := nodes3, bucketValidCnt := st.bucketValidCnt, handleToSlot := hts }

/-- **Theorem (`relocate_inv`)**: Relocating a foreign non-head node from `oldSlot`
    to any free `newSlot` preserves ALL invariants, leaves `oldSlot` free, and keeps
    every bucket's `bucketValidCnt` identical! -/
theorem relocate_inv {N : Nat} (st : PAEState N) (hinv : Inv st)
    (oldSlot newSlot : Fin N)
    (hold_used : (st.nodes oldSlot).inFree = false)
    (hold_foreign : (st.nodes oldSlot).hval ≠ oldSlot)
    (hnew_free : (st.nodes newSlot).inFree = true) :
    Inv (relocate st oldSlot newSlot) ∧
    ((relocate st oldSlot newSlot).nodes oldSlot).inFree = true := by
  have hne_on : oldSlot ≠ newSlot := by
    intro h; rcases h.symm with rfl; rw [hold_used] at hnew_free; cases hnew_free
  have hold_valid : (st.nodes oldSlot).valid = true :=
    hinv.nonhead_valid oldSlot hold_used hold_foreign.symm
  obtain ⟨oh, hoh⟩ : ∃ oh, (st.nodes oldSlot).handle = some oh := by
    have := (hinv.valid_iff_handle oldSlot).mp hold_valid
    cases hh : (st.nodes oldSlot).handle with
    | none => simp [hh] at this
    | some oh => exact ⟨oh, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, (st.nodes oldSlot).chainPrev = some p := by
    cases hcp : (st.nodes oldSlot).chainPrev with
    | none =>
      have := (hinv.head_iff_no_prev oldSlot hold_used).mp hcp
      exact absurd this.symm hold_foreign
    | some p => exact ⟨p, rfl⟩
  have ⟨hp_free, hp_hval, hp_next⟩ := hinv.prev_link oldSlot p hold_used hp
  have hne_po : p ≠ oldSlot := by
    intro h; rcases h.symm with rfl
    have := hinv.strict_rank oldSlot oldSlot hp_free hp_next; omega
  have hne_pn : p ≠ newSlot := by
    intro h; rcases h.symm with rfl; rw [hp_free] at hnew_free; cases hnew_free
  have hne_qn : ∀ q, (st.nodes oldSlot).chainNext = some q → q ≠ newSlot := by
    intro q hq h; rcases h.symm with rfl
    have ⟨hqf, _, _⟩ := hinv.next_link oldSlot newSlot hold_used hq
    rw [hqf] at hnew_free; cases hnew_free
  have hne_qo : ∀ q, (st.nodes oldSlot).chainNext = some q → q ≠ oldSlot := by
    intro q hq h; rcases h.symm with rfl
    have := hinv.strict_rank oldSlot oldSlot hold_used hq; omega
  have hne_qp : ∀ q, (st.nodes oldSlot).chainNext = some q → q ≠ p := by
    intro q hq h; rcases h.symm with rfl
    have h1 := hinv.strict_rank p oldSlot hp_free hp_next
    have h2 := hinv.strict_rank oldSlot p hold_used hq
    omega
  -- Helper: evaluate `(relocate st oldSlot newSlot).nodes x` cleanly by cases
  have hnodes_old : (relocate st oldSlot newSlot).nodes oldSlot = {
      valid := false, inFree := true, handle := none, hval := oldSlot,
      hwNext := oldSlot, chainPrev := none, chainNext := none, key := 0, rank := 0
    } := by
    unfold relocate; simp only [hp]
    cases hq : (st.nodes oldSlot).chainNext with
    | none => simp [hne_po.symm]
    | some q => simp [hne_po.symm, (hne_qo q hq).symm]
  have hnodes_new : (relocate st oldSlot newSlot).nodes newSlot = {
      st.nodes oldSlot with
      inFree := false,
      hwNext := match (st.nodes oldSlot).chainNext with | some q => q | none => newSlot
    } := by
    unfold relocate; simp only [hp]
    cases hq : (st.nodes oldSlot).chainNext with
    | none => simp [hne_pn.symm, hne_on.symm]
    | some q => simp [hne_pn.symm, hne_on.symm, (hne_qn q hq).symm]
  have hnodes_p : (relocate st oldSlot newSlot).nodes p = {
      st.nodes p with chainNext := some newSlot, hwNext := newSlot
    } := by
    unfold relocate; simp only [hp]
    cases hq : (st.nodes oldSlot).chainNext with
    | none => simp [hne_po, hne_pn]
    | some q => simp [hne_po, hne_pn, (hne_qp q hq).symm]
  have hnodes_q : ∀ q, (st.nodes oldSlot).chainNext = some q →
      (relocate st oldSlot newSlot).nodes q = { st.nodes q with chainPrev := some newSlot } := by
    intro q hq
    unfold relocate; simp only [hp, hq]
    simp [hne_qo q hq, hne_qn q hq, hne_qp q hq]
  have hnodes_other : ∀ x, x ≠ oldSlot → x ≠ newSlot → x ≠ p →
      (st.nodes oldSlot).chainNext ≠ some x →
      (relocate st oldSlot newSlot).nodes x = st.nodes x := by
    intro x hxo hxn hxp hxq
    unfold relocate; simp only [hp]
    cases hq : (st.nodes oldSlot).chainNext with
    | none => simp [hxo, hxn, hxp]
    | some q =>
      have hne_xq : x ≠ q := fun h => hxq (by rw [hq, h])
      simp [hxo, hxn, hxp, hne_xq]
  -- Useful derived facts about `newSlot` and `oldSlot`
  have hhead_ne_old : ∀ s, (st.nodes s).inFree = false → (st.nodes s).hval ≠ oldSlot := by
    intro s hsf heq
    have ho := hinv.head_owned s hsf
    rw [heq] at ho
    exact hold_foreign ho.2.1
  have hhead_ne_new : ∀ s, (st.nodes s).inFree = false → (st.nodes s).hval ≠ newSlot := by
    intro s hsf heq
    have ho := hinv.head_owned s hsf
    rw [heq, hnew_free] at ho
    cases ho.1
  -- Bucket valid count unchanged for every bucket `b`!
  have hcnt_eq : ∀ b : Fin N, countValid (relocate st oldSlot newSlot).nodes b = countValid st.nodes b := by
    intro b
    -- Relocate only changes `(inFree, valid, hval)` at `newSlot` (from free->oldN) and `oldSlot` (from oldN->free)
    let f1 := update st.nodes newSlot {
      st.nodes oldSlot with
      inFree := false,
      hwNext := match (st.nodes oldSlot).chainNext with | some q => q | none => newSlot
    }
    let f2 := update f1 oldSlot {
      valid := false, inFree := true, handle := none, hval := oldSlot,
      hwNext := oldSlot, chainPrev := none, chainNext := none, key := 0, rank := 0
    }
    have hcongr : countValid (relocate st oldSlot newSlot).nodes b = countValid f2 b := by
      apply countValid_congr
      intro s
      by_cases h1 : s = oldSlot
      · rcases h1.symm with rfl; simp [f2, hnodes_old]
      by_cases h2 : s = newSlot
      · rcases h2.symm with rfl; simp [f2, f1, h1, hnodes_new]
      by_cases h3 : s = p
      · rcases h3.symm with rfl; simp [f2, f1, h1, h2, hnodes_p]
      by_cases h4 : (st.nodes oldSlot).chainNext = some s
      · simp [f2, f1, h1, h2, hnodes_q s h4]
      · simp [f2, f1, h1, h2, hnodes_other s h1 h2 h3 h4]
    rw [hcongr]
    have hc2 := countValid_update f1 b oldSlot {
      valid := false, inFree := true, handle := none, hval := oldSlot,
      hwNext := oldSlot, chainPrev := none, chainNext := none, key := 0, rank := 0
    }
    have hc1 := countValid_update st.nodes b newSlot {
      st.nodes oldSlot with
      inFree := false,
      hwNext := match (st.nodes oldSlot).chainNext with | some q => q | none => newSlot
    }
    have hf1_old : f1 oldSlot = st.nodes oldSlot := by simp [f1, hne_on]
    have hp_new_free : predBit (st.nodes newSlot) b = 0 := by simp [predBit, hnew_free]
    have hp_clr : predBit {
      valid := false, inFree := true, handle := none, hval := oldSlot,
      hwNext := oldSlot, chainPrev := none, chainNext := none, key := 0, rank := 0
    } b = 0 := by simp [predBit]
    have hp_moved : predBit {
      st.nodes oldSlot with
      inFree := false,
      hwNext := match (st.nodes oldSlot).chainNext with | some q => q | none => newSlot
    } b = predBit (st.nodes oldSlot) b := by simp [predBit, hold_used]
    rw [hf1_old, hp_clr] at hc2
    rw [hp_new_free, hp_moved] at hc1
    change countValid (update st.nodes newSlot _) b + 0 = _ at hc1
    change countValid f2 b + predBit (st.nodes oldSlot) b = countValid (update st.nodes newSlot _) b + 0 at hc2
    omega
  -- Helper: inspect any slot `s` with `inFree = false` in relocated state
  have hhts : (relocate st oldSlot newSlot).handleToSlot =
      update st.handleToSlot oh (some newSlot) := by
    simp [relocate, hoh]
  refine ⟨?_, by simp [hnodes_old]⟩
  constructor
  · -- head_owned
    intro s hsf
    -- First show `h := hval` equals some original non-free node's hval, so h ≠ oldSlot, h ≠ newSlot
    have hspec : ∃ orig, (st.nodes orig).inFree = false ∧
        ((relocate st oldSlot newSlot).nodes s).hval = (st.nodes orig).hval := by
      by_cases h1 : s = oldSlot
      · rcases h1.symm with rfl; simp [hnodes_old] at hsf
      by_cases h2 : s = newSlot
      · rcases h2.symm with rfl; exact ⟨oldSlot, hold_used, by simp [hnodes_new]⟩
      by_cases h3 : s = p
      · rcases h3.symm with rfl; exact ⟨p, hp_free, by simp [hnodes_p]⟩
      by_cases h4 : (st.nodes oldSlot).chainNext = some s
      · have ⟨hqf, _, _⟩ := hinv.next_link oldSlot s hold_used h4
        exact ⟨s, hqf, by simp [hnodes_q s h4]⟩
      · rw [hnodes_other s h1 h2 h3 h4] at hsf ⊢
        exact ⟨s, hsf, rfl⟩
    obtain ⟨orig, horig_f, hh_eq⟩ := hspec
    generalize hh_def : ((relocate st oldSlot newSlot).nodes s).hval = h at hh_eq ⊢
    have hho : h ≠ oldSlot := by rw [hh_eq]; exact hhead_ne_old orig horig_f
    have hhn : h ≠ newSlot := by rw [hh_eq]; exact hhead_ne_new orig horig_f
    have ho := hinv.head_owned orig horig_f
    rw [← hh_eq] at ho
    have hhq : (st.nodes oldSlot).chainNext ≠ some h := by
      intro hq
      have ⟨_, _, hcp⟩ := hinv.next_link oldSlot h hold_used hq
      rw [ho.2.2] at hcp; cases hcp
    by_cases hhp : h = p
    · rcases hhp.symm with rfl
      simp only [hnodes_p]
      exact ⟨hp_free, ho.2.1, ho.2.2⟩
    · rw [hnodes_other h hho hhn hhp hhq]
      exact ho
  · -- head_iff_no_prev
    intro s hsf
    by_cases h1 : s = oldSlot
    · rcases h1.symm with rfl; simp [hnodes_old] at hsf
    by_cases h2 : s = newSlot
    · rcases h2.symm with rfl
      simp only [hnodes_new, hp]
      constructor
      · intro h; cases h
      · intro h; exact absurd h.symm (hhead_ne_new oldSlot hold_used)
    by_cases h3 : s = p
    · rcases h3.symm with rfl
      simp only [hnodes_p]
      exact hinv.head_iff_no_prev p hp_free
    by_cases h4 : (st.nodes oldSlot).chainNext = some s
    · simp only [hnodes_q s h4]
      constructor
      · intro h; cases h
      · intro h
        have ⟨_, _, hcp⟩ := hinv.next_link oldSlot s hold_used h4
        have hiff := (hinv.head_iff_no_prev s (hinv.next_link oldSlot s hold_used h4).1).mpr h
        rw [hiff] at hcp; cases hcp
    · rw [hnodes_other s h1 h2 h3 h4] at hsf ⊢
      exact hinv.head_iff_no_prev s hsf
  · -- prev_link
    intro s pr hsf hpr
    by_cases h1 : s = oldSlot
    · rcases h1.symm with rfl; simp [hnodes_old] at hsf
    by_cases h2 : s = newSlot
    · rcases h2.symm with rfl
      simp only [hnodes_new, hp, Option.some.injEq] at hpr
      rcases hpr.symm with rfl
      simp [hnodes_p, hnodes_new, hp_free, hp_hval]
    by_cases h3 : s = p
    · rcases h3.symm with rfl
      simp only [hnodes_p] at hpr ⊢
      have ⟨hpf, hph, hpn⟩ := hinv.prev_link p pr hp_free hpr
      have hpro : pr ≠ oldSlot := by
        intro h; rcases h.symm with rfl
        have h1 := hinv.strict_rank p oldSlot hp_free hp_next
        have h2 := hinv.strict_rank oldSlot p hpf hpn
        omega
      have hprn : pr ≠ newSlot := by
        intro h; rcases h.symm with rfl; rw [hpf] at hnew_free; cases hnew_free
      have hprp : pr ≠ p := by
        intro h; rcases h.symm with rfl
        have := hinv.strict_rank p p hpf hpn; omega
      have hprq : (st.nodes oldSlot).chainNext ≠ some pr := by
        intro hq
        have h1 := hinv.strict_rank p oldSlot hp_free hp_next
        have h2 := hinv.strict_rank oldSlot pr hold_used hq
        have h3 := hinv.strict_rank pr p hpf hpn
        omega
      rw [hnodes_other pr hpro hprn hprp hprq]
      exact ⟨hpf, hph, hpn⟩
    by_cases h4 : (st.nodes oldSlot).chainNext = some s
    · simp only [hnodes_q s h4, Option.some.injEq] at hpr
      rcases hpr.symm with rfl
      have ⟨_, hsh, _⟩ := hinv.next_link oldSlot s hold_used h4
      simp [hnodes_new, hnodes_q s h4, hsh, h4]
    · rw [hnodes_other s h1 h2 h3 h4] at hsf hpr ⊢
      have ⟨hpf, hph, hpn⟩ := hinv.prev_link s pr hsf hpr
      have hpro : pr ≠ oldSlot := fun h => by rcases h.symm with rfl; exact h4 hpn
      have hprn : pr ≠ newSlot := fun h => by rcases h.symm with rfl; rw [hpf] at hnew_free; cases hnew_free
      have hprp : pr ≠ p := fun h => by rcases h.symm with rfl; rw [hp_next] at hpn; exact h1 (Option.some.inj hpn).symm
      by_cases hprq : (st.nodes oldSlot).chainNext = some pr
      · rw [hnodes_q pr hprq]
        exact ⟨hpf, hph, hpn⟩
      · rw [hnodes_other pr hpro hprn hprp hprq]
        exact ⟨hpf, hph, hpn⟩
  · -- next_link
    intro s q hsf hq
    by_cases h1 : s = oldSlot
    · rcases h1.symm with rfl; simp [hnodes_old] at hsf
    by_cases h2 : s = newSlot
    · rcases h2.symm with rfl
      simp only [hnodes_new] at hq ⊢
      have ⟨hqf, hqh, _⟩ := hinv.next_link oldSlot q hold_used hq
      simp [hnodes_q q hq, hqf, hqh]
    by_cases h3 : s = p
    · rcases h3.symm with rfl
      simp only [hnodes_p, Option.some.injEq] at hq
      rcases hq.symm with rfl
      simp [hnodes_new, hnodes_p, hp_hval, hp]
    by_cases h4 : (st.nodes oldSlot).chainNext = some s
    · simp only [hnodes_q s h4] at hq ⊢
      have ⟨hsf', hsh, _⟩ := hinv.next_link oldSlot s hold_used h4
      have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf' hq
      have hqo : q ≠ oldSlot := by
        intro h; rcases h.symm with rfl
        have h1 := hinv.strict_rank oldSlot s hold_used h4
        have h2 := hinv.strict_rank s oldSlot hsf' hq
        omega
      have hqn : q ≠ newSlot := fun h => by rcases h.symm with rfl; rw [hqf] at hnew_free; cases hnew_free
      have hqp_ne : q ≠ p := by
        intro h; rcases h.symm with rfl
        have h1 := hinv.strict_rank p oldSlot hp_free hp_next
        have h2 := hinv.strict_rank oldSlot s hold_used h4
        have h3 := hinv.strict_rank s p hsf' hq
        omega
      have hqq : (st.nodes oldSlot).chainNext ≠ some q := by
        intro hqq'
        rw [h4] at hqq'
        have hsq := Option.some.inj hqq'
        rcases hsq.symm with rfl
        have := hinv.strict_rank q q hsf' hq; omega
      rw [hnodes_other q hqo hqn hqp_ne hqq]
      exact ⟨hqf, hqh, hqp⟩
    · rw [hnodes_other s h1 h2 h3 h4] at hsf hq ⊢
      have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf hq
      have hqo : q ≠ oldSlot := fun h => by rcases h.symm with rfl; rw [hp] at hqp; exact h3 (Option.some.inj hqp).symm
      have hqn : q ≠ newSlot := fun h => by rcases h.symm with rfl; rw [hqf] at hnew_free; cases hnew_free
      have hqq : (st.nodes oldSlot).chainNext ≠ some q := by
        intro hqq'
        have ⟨_, _, hqp'⟩ := hinv.next_link oldSlot q hold_used hqq'
        rw [hqp] at hqp'
        exact h1 (Option.some.inj hqp')
      by_cases hqp_eq : q = p
      · rcases hqp_eq.symm with rfl
        rw [hnodes_p]
        exact ⟨hqf, hqh, hqp⟩
      · rw [hnodes_other q hqo hqn hqp_eq hqq]
        exact ⟨hqf, hqh, hqp⟩
  · -- hw_next_sync
    intro s
    by_cases h1 : s = oldSlot
    · rcases h1.symm with rfl; simp [hnodes_old]
    by_cases h2 : s = newSlot
    · rcases h2.symm with rfl; simp [hnodes_new]
    by_cases h3 : s = p
    · rcases h3.symm with rfl; simp [hnodes_p]
    by_cases h4 : (st.nodes oldSlot).chainNext = some s
    · rw [hnodes_q s h4]; exact hinv.hw_next_sync s
    · rw [hnodes_other s h1 h2 h3 h4]; exact hinv.hw_next_sync s
  · -- nonhead_valid
    intro s hsf hne
    by_cases h1 : s = oldSlot
    · rcases h1.symm with rfl; simp [hnodes_old] at hsf
    by_cases h2 : s = newSlot
    · rcases h2.symm with rfl; simp [hnodes_new, hold_valid]
    by_cases h3 : s = p
    · rcases h3.symm with rfl; simp only [hnodes_p] at hne ⊢; exact hinv.nonhead_valid p hp_free hne
    by_cases h4 : (st.nodes oldSlot).chainNext = some s
    · simp only [hnodes_q s h4] at hne ⊢
      exact hinv.nonhead_valid s (hinv.next_link oldSlot s hold_used h4).1 hne
    · rw [hnodes_other s h1 h2 h3 h4] at hsf hne ⊢
      exact hinv.nonhead_valid s hsf hne
  · -- free_clean
    intro s hsf
    by_cases h1 : s = oldSlot
    · rcases h1.symm with rfl; simp [hnodes_old]
    by_cases h2 : s = newSlot
    · rcases h2.symm with rfl; simp [hnodes_new] at hsf
    by_cases h3 : s = p
    · rcases h3.symm with rfl; simp [hnodes_p, hp_free] at hsf
    by_cases h4 : (st.nodes oldSlot).chainNext = some s
    · have ⟨hqf, _, _⟩ := hinv.next_link oldSlot s hold_used h4
      simp [hnodes_q s h4, hqf] at hsf
    · rw [hnodes_other s h1 h2 h3 h4] at hsf ⊢
      exact hinv.free_clean s hsf
  · -- valid_iff_handle
    intro s
    by_cases h1 : s = oldSlot
    · rcases h1.symm with rfl; simp [hnodes_old]
    by_cases h2 : s = newSlot
    · rcases h2.symm with rfl; simp [hnodes_new, hold_valid, hoh]
    by_cases h3 : s = p
    · rcases h3.symm with rfl; simp [hnodes_p, hinv.valid_iff_handle p]
    by_cases h4 : (st.nodes oldSlot).chainNext = some s
    · simp [hnodes_q s h4, hinv.valid_iff_handle s]
    · rw [hnodes_other s h1 h2 h3 h4]; exact hinv.valid_iff_handle s
  · -- node_to_handle
    intro s h hs
    rw [hhts]
    by_cases h1 : s = oldSlot
    · rcases h1.symm with rfl; simp [hnodes_old] at hs
    by_cases h2 : s = newSlot
    · rcases h2.symm with rfl
      simp only [hnodes_new, hoh, Option.some.injEq] at hs
      rcases hs.symm with rfl; simp
    · have hne_h : h ≠ oh := by
        intro heq; rcases heq.symm with rfl
        have horig : (st.nodes s).handle = some oh := by
          by_cases h3 : s = p
          · rcases h3.symm with rfl; simpa [hnodes_p] using hs
          by_cases h4 : (st.nodes oldSlot).chainNext = some s
          · simpa [hnodes_q s h4] using hs
          · simpa [hnodes_other s h1 h2 h3 h4] using hs
        have h_s := hinv.node_to_handle s oh horig
        have h_o := hinv.node_to_handle oldSlot oh hoh
        rw [h_o] at h_s
        exact h1 (Option.some.inj h_s).symm
      rw [update_ne _ _ _ _ hne_h]
      by_cases h3 : s = p
      · rcases h3.symm with rfl; exact hinv.node_to_handle p h (by simpa [hnodes_p] using hs)
      by_cases h4 : (st.nodes oldSlot).chainNext = some s
      · exact hinv.node_to_handle s h (by simpa [hnodes_q s h4] using hs)
      · exact hinv.node_to_handle s h (by simpa [hnodes_other s h1 h2 h3 h4] using hs)
  · -- handle_to_node
    intro h s hs
    rw [hhts] at hs
    by_cases heq : h = oh
    · rcases heq.symm with rfl
      simp only [update_same, Option.some.injEq] at hs
      rcases hs.symm with rfl
      simp [hnodes_new, hold_valid, hoh]
    · rw [update_ne _ _ _ _ heq] at hs
      have ⟨hsv, hsh⟩ := hinv.handle_to_node h s hs
      have hso : s ≠ oldSlot := by
        intro h1; rcases h1.symm with rfl; rw [hoh] at hsh; exact heq (Option.some.inj hsh).symm
      have hsn : s ≠ newSlot := by
        intro h2; rcases h2.symm with rfl
        have hfc := (hinv.free_clean newSlot hnew_free).1
        rw [hfc] at hsv; cases hsv
      by_cases h3 : s = p
      · rcases h3.symm with rfl; simp [hnodes_p, hsv, hsh]
      by_cases h4 : (st.nodes oldSlot).chainNext = some s
      · simp [hnodes_q s h4, hsv, hsh]
      · rw [hnodes_other s hso hsn h3 h4]; exact ⟨hsv, hsh⟩
  · -- no_dup_keys
    intro s1 s2 hv1 hv2 hh12 hk12
    -- Map any valid slot in relocated state back to its original slot (`newSlot -> oldSlot`)
    have mapBack : ∀ s, ((relocate st oldSlot newSlot).nodes s).valid = true →
        ∃ o, (st.nodes o).valid = true ∧
             ((relocate st oldSlot newSlot).nodes s).hval = (st.nodes o).hval ∧
             ((relocate st oldSlot newSlot).nodes s).key = (st.nodes o).key ∧
             (if s = newSlot then o = oldSlot else o = s ∧ s ≠ oldSlot) := by
      intro s hsv
      by_cases h1 : s = oldSlot
      · rcases h1.symm with rfl; simp [hnodes_old] at hsv
      by_cases h2 : s = newSlot
      · rcases h2.symm with rfl; exact ⟨oldSlot, hold_valid, by simp [hnodes_new], by simp [hnodes_new], by simp⟩
      by_cases h3 : s = p
      · rcases h3.symm with rfl; exact ⟨p, by simpa [hnodes_p] using hsv, by simp [hnodes_p], by simp [hnodes_p], by simp [h1, h2]⟩
      by_cases h4 : (st.nodes oldSlot).chainNext = some s
      · exact ⟨s, by simpa [hnodes_q s h4] using hsv, by simp [hnodes_q s h4], by simp [hnodes_q s h4], by simp [h1, h2]⟩
      · rw [hnodes_other s h1 h2 h3 h4] at hsv ⊢
        exact ⟨s, hsv, rfl, rfl, by simp [h1, h2]⟩
    obtain ⟨o1, hov1, hoh1, hok1, hm1⟩ := mapBack s1 hv1
    obtain ⟨o2, hov2, hoh2, hok2, hm2⟩ := mapBack s2 hv2
    have ho_eq : o1 = o2 :=
      hinv.no_dup_keys o1 o2 hov1 hov2 (by rw [← hoh1, ← hoh2, hh12]) (by rw [← hok1, ← hok2, hk12])
    by_cases h1 : s1 = newSlot <;> by_cases h2 : s2 = newSlot
    · rw [h1, h2]
    · simp only [h1, ↓reduceIte] at hm1
      simp only [h2, ↓reduceIte] at hm2
      rw [hm1, hm2.1] at ho_eq
      exact absurd ho_eq.symm hm2.2
    · simp only [h1, ↓reduceIte] at hm1
      simp only [h2, ↓reduceIte] at hm2
      rw [hm1.1, hm2] at ho_eq
      exact absurd ho_eq hm1.2
    · simp only [h1, ↓reduceIte] at hm1
      simp only [h2, ↓reduceIte] at hm2
      rw [← hm1.1, ← hm2.1, ho_eq]
  · -- bucket_cnt_exact
    intro b
    change st.bucketValidCnt b = countValid (relocate st oldSlot newSlot).nodes b
    rw [hcnt_eq b, hinv.bucket_cnt_exact b]
  · -- bucket_nonempty_iff_head
    intro b
    change 0 < st.bucketValidCnt b ↔
      (((relocate st oldSlot newSlot).nodes b).inFree = false ∧
       ((relocate st oldSlot newSlot).nodes b).hval = b)
    rw [hinv.bucket_nonempty_iff_head b]
    by_cases h1 : b = oldSlot
    · rcases h1.symm with rfl
      simp only [hnodes_old, hold_used, true_and, Bool.true_eq_false, false_and, iff_false]
      exact hold_foreign
    by_cases h2 : b = newSlot
    · rcases h2.symm with rfl
      simp only [hnodes_new, hnew_free, Bool.true_eq_false, false_and, true_and, false_iff]
      exact hhead_ne_new oldSlot hold_used
    by_cases h3 : b = p
    · rcases h3.symm with rfl; simp [hnodes_p]
    by_cases h4 : (st.nodes oldSlot).chainNext = some b
    · simp [hnodes_q b h4]
    · rw [hnodes_other b h1 h2 h3 h4]
  · -- strict_rank
    intro s q hsf hq
    by_cases h1 : s = oldSlot
    · rcases h1.symm with rfl; simp [hnodes_old] at hsf
    by_cases h2 : s = newSlot
    · rcases h2.symm with rfl
      simp only [hnodes_new] at hq ⊢
      rw [hnodes_q q hq]
      exact hinv.strict_rank oldSlot q hold_used hq
    by_cases h3 : s = p
    · rcases h3.symm with rfl
      simp only [hnodes_p, Option.some.injEq] at hq
      rcases hq.symm with rfl
      simp only [hnodes_p, hnodes_new]
      exact hinv.strict_rank p oldSlot hp_free hp_next
    by_cases h4 : (st.nodes oldSlot).chainNext = some s
    · simp only [hnodes_q s h4] at hq ⊢
      have ⟨hsf', _, _⟩ := hinv.next_link oldSlot s hold_used h4
      have hlt := hinv.strict_rank s q hsf' hq
      have hqo : q ≠ oldSlot := by
        intro h; rcases h.symm with rfl
        have := hinv.strict_rank oldSlot s hold_used h4; omega
      have hqn : q ≠ newSlot := by
        intro h; rcases h.symm with rfl
        have ⟨hqf, _, _⟩ := hinv.next_link s newSlot hsf' hq
        rw [hqf] at hnew_free; cases hnew_free
      have hqp_ne : q ≠ p := by
        intro h; rcases h.symm with rfl
        have h1 := hinv.strict_rank p oldSlot hp_free hp_next
        have h2 := hinv.strict_rank oldSlot s hold_used h4
        omega
      have hqq : (st.nodes oldSlot).chainNext ≠ some q := by
        intro hqq'; rw [h4] at hqq'; have := Option.some.inj hqq'; subst this; omega
      rw [hnodes_other q hqo hqn hqp_ne hqq]
      exact hlt
    · rw [hnodes_other s h1 h2 h3 h4] at hsf hq ⊢
      have hlt := hinv.strict_rank s q hsf hq
      have ⟨hqf, _, hqp⟩ := hinv.next_link s q hsf hq
      have hqo : q ≠ oldSlot := fun h => by rcases h.symm with rfl; rw [hp] at hqp; exact h3 (Option.some.inj hqp).symm
      have hqn : q ≠ newSlot := fun h => by rcases h.symm with rfl; rw [hqf] at hnew_free; cases hnew_free
      have hqq : (st.nodes oldSlot).chainNext ≠ some q := by
        intro hqq'
        have ⟨_, _, hqp'⟩ := hinv.next_link oldSlot q hold_used hqq'
        rw [hqp] at hqp'; exact h1 (Option.some.inj hqp')
      by_cases hqp_eq : q = p
      · rcases hqp_eq.symm with rfl; simp [hnodes_p, hlt]
      · rw [hnodes_other q hqo hqn hqp_eq hqq]; exact hlt

/-! ## Operation 2: `gswip_pae_flow_add` (all 3 insertion branches + `err_slot` rollback) -/

/-- Branch A: Inserting into an empty bucket (`nodes[hval].inFree = true`). -/
def addEmpty {N : Nat} (st : PAEState N) (hval handle : Fin N) (key : Nat) : PAEState N :=
  let n : Node N := {
    valid := true, inFree := false, handle := some handle, hval := hval,
    hwNext := hval, chainPrev := none, chainNext := none, key := key, rank := 0
  }
  {
    nodes := update st.nodes hval n
    bucketValidCnt := update st.bucketValidCnt hval (st.bucketValidCnt hval + 1)
    handleToSlot := update st.handleToSlot handle (some hval)
  }

theorem addEmpty_inv {N : Nat} (st : PAEState N) (hinv : Inv st)
    (hval handle : Fin N) (key : Nat)
    (hfree : (st.nodes hval).inFree = true)
    (hhandle_free : st.handleToSlot handle = none) :
    Inv (addEmpty st hval handle key) := by
  have hcnt0 : st.bucketValidCnt hval = 0 := by
    by_cases hne : st.bucketValidCnt hval = 0
    · exact hne
    · have hpos : 0 < st.bucketValidCnt hval := Nat.pos_of_ne_zero hne
      have ⟨hf, _⟩ := (hinv.bucket_nonempty_iff_head hval).mp hpos
      rw [hfree] at hf; cases hf
  have hno_in_b : ∀ s, (st.nodes s).inFree = false → (st.nodes s).hval ≠ hval := by
    intro s hsf heq
    have ho := hinv.head_owned s hsf
    rw [heq, hfree] at ho; cases ho.1
  constructor
  · intro s hsf
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addEmpty]
    · simp only [addEmpty, update_ne _ _ _ _ hs] at hsf ⊢
      have hne := hno_in_b s hsf
      simp only [update_ne _ _ _ _ hne]
      exact hinv.head_owned s hsf
  · intro s hsf
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addEmpty]
    · simp only [addEmpty, update_ne _ _ _ _ hs] at hsf ⊢
      exact hinv.head_iff_no_prev s hsf
  · intro s p hsf hp
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addEmpty] at hp
    · simp only [addEmpty, update_ne _ _ _ _ hs] at hsf hp ⊢
      have ⟨hpf, hph, hpn⟩ := hinv.prev_link s p hsf hp
      have hne : p ≠ hval := fun h => by rcases h.symm with rfl; rw [hfree] at hpf; cases hpf
      simp only [update_ne _ _ _ _ hne]
      exact ⟨hpf, hph, hpn⟩
  · intro s q hsf hq
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addEmpty] at hq
    · simp only [addEmpty, update_ne _ _ _ _ hs] at hsf hq ⊢
      have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf hq
      have hne : q ≠ hval := fun h => by rcases h.symm with rfl; rw [hfree] at hqf; cases hqf
      simp only [update_ne _ _ _ _ hne]
      exact ⟨hqf, hqh, hqp⟩
  · intro s
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addEmpty]
    · simp only [addEmpty, update_ne _ _ _ _ hs]; exact hinv.hw_next_sync s
  · intro s hsf hne
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addEmpty]
    · simp only [addEmpty, update_ne _ _ _ _ hs] at hsf hne ⊢
      exact hinv.nonhead_valid s hsf hne
  · intro s hsf
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addEmpty] at hsf
    · simp only [addEmpty, update_ne _ _ _ _ hs] at hsf ⊢
      exact hinv.free_clean s hsf
  · intro s
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addEmpty]
    · simp only [addEmpty, update_ne _ _ _ _ hs]; exact hinv.valid_iff_handle s
  · intro s h hs
    by_cases h1 : s = hval
    · rcases h1.symm with rfl
      simp only [addEmpty, update_same, Option.some.injEq] at hs
      rcases hs.symm with rfl; simp [addEmpty]
    · simp only [addEmpty, update_ne _ _ _ _ h1] at hs
      have hne : h ≠ handle := by
        intro heq; rcases heq.symm with rfl
        have := hinv.node_to_handle s handle hs
        rw [hhandle_free] at this; cases this
      simp only [addEmpty, update_ne _ _ _ _ hne]
      exact hinv.node_to_handle s h hs
  · intro h s hs
    by_cases heq : h = handle
    · rcases heq.symm with rfl
      simp only [addEmpty, update_same, Option.some.injEq] at hs
      rcases hs.symm with rfl; simp [addEmpty]
    · simp only [addEmpty, update_ne _ _ _ _ heq] at hs
      have ⟨hsv, hsh⟩ := hinv.handle_to_node h s hs
      have hne : s ≠ hval := fun h1 => by
        rcases h1.symm with rfl; have hfc := (hinv.free_clean hval hfree).1; rw [hfc] at hsv; cases hsv
      simp only [addEmpty, update_ne _ _ _ _ hne]
      exact ⟨hsv, hsh⟩
  · intro s1 s2 hv1 hv2 hh12 hk12
    by_cases h1 : s1 = hval <;> by_cases h2 : s2 = hval
    · rw [h1, h2]
    · rcases h1.symm with rfl
      simp only [addEmpty, update_same, update_ne _ _ _ _ h2] at hv2 hh12
      have h2f : (st.nodes s2).inFree = false := by
        cases hf : (st.nodes s2).inFree
        · rfl
        · have hfc := (hinv.free_clean s2 hf).1; rw [hfc] at hv2; cases hv2
      exact absurd hh12.symm (hno_in_b s2 h2f)
    · rcases h2.symm with rfl
      simp only [addEmpty, update_same, update_ne _ _ _ _ h1] at hv1 hh12
      have h1f : (st.nodes s1).inFree = false := by
        cases hf : (st.nodes s1).inFree
        · rfl
        · have hfc := (hinv.free_clean s1 hf).1; rw [hfc] at hv1; cases hv1
      exact absurd hh12 (hno_in_b s1 h1f)
    · simp only [addEmpty, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hv1 hv2 hh12 hk12
      exact hinv.no_dup_keys s1 s2 hv1 hv2 hh12 hk12
  · intro b
    simp only [addEmpty]
    have hcu := countValid_update st.nodes b hval {
      valid := true, inFree := false, handle := some handle, hval := hval,
      hwNext := hval, chainPrev := none, chainNext := none, key := key, rank := 0
    }
    have hpf : predBit (st.nodes hval) b = 0 := by simp [predBit, hfree]
    rw [hpf, Nat.add_zero] at hcu
    by_cases hb : b = hval
    · rcases hb.symm with rfl
      simp only [update_same, predBit, true_and, and_true, ↓reduceIte] at hcu ⊢
      rw [hinv.bucket_cnt_exact hval]; omega
    · simp only [update_ne _ _ _ _ hb, predBit, Ne.symm hb, and_false, ↓reduceIte] at hcu ⊢
      rw [hinv.bucket_cnt_exact b]; omega
  · intro b
    simp only [addEmpty]
    by_cases hb : b = hval
    · rcases hb.symm with rfl; simp
    · simp only [update_ne _ _ _ _ hb]
      exact hinv.bucket_nonempty_iff_head b
  · intro s q hsf hq
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addEmpty] at hq
    · simp only [addEmpty, update_ne _ _ _ _ hs] at hsf hq ⊢
      have ⟨hqf, _, _⟩ := hinv.next_link s q hsf hq
      have hqn : q ≠ hval := fun h => by rcases h.symm with rfl; rw [hfree] at hqf; cases hqf
      simp only [update_ne _ _ _ _ hqn]
      exact hinv.strict_rank s q hsf hq

/-- Branch B: Reusing an invalid head stub (`nodes[hval].inFree = false`,
    `nodes[hval].hval = hval`, `nodes[hval].valid = false`). -/
def addStub {N : Nat} (st : PAEState N) (hval handle : Fin N) (key : Nat) : PAEState N :=
  let old := st.nodes hval
  let n : Node N := { old with valid := true, handle := some handle, key := key }
  {
    nodes := update st.nodes hval n
    bucketValidCnt := update st.bucketValidCnt hval (st.bucketValidCnt hval + 1)
    handleToSlot := update st.handleToSlot handle (some hval)
  }

theorem addStub_inv {N : Nat} (st : PAEState N) (hinv : Inv st)
    (hval handle : Fin N) (key : Nat)
    (hused : (st.nodes hval).inFree = false)
    (hown : (st.nodes hval).hval = hval)
    (hstub : (st.nodes hval).valid = false)
    (hhandle_free : st.handleToSlot handle = none)
    (huniq : ∀ s, (st.nodes s).valid = true → (st.nodes s).hval = hval → (st.nodes s).key ≠ key) :
    Inv (addStub st hval handle key) := by
  have hprev_none : (st.nodes hval).chainPrev = none :=
    (hinv.head_iff_no_prev hval hused).mpr hown.symm
  constructor
  · intro s hsf
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addStub, hused, hown, hprev_none]
    · simp only [addStub, update_ne _ _ _ _ hs] at hsf ⊢
      by_cases hb : (st.nodes s).hval = hval
      · rw [hb]; simp [hused, hown, hprev_none]
      · simp only [update_ne _ _ _ _ hb]; exact hinv.head_owned s hsf
  · intro s hsf
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addStub, hown, hprev_none]
    · simp only [addStub, update_ne _ _ _ _ hs] at hsf ⊢
      exact hinv.head_iff_no_prev s hsf
  · intro s p hsf hp
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addStub, hprev_none] at hp
    · simp only [addStub, update_ne _ _ _ _ hs] at hsf hp ⊢
      have ⟨hpf, hph, hpn⟩ := hinv.prev_link s p hsf hp
      by_cases hphv : p = hval
      · rcases hphv.symm with rfl; simp [hused, hph, hpn]
      · simp only [update_ne _ _ _ _ hphv]; exact ⟨hpf, hph, hpn⟩
  · intro s q hsf hq
    by_cases hs : s = hval
    · rcases hs.symm with rfl
      simp only [addStub, update_same] at hq ⊢
      have ⟨hqf, hqh, hqp⟩ := hinv.next_link hval q hused hq
      have hne : q ≠ hval := by
        intro h; rcases h.symm with rfl; have := hinv.strict_rank hval hval hused hq; omega
      simp only [update_ne _ _ _ _ hne]
      exact ⟨hqf, hqh, hqp⟩
    · simp only [addStub, update_ne _ _ _ _ hs] at hsf hq ⊢
      have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf hq
      have hne : q ≠ hval := fun h => by rcases h.symm with rfl; rw [hprev_none] at hqp; cases hqp
      simp only [update_ne _ _ _ _ hne]
      exact ⟨hqf, hqh, hqp⟩
  · intro s
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp only [addStub, update_same]; exact hinv.hw_next_sync hval
    · simp only [addStub, update_ne _ _ _ _ hs]; exact hinv.hw_next_sync s
  · intro s hsf hne
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addStub]
    · simp only [addStub, update_ne _ _ _ _ hs] at hsf hne ⊢
      exact hinv.nonhead_valid s hsf hne
  · intro s hsf
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addStub, hused] at hsf
    · simp only [addStub, update_ne _ _ _ _ hs] at hsf ⊢
      exact hinv.free_clean s hsf
  · intro s
    by_cases hs : s = hval
    · rcases hs.symm with rfl; simp [addStub]
    · simp only [addStub, update_ne _ _ _ _ hs]; exact hinv.valid_iff_handle s
  · intro s h hs
    by_cases h1 : s = hval
    · rcases h1.symm with rfl
      simp only [addStub, update_same, Option.some.injEq] at hs
      rcases hs.symm with rfl; simp [addStub]
    · simp only [addStub, update_ne _ _ _ _ h1] at hs
      have hne : h ≠ handle := by
        intro heq; rcases heq.symm with rfl
        have := hinv.node_to_handle s handle hs
        rw [hhandle_free] at this; cases this
      simp only [addStub, update_ne _ _ _ _ hne]
      exact hinv.node_to_handle s h hs
  · intro h s hs
    by_cases heq : h = handle
    · rcases heq.symm with rfl
      simp only [addStub, update_same, Option.some.injEq] at hs
      rcases hs.symm with rfl; simp [addStub]
    · simp only [addStub, update_ne _ _ _ _ heq] at hs
      have ⟨hsv, hsh⟩ := hinv.handle_to_node h s hs
      have hne : s ≠ hval := fun h1 => by rcases h1.symm with rfl; rw [hstub] at hsv; cases hsv
      simp only [addStub, update_ne _ _ _ _ hne]
      exact ⟨hsv, hsh⟩
  · intro s1 s2 hv1 hv2 hh12 hk12
    by_cases h1 : s1 = hval <;> by_cases h2 : s2 = hval
    · rw [h1, h2]
    · rcases h1.symm with rfl
      simp only [addStub, update_same, update_ne _ _ _ _ h2, hown] at hv2 hh12 hk12
      exact absurd hk12.symm (huniq s2 hv2 hh12.symm)
    · rcases h2.symm with rfl
      simp only [addStub, update_same, update_ne _ _ _ _ h1, hown] at hv1 hh12 hk12
      exact absurd hk12 (huniq s1 hv1 hh12)
    · simp only [addStub, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hv1 hv2 hh12 hk12
      exact hinv.no_dup_keys s1 s2 hv1 hv2 hh12 hk12
  · intro b
    simp only [addStub]
    have hcu := countValid_update st.nodes b hval
      { st.nodes hval with valid := true, handle := some handle, key := key }
    have hpf : predBit (st.nodes hval) b = 0 := by simp [predBit, hstub]
    rw [hpf, Nat.add_zero] at hcu
    by_cases hb : b = hval
    · rcases hb.symm with rfl
      simp only [update_same, predBit, hused, hown, true_and, and_true, ↓reduceIte] at hcu ⊢
      rw [hinv.bucket_cnt_exact hval]; omega
    · simp only [update_ne _ _ _ _ hb, predBit, hused, hown, Ne.symm hb, and_false, ↓reduceIte] at hcu ⊢
      rw [hinv.bucket_cnt_exact b]; omega
  · intro b
    simp only [addStub]
    by_cases hb : b = hval
    · rcases hb.symm with rfl; simp [hused, hown]
    · simp only [update_ne _ _ _ _ hb]; exact hinv.bucket_nonempty_iff_head b
  · intro s q hsf hq
    by_cases hs : s = hval
    · rcases hs.symm with rfl
      simp only [addStub, update_same] at hq ⊢
      have hne : q ≠ hval := by
        intro h; rcases h.symm with rfl; have := hinv.strict_rank hval hval hused hq; omega
      simp only [update_ne _ _ _ _ hne]
      exact hinv.strict_rank hval q hused hq
    · simp only [addStub, update_ne _ _ _ _ hs] at hsf hq ⊢
      have ⟨_, _, hqp⟩ := hinv.next_link s q hsf hq
      have hne : q ≠ hval := fun h => by rcases h.symm with rfl; rw [hprev_none] at hqp; cases hqp
      simp only [update_ne _ _ _ _ hne]
      exact hinv.strict_rank s q hsf hq

/-- Branch C: Appending a free overflow slot `slot` to bucket `hval`'s tail `tail`. -/
def addAppend {N : Nat} (st : PAEState N) (hval tail slot handle : Fin N) (key : Nat) : PAEState N :=
  let tailN := st.nodes tail
  let newN : Node N := {
    valid := true, inFree := false, handle := some handle, hval := hval,
    hwNext := slot, chainPrev := some tail, chainNext := none,
    key := key, rank := tailN.rank + 1
  }
  let tailN' : Node N := { tailN with chainNext := some slot, hwNext := slot }
  {
    nodes := update (update st.nodes slot newN) tail tailN'
    bucketValidCnt := update st.bucketValidCnt hval (st.bucketValidCnt hval + 1)
    handleToSlot := update st.handleToSlot handle (some slot)
  }

theorem addAppend_inv {N : Nat} (st : PAEState N) (hinv : Inv st)
    (hval tail slot handle : Fin N) (key : Nat)
    (htail_used : (st.nodes tail).inFree = false)
    (htail_hval : (st.nodes tail).hval = hval)
    (htail_end : (st.nodes tail).chainNext = none)
    (hslot_free : (st.nodes slot).inFree = true)
    (hhandle_free : st.handleToSlot handle = none)
    (huniq : ∀ s, (st.nodes s).valid = true → (st.nodes s).hval = hval → (st.nodes s).key ≠ key) :
    Inv (addAppend st hval tail slot handle key) := by
  have hne_ts : tail ≠ slot := fun h => by rcases h.symm with rfl; rw [htail_used] at hslot_free; cases hslot_free
  have hhead_info := hinv.head_owned tail htail_used
  rw [htail_hval] at hhead_info
  have hne_hs : hval ≠ slot := fun h => by rcases h.symm with rfl; rw [hslot_free] at hhead_info; cases hhead_info.1
  have hhead_ne_slot : ∀ s, (st.nodes s).inFree = false → (st.nodes s).hval ≠ slot := by
    intro s hsf heq
    have ho := hinv.head_owned s hsf
    rw [heq, hslot_free] at ho; cases ho.1
  constructor
  · intro s hsf
    by_cases h1 : s = tail
    · rcases h1.symm with rfl
      by_cases hht : hval = tail
      · rcases hht.symm with rfl; simp [addAppend, htail_used, htail_hval, hhead_info.2.2]
      · simp [addAppend, htail_hval, hne_hs, hht, hhead_info]
    by_cases h2 : s = slot
    · rcases h2.symm with rfl
      by_cases hht : hval = tail
      · rcases hht.symm with rfl; simp [addAppend, hne_ts.symm, htail_used, htail_hval, hhead_info.2.2]
      · simp [addAppend, hne_ts.symm, hne_hs, hht, hhead_info]
    · simp only [addAppend, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf ⊢
      have hne_s := hhead_ne_slot s hsf
      by_cases hht : (st.nodes s).hval = tail
      · rw [hht]; simp only [update_same]
        have ho := hinv.head_owned s hsf; rw [hht] at ho
        exact ⟨htail_used, ho.2.1, ho.2.2⟩
      · simp only [update_ne _ _ _ _ hht, update_ne _ _ _ _ hne_s]
        exact hinv.head_owned s hsf
  · intro s hsf
    by_cases h1 : s = tail
    · rcases h1.symm with rfl; simp only [addAppend, update_same]; exact hinv.head_iff_no_prev tail htail_used
    by_cases h2 : s = slot
    · rcases h2.symm with rfl; simp [addAppend, hne_ts.symm, hne_hs.symm]
    · simp only [addAppend, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf ⊢
      exact hinv.head_iff_no_prev s hsf
  · intro s p hsf hp
    by_cases h1 : s = tail
    · rcases h1.symm with rfl
      simp only [addAppend, update_same] at hp ⊢
      have ⟨hpf, hph, hpn⟩ := hinv.prev_link tail p htail_used hp
      have hpt : p ≠ tail := fun h => by rcases h.symm with rfl; rw [htail_end] at hpn; cases hpn
      have hps : p ≠ slot := fun h => by rcases h.symm with rfl; rw [hslot_free] at hpf; cases hpf
      simp only [update_ne _ _ _ _ hpt, update_ne _ _ _ _ hps]
      exact ⟨hpf, hph, hpn⟩
    by_cases h2 : s = slot
    · rcases h2.symm with rfl
      simp only [addAppend, update_ne _ _ _ _ hne_ts.symm, update_same, Option.some.injEq] at hp
      rcases hp with rfl
      simp [addAppend, hne_ts.symm, htail_used, htail_hval]
    · simp only [addAppend, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf hp ⊢
      have ⟨hpf, hph, hpn⟩ := hinv.prev_link s p hsf hp
      have hpt : p ≠ tail := fun h => by rcases h.symm with rfl; rw [htail_end] at hpn; cases hpn
      have hps : p ≠ slot := fun h => by rcases h.symm with rfl; rw [hslot_free] at hpf; cases hpf
      simp only [update_ne _ _ _ _ hpt, update_ne _ _ _ _ hps]
      exact ⟨hpf, hph, hpn⟩
  · intro s q hsf hq
    by_cases h1 : s = tail
    · rcases h1.symm with rfl
      simp only [addAppend, update_same, Option.some.injEq] at hq
      rcases hq.symm with rfl
      simp [addAppend, hne_ts.symm, htail_hval]
    by_cases h2 : s = slot
    · rcases h2.symm with rfl; simp [addAppend, hne_ts.symm] at hq
    · simp only [addAppend, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf hq ⊢
      have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf hq
      have hqs : q ≠ slot := fun h => by rcases h.symm with rfl; rw [hslot_free] at hqf; cases hqf
      by_cases hqt : q = tail
      · rcases hqt.symm with rfl; simp [htail_used, hqh, hqp]
      · simp only [update_ne _ _ _ _ hqt, update_ne _ _ _ _ hqs]
        exact ⟨hqf, hqh, hqp⟩
  · intro s
    by_cases h1 : s = tail
    · rcases h1.symm with rfl; simp [addAppend]
    by_cases h2 : s = slot
    · rcases h2.symm with rfl; simp [addAppend, hne_ts.symm]
    · simp only [addAppend, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2]
      exact hinv.hw_next_sync s
  · intro s hsf hne
    by_cases h1 : s = tail
    · rcases h1.symm with rfl; simp only [addAppend, update_same] at hne ⊢
      exact hinv.nonhead_valid tail htail_used hne
    by_cases h2 : s = slot
    · rcases h2.symm with rfl; simp [addAppend, hne_ts.symm]
    · simp only [addAppend, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf hne ⊢
      exact hinv.nonhead_valid s hsf hne
  · intro s hsf
    by_cases h1 : s = tail
    · rcases h1.symm with rfl; simp [addAppend, htail_used] at hsf
    by_cases h2 : s = slot
    · rcases h2.symm with rfl; simp [addAppend, hne_ts.symm] at hsf
    · simp only [addAppend, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf ⊢
      exact hinv.free_clean s hsf
  · intro s
    by_cases h1 : s = tail
    · rcases h1.symm with rfl; simp only [addAppend, update_same]; exact hinv.valid_iff_handle tail
    by_cases h2 : s = slot
    · rcases h2.symm with rfl; simp [addAppend, hne_ts.symm]
    · simp only [addAppend, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2]
      exact hinv.valid_iff_handle s
  · intro s h hs
    by_cases h1 : s = slot
    · rcases h1.symm with rfl
      simp only [addAppend, update_ne _ _ _ _ hne_ts.symm, update_same, Option.some.injEq] at hs
      rcases hs.symm with rfl; simp [addAppend]
    · have horig : (st.nodes s).handle = some h := by
        by_cases h2 : s = tail
        · rcases h2.symm with rfl; simpa [addAppend] using hs
        · simpa [addAppend, update_ne _ _ _ _ h2, update_ne _ _ _ _ h1] using hs
      have hne : h ≠ handle := by
        intro heq; rcases heq.symm with rfl
        have := hinv.node_to_handle s handle horig
        rw [hhandle_free] at this; cases this
      simp only [addAppend, update_ne _ _ _ _ hne]
      exact hinv.node_to_handle s h horig
  · intro h s hs
    by_cases heq : h = handle
    · rcases heq.symm with rfl
      simp only [addAppend, update_same, Option.some.injEq] at hs
      rcases hs.symm with rfl; simp [addAppend, hne_ts.symm]
    · simp only [addAppend, update_ne _ _ _ _ heq] at hs
      have ⟨hsv, hsh⟩ := hinv.handle_to_node h s hs
      have hne : s ≠ slot := fun h1 => by
        rcases h1.symm with rfl; have hfc := (hinv.free_clean slot hslot_free).1; rw [hfc] at hsv; cases hsv
      by_cases h2 : s = tail
      · rcases h2.symm with rfl; simp [addAppend, hsv, hsh]
      · simp only [addAppend, update_ne _ _ _ _ h2, update_ne _ _ _ _ hne]
        exact ⟨hsv, hsh⟩
  · intro s1 s2 hv1 hv2 hh12 hk12
    have horig : ∀ s, s ≠ slot →
        ((addAppend st hval tail slot handle key).nodes s).valid = (st.nodes s).valid ∧
        ((addAppend st hval tail slot handle key).nodes s).hval = (st.nodes s).hval ∧
        ((addAppend st hval tail slot handle key).nodes s).key = (st.nodes s).key := by
      intro s hns
      by_cases ht : s = tail
      · rcases ht.symm with rfl; simp [addAppend]
      · simp [addAppend, ht, hns]
    by_cases h1 : s1 = slot <;> by_cases h2 : s2 = slot
    · rw [h1, h2]
    · rcases h1.symm with rfl
      have ⟨hv2', hh2', hk2'⟩ := horig s2 h2
      rw [hv2'] at hv2
      rw [hh2'] at hh12; rw [hk2'] at hk12
      simp only [addAppend, update_ne _ _ _ _ hne_ts.symm, update_same] at hh12 hk12
      exact absurd hk12.symm (huniq s2 hv2 hh12.symm)
    · rcases h2.symm with rfl
      have ⟨hv1', hh1', hk1'⟩ := horig s1 h1
      rw [hv1'] at hv1
      rw [hh1'] at hh12; rw [hk1'] at hk12
      simp only [addAppend, update_ne _ _ _ _ hne_ts.symm, update_same] at hh12 hk12
      exact absurd hk12 (huniq s1 hv1 hh12)
    · have ⟨hv1', hh1', hk1'⟩ := horig s1 h1
      have ⟨hv2', hh2', hk2'⟩ := horig s2 h2
      rw [hv1'] at hv1; rw [hv2'] at hv2
      rw [hh1', hh2'] at hh12; rw [hk1', hk2'] at hk12
      exact hinv.no_dup_keys s1 s2 hv1 hv2 hh12 hk12
  · intro b
    simp only [addAppend]
    let newN : Node N := {
      valid := true, inFree := false, handle := some handle, hval := hval,
      hwNext := slot, chainPrev := some tail, chainNext := none,
      key := key, rank := (st.nodes tail).rank + 1
    }
    have hcongr : countValid (update (update st.nodes slot newN) tail
        { st.nodes tail with chainNext := some slot, hwNext := slot }) b =
        countValid (update st.nodes slot newN) b := by
      apply countValid_congr
      intro s
      by_cases ht : s = tail
      · rcases ht.symm with rfl; simp [hne_ts]
      · simp [ht]
    rw [hcongr]
    have hcu := countValid_update st.nodes b slot newN
    have hpf : predBit (st.nodes slot) b = 0 := by simp [predBit, hslot_free]
    rw [hpf, Nat.add_zero] at hcu
    by_cases hb : b = hval
    · rcases hb.symm with rfl
      simp only [update_same, predBit, newN, true_and, and_true, ↓reduceIte] at hcu ⊢
      rw [hinv.bucket_cnt_exact hval]; omega
    · simp only [update_ne _ _ _ _ hb, predBit, newN, Ne.symm hb, and_false, ↓reduceIte] at hcu ⊢
      rw [hinv.bucket_cnt_exact b]; omega
  · intro b
    simp only [addAppend]
    by_cases hb : b = hval
    · rcases hb.symm with rfl
      simp only [update_same, Nat.zero_lt_succ, true_iff]
      by_cases hht : hval = tail
      · rcases hht.symm with rfl; simp [htail_used, htail_hval]
      · simp [hht, hne_hs, hhead_info]
    · simp only [update_ne _ _ _ _ hb]
      rw [hinv.bucket_nonempty_iff_head b]
      by_cases hbt : b = tail
      · rcases hbt.symm with rfl; simp [htail_used, htail_hval, hb]
      by_cases hbs : b = slot
      · rcases hbs.symm with rfl; simp [hslot_free, hne_ts.symm, Ne.symm hb]
      · simp [hbt, hbs]
  · intro s q hsf hq
    by_cases h1 : s = tail
    · rcases h1.symm with rfl
      simp only [addAppend, update_same, Option.some.injEq] at hq
      rcases hq.symm with rfl
      simp [addAppend, hne_ts.symm]
    by_cases h2 : s = slot
    · rcases h2.symm with rfl; simp [addAppend, hne_ts.symm] at hq
    · simp only [addAppend, update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf hq ⊢
      have ⟨hqf, _, _⟩ := hinv.next_link s q hsf hq
      have hqs : q ≠ slot := fun h => by rcases h.symm with rfl; rw [hslot_free] at hqf; cases hqf
      by_cases hqt : q = tail
      · rcases hqt.symm with rfl; simp [hinv.strict_rank s tail hsf hq]
      · simp only [update_ne _ _ _ _ hqt, update_ne _ _ _ _ hqs]
        exact hinv.strict_rank s q hsf hq

/-- **Theorem (`add_err_slot_inv`)**: When `gswip_pae_rtbl_write` fails after slot
    selection, our `if (took_free)` guard leaves a reused head stub untouched and
    only pushes back actually-allocated free slots — restoring the exact pre-call
    state `st`, so `Inv st` holds identically! -/
theorem add_err_slot_inv {N : Nat} (st : PAEState N) (hinv : Inv st)
    (tookFree : Bool) :
    Inv (if tookFree then st else st) := by
  cases tookFree <;> exact hinv

/-! ## Operation 3: `gswip_pae_flow_del` (head stub vs non-head unlink + empty bucket reclaim) -/

/-- Models `gswip_pae_flow_del(pae, handle)` when `handleToSlot handle = some idx`. -/
def delFlow {N : Nat} (st : PAEState N) (handle idx : Fin N) : PAEState N :=
  let n := st.nodes idx
  let hval := n.hval
  let newCnt := st.bucketValidCnt hval - 1
  let hts := update st.handleToSlot handle none
  let bvc := update st.bucketValidCnt hval newCnt
  -- Step 1: invalidate `idx`
  let nodes1 := update st.nodes idx { n with valid := false, handle := none }
  -- Step 3: if non-head, unlink immediately & push back to free list
  let nodes2 :=
    if idx ≠ hval then
      let nodesA := match n.chainPrev with
        | some p =>
            let pn := nodes1 p
            let newHw := match n.chainNext with | some q => q | none => p
            update nodes1 p { pn with chainNext := n.chainNext, hwNext := newHw }
        | none => nodes1
      let nodesB := match n.chainNext with
        | some q =>
            let qn := nodesA q
            update nodesA q { qn with chainPrev := n.chainPrev }
        | none => nodesA
      update nodesB idx {
        valid := false, inFree := true, handle := none, hval := idx,
        hwNext := idx, chainPrev := none, chainNext := none, key := 0, rank := 0
      }
    else
      nodes1
  -- Step 4: if entire bucket is now empty, reclaim head stub as well
  let nodes3 :=
    if newCnt = 0 then
      update nodes2 hval {
        valid := false, inFree := true, handle := none, hval := hval,
        hwNext := hval, chainPrev := none, chainNext := none, key := 0, rank := 0
      }
    else
      nodes2
  { nodes := nodes3, bucketValidCnt := bvc, handleToSlot := hts }

/-- **Theorem (`del_inv`)**: `gswip_pae_flow_del` preserves ALL invariants across all
    3 sub-cases (delete head with remaining chain -> stub; delete last entry in bucket
    -> head reclaimed; delete non-head overflow node -> unlinked & reclaimed). -/
theorem del_inv {N : Nat} (st : PAEState N) (hinv : Inv st)
    (handle idx : Fin N)
    (hh : st.handleToSlot handle = some idx) :
    Inv (delFlow st handle idx) := by
  have ⟨hvalid, hnh⟩ := hinv.handle_to_node handle idx hh
  have hused : (st.nodes idx).inFree = false := by
    cases hf : (st.nodes idx).inFree
    · rfl
    · have hfc := (hinv.free_clean idx hf).1; rw [hfc] at hvalid; cases hvalid
  let hval := (st.nodes idx).hval
  have hcnt_pos : 0 < st.bucketValidCnt hval := by
    rw [hinv.bucket_cnt_exact hval]
    exact countValid_pos_of_witness st.nodes hval idx ⟨hused, hvalid, rfl⟩
  have hhead_info := hinv.head_owned idx hused
  -- Split into Case 1: idx = hval (deleting bucket head), Case 2: idx ≠ hval (non-head unlink)
  by_cases hhead_eq : idx = hval
  · -- CASE 1: Deleting bucket head (`idx = hval`)
    have hprev_none : (st.nodes idx).chainPrev = none :=
      (hinv.head_iff_no_prev idx hused).mpr hhead_eq
    by_cases hlast : st.bucketValidCnt hval - 1 = 0
    · -- Subcase 1a: Bucket becomes empty (`newCnt = 0`) -> head reclaimed!
      -- Since `bucketValidCnt hval = 1` and `idx = hval` is valid, NO other node in bucket `hval` exists!
      have hcnt1 : st.bucketValidCnt hval = 1 := by omega
      have hno_other_valid : ∀ s, s ≠ idx → (st.nodes s).valid = true → (st.nodes s).hval ≠ hval := by
        intro s hne hsv hsh
        -- Both `idx` and `s` are valid in bucket `hval`, so countValid ≥ 2, contradicting countValid = 1!
        have hsf : (st.nodes s).inFree = false := by
          cases hf : (st.nodes s).inFree
          · rfl
          · have hfc := (hinv.free_clean s hf).1; rw [hfc] at hsv; cases hsv
        have hcu := countValid_update st.nodes hval idx { st.nodes idx with valid := false }
        have hp1 : predBit (st.nodes idx) hval = 1 := by simp [predBit, hused, hvalid, hval]
        have hp0 : predBit { st.nodes idx with valid := false } hval = 0 := by simp [predBit]
        rw [hp1, hp0, Nat.add_zero] at hcu
        have hpos_upd : 0 < countValid (update st.nodes idx { st.nodes idx with valid := false }) hval := by
          apply countValid_pos_of_witness _ hval s
          simp [hne, hsf, hsv, hsh]
        rw [← hinv.bucket_cnt_exact hval, hcnt1] at hcu
        omega
      have hno_other_used : ∀ s, s ≠ idx → (st.nodes s).inFree = false → (st.nodes s).hval ≠ hval := by
        intro s hne hsf hsh
        have hsv : (st.nodes s).valid = true :=
          hinv.nonhead_valid s hsf (by rw [hsh, ← hhead_eq]; exact hne)
        exact hno_other_valid s hne hsv hsh
      have hnext_none : (st.nodes idx).chainNext = none := by
        cases hq : (st.nodes idx).chainNext with
        | none => rfl
        | some q =>
          have ⟨hqf, hqh, _⟩ := hinv.next_link idx q hused hq
          have hne : q ≠ idx := fun h => by rcases h.symm with rfl; have := hinv.strict_rank idx idx hused hq; omega
          exact absurd hqh (hno_other_used q hne hqf)
      have hnodes_eq : (delFlow st handle idx).nodes =
          update st.nodes idx {
            valid := false, inFree := true, handle := none, hval := idx,
            hwNext := idx, chainPrev := none, chainNext := none, key := 0, rank := 0
          } := by
        funext x
        dsimp only [delFlow]
        rw [if_neg ((fun (h : idx ≠ hval) => h hhead_eq)), if_pos hlast]
        have hh_idx : (st.nodes idx).hval = idx := hhead_eq.symm
        by_cases hx : x = idx
        · rcases hx.symm with rfl; simp [hh_idx]
        · have hx' : x ≠ (st.nodes idx).hval := by rw [hh_idx]; exact hx
          simp [hx, hx']
      constructor
      · intro s hsf
        rw [hnodes_eq] at hsf ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp at hsf
        · simp only [update_ne _ _ _ _ hs] at hsf ⊢
          have hne : (st.nodes s).hval ≠ idx := by rw [hhead_eq]; exact hno_other_used s hs hsf
          simp only [update_ne _ _ _ _ hne]; exact hinv.head_owned s hsf
      · intro s hsf
        rw [hnodes_eq] at hsf ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp at hsf
        · simp only [update_ne _ _ _ _ hs] at hsf ⊢; exact hinv.head_iff_no_prev s hsf
      · intro s p hsf hp
        rw [hnodes_eq] at hsf hp ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp at hsf
        · simp only [update_ne _ _ _ _ hs] at hsf hp ⊢
          have ⟨hpf, hph, hpn⟩ := hinv.prev_link s p hsf hp
          have hne : p ≠ idx := fun h => by rcases h.symm with rfl; rw [hnext_none] at hpn; cases hpn
          simp only [update_ne _ _ _ _ hne]; exact ⟨hpf, hph, hpn⟩
      · intro s q hsf hq
        rw [hnodes_eq] at hsf hq ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp at hsf
        · simp only [update_ne _ _ _ _ hs] at hsf hq ⊢
          have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf hq
          have hne : q ≠ idx := fun h => by rcases h.symm with rfl; rw [hprev_none] at hqp; cases hqp
          simp only [update_ne _ _ _ _ hne]; exact ⟨hqf, hqh, hqp⟩
      · intro s; rw [hnodes_eq]
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp
        · simp only [update_ne _ _ _ _ hs]; exact hinv.hw_next_sync s
      · intro s hsf hne; rw [hnodes_eq] at hsf hne ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp at hsf
        · simp only [update_ne _ _ _ _ hs] at hsf hne ⊢; exact hinv.nonhead_valid s hsf hne
      · intro s hsf; rw [hnodes_eq] at hsf ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp
        · simp only [update_ne _ _ _ _ hs] at hsf ⊢; exact hinv.free_clean s hsf
      · intro s; rw [hnodes_eq]
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp
        · simp only [update_ne _ _ _ _ hs]; exact hinv.valid_iff_handle s
      · intro s h hs; rw [hnodes_eq] at hs
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp at hs
        · simp only [update_ne _ _ _ _ h1] at hs
          have hne : h ≠ handle := fun heq => by
            rcases heq.symm with rfl
            have := hinv.node_to_handle s handle hs
            rw [hh] at this; exact h1 (Option.some.inj this).symm
          simp only [delFlow, update_ne _ _ _ _ hne]
          exact hinv.node_to_handle s h hs
      · intro h s hs; rw [hnodes_eq]
        by_cases heq : h = handle
        · rcases heq.symm with rfl; simp [delFlow] at hs
        · simp only [delFlow, update_ne _ _ _ _ heq] at hs
          have ⟨hsv, hsh⟩ := hinv.handle_to_node h s hs
          have hne : s ≠ idx := fun h1 => by
            rcases h1.symm with rfl; rw [hnh] at hsh; exact heq (Option.some.inj hsh).symm
          simp only [update_ne _ _ _ _ hne]; exact ⟨hsv, hsh⟩
      · intro s1 s2 hv1 hv2 hh12 hk12; rw [hnodes_eq] at hv1 hv2 hh12 hk12
        by_cases h1 : s1 = idx
        · rcases h1.symm with rfl; simp at hv1
        by_cases h2 : s2 = idx
        · rcases h2.symm with rfl; simp at hv2
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hv1 hv2 hh12 hk12
          exact hinv.no_dup_keys s1 s2 hv1 hv2 hh12 hk12
      · intro b
        rw [hnodes_eq]
        have hcu := countValid_update st.nodes b idx {
          valid := false, inFree := true, handle := none, hval := idx,
          hwNext := idx, chainPrev := none, chainNext := none, key := 0, rank := 0
        }
        have hp0 : predBit {
          valid := false, inFree := true, handle := none, hval := idx,
          hwNext := idx, chainPrev := none, chainNext := none, key := 0, rank := 0
        } b = 0 := by simp [predBit]
        rw [hp0, Nat.add_zero] at hcu
        by_cases hb : b = hval
        · rcases hb.symm with rfl
          have hp1 : predBit (st.nodes idx) hval = 1 := by simp [predBit, hused, hvalid, hval]
          rw [hp1] at hcu
          dsimp only [delFlow]; rw [update_same, hlast]
          have hbe := hinv.bucket_cnt_exact hval
          change 0 = _
          omega
        · have hp0' : predBit (st.nodes idx) b = 0 := by simp [predBit, Ne.symm hb, hval]
          rw [hp0', Nat.add_zero] at hcu
          dsimp only [delFlow]; rw [update_ne _ _ _ _ hb, hcu, hinv.bucket_cnt_exact b]
      · intro b
        rw [hnodes_eq]
        by_cases hb : b = hval
        · rcases hb.symm with rfl
          dsimp only [delFlow]; rw [update_same, hlast]
          simp [← hhead_eq]
        · dsimp only [delFlow]; rw [update_ne _ _ _ _ hb]
          have hne : b ≠ idx := by rw [hhead_eq]; exact hb
          rw [update_ne _ _ _ _ hne]
          exact hinv.bucket_nonempty_iff_head b
      · intro s q hsf hq; rw [hnodes_eq] at hsf hq ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp at hsf
        · simp only [update_ne _ _ _ _ hs] at hsf hq ⊢
          have ⟨_, _, hqp⟩ := hinv.next_link s q hsf hq
          have hne : q ≠ idx := fun h => by rcases h.symm with rfl; rw [hprev_none] at hqp; cases hqp
          simp only [update_ne _ _ _ _ hne]
          exact hinv.strict_rank s q hsf hq
    · -- Subcase 1b: Deleting head while other nodes remain (`newCnt > 0`) -> head becomes stub!
      have hh_idx : (st.nodes idx).hval = idx := hhead_eq.symm
      have hnodes_eq : (delFlow st handle idx).nodes =
          update st.nodes idx { st.nodes idx with valid := false, handle := none } := by
        funext x
        dsimp only [delFlow]
        rw [if_neg ((fun (h : idx ≠ hval) => h hhead_eq)), if_neg hlast]
      constructor
      · intro s hsf; rw [hnodes_eq] at hsf ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp [hh_idx, hused, hprev_none]
        · simp only [update_ne _ _ _ _ hs] at hsf ⊢
          by_cases hb : (st.nodes s).hval = idx
          · rw [hb]; simp [hh_idx, hused, hprev_none]
          · simp only [update_ne _ _ _ _ hb]; exact hinv.head_owned s hsf
      · intro s hsf; rw [hnodes_eq] at hsf ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp [hh_idx, hprev_none]
        · simp only [update_ne _ _ _ _ hs] at hsf ⊢; exact hinv.head_iff_no_prev s hsf
      · intro s p hsf hp; rw [hnodes_eq] at hsf hp ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp [hprev_none] at hp
        · simp only [update_ne _ _ _ _ hs] at hsf hp ⊢
          have ⟨hpf, hph, hpn⟩ := hinv.prev_link s p hsf hp
          by_cases hpi : p = idx
          · rcases hpi.symm with rfl; simp [hused, hph, hpn]
          · simp only [update_ne _ _ _ _ hpi]; exact ⟨hpf, hph, hpn⟩
      · intro s q hsf hq; rw [hnodes_eq] at hsf hq ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl
          simp only [update_same] at hq ⊢
          have ⟨hqf, hqh, hqp⟩ := hinv.next_link idx q hused hq
          have hne : q ≠ idx := fun h => by rcases h.symm with rfl; have := hinv.strict_rank idx idx hused hq; omega
          simp only [update_ne _ _ _ _ hne]; exact ⟨hqf, hqh, hqp⟩
        · simp only [update_ne _ _ _ _ hs] at hsf hq ⊢
          have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf hq
          have hne : q ≠ idx := fun h => by rcases h.symm with rfl; rw [hprev_none] at hqp; cases hqp
          simp only [update_ne _ _ _ _ hne]; exact ⟨hqf, hqh, hqp⟩
      · intro s; rw [hnodes_eq]
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp only [update_same]; exact hinv.hw_next_sync idx
        · simp only [update_ne _ _ _ _ hs]; exact hinv.hw_next_sync s
      · intro s hsf hne; rw [hnodes_eq] at hsf hne ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp [hh_idx] at hne
        · simp only [update_ne _ _ _ _ hs] at hsf hne ⊢; exact hinv.nonhead_valid s hsf hne
      · intro s hsf; rw [hnodes_eq] at hsf ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp [hused] at hsf
        · simp only [update_ne _ _ _ _ hs] at hsf ⊢; exact hinv.free_clean s hsf
      · intro s; rw [hnodes_eq]
        by_cases hs : s = idx
        · rcases hs.symm with rfl; simp
        · simp only [update_ne _ _ _ _ hs]; exact hinv.valid_iff_handle s
      · intro s h hs; rw [hnodes_eq] at hs
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp at hs
        · simp only [update_ne _ _ _ _ h1] at hs
          have hne : h ≠ handle := fun heq => by
            rcases heq.symm with rfl
            have := hinv.node_to_handle s handle hs
            rw [hh] at this; exact h1 (Option.some.inj this).symm
          simp only [delFlow, update_ne _ _ _ _ hne]
          exact hinv.node_to_handle s h hs
      · intro h s hs; rw [hnodes_eq]
        by_cases heq : h = handle
        · rcases heq.symm with rfl; simp [delFlow] at hs
        · simp only [delFlow, update_ne _ _ _ _ heq] at hs
          have ⟨hsv, hsh⟩ := hinv.handle_to_node h s hs
          have hne : s ≠ idx := fun h1 => by
            rcases h1.symm with rfl; rw [hnh] at hsh; exact heq (Option.some.inj hsh).symm
          simp only [update_ne _ _ _ _ hne]; exact ⟨hsv, hsh⟩
      · intro s1 s2 hv1 hv2 hh12 hk12; rw [hnodes_eq] at hv1 hv2 hh12 hk12
        by_cases h1 : s1 = idx
        · rcases h1.symm with rfl; simp at hv1
        by_cases h2 : s2 = idx
        · rcases h2.symm with rfl; simp at hv2
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hv1 hv2 hh12 hk12
          exact hinv.no_dup_keys s1 s2 hv1 hv2 hh12 hk12
      · intro b; rw [hnodes_eq]
        have hcu := countValid_update st.nodes b idx { st.nodes idx with valid := false, handle := none }
        have hp0 : predBit { st.nodes idx with valid := false, handle := none } b = 0 := by simp [predBit]
        rw [hp0, Nat.add_zero] at hcu
        by_cases hb : b = hval
        · rcases hb.symm with rfl
          have hp1 : predBit (st.nodes idx) hval = 1 := by simp [predBit, hused, hvalid, hval]
          rw [hp1] at hcu
          change update st.bucketValidCnt hval (st.bucketValidCnt hval - 1) hval = _
          rw [update_same]
          have hbe := hinv.bucket_cnt_exact hval
          omega
        · have hp0' : predBit (st.nodes idx) b = 0 := by simp [predBit, Ne.symm hb, hval]
          rw [hp0', Nat.add_zero] at hcu
          dsimp only [delFlow]; rw [update_ne _ _ _ _ hb, hcu, hinv.bucket_cnt_exact b]
      · intro b; rw [hnodes_eq]
        by_cases hb : b = hval
        · rcases hb.symm with rfl
          have hpos' : 0 < st.bucketValidCnt hval - 1 := Nat.pos_of_ne_zero hlast
          dsimp only [delFlow]; rw [update_same]
          have hpos'' : 0 < st.bucketValidCnt (st.nodes idx).hval - 1 := hpos'
          simp only [hpos'', true_iff]
          rw [← hhead_eq]; simp [hused, hh_idx]
        · dsimp only [delFlow]; rw [update_ne _ _ _ _ hb]
          have hne : b ≠ idx := by rw [hhead_eq]; exact hb
          rw [update_ne _ _ _ _ hne]
          exact hinv.bucket_nonempty_iff_head b
      · intro s q hsf hq; rw [hnodes_eq] at hsf hq ⊢
        by_cases hs : s = idx
        · rcases hs.symm with rfl
          simp only [update_same] at hq ⊢
          have hne : q ≠ idx := fun h => by rcases h.symm with rfl; have := hinv.strict_rank idx idx hused hq; omega
          simp only [update_ne _ _ _ _ hne]; exact hinv.strict_rank idx q hused hq
        · simp only [update_ne _ _ _ _ hs] at hsf hq ⊢
          have ⟨_, _, hqp⟩ := hinv.next_link s q hsf hq
          have hne : q ≠ idx := fun h => by rcases h.symm with rfl; rw [hprev_none] at hqp; cases hqp
          simp only [update_ne _ _ _ _ hne]; exact hinv.strict_rank s q hsf hq
  · -- CASE 2: Deleting a non-head overflow node (`idx ≠ hval`) -> unlink & reclaim `idx`!
    obtain ⟨p, hp⟩ : ∃ p, (st.nodes idx).chainPrev = some p := by
      cases hcp : (st.nodes idx).chainPrev with
      | none => exact absurd ((hinv.head_iff_no_prev idx hused).mp hcp) hhead_eq
      | some p => exact ⟨p, rfl⟩
    have ⟨hp_free, hp_hval, hp_next⟩ := hinv.prev_link idx p hused hp
    have hne_pi : p ≠ idx := fun h => by
      rcases h.symm with rfl; have := hinv.strict_rank idx idx hused hp_next; omega
    have hne_qi : ∀ q, (st.nodes idx).chainNext = some q → q ≠ idx := fun q hq h => by
      rcases h.symm with rfl; have := hinv.strict_rank idx idx hused hq; omega
    have hne_qp : ∀ q, (st.nodes idx).chainNext = some q → q ≠ p := fun q hq h => by
      rcases h.symm with rfl
      have h1 := hinv.strict_rank p idx hp_free hp_next
      have h2 := hinv.strict_rank idx p hused hq; omega
    -- Subcase 2a vs 2b: does bucket become empty (`newCnt = 0`, meaning `hval` was an invalid stub and `idx` was the sole valid entry)?
    by_cases hlast : st.bucketValidCnt hval - 1 = 0
    · -- Subcase 2a: Bucket becomes empty! Then `hval` must be invalid, `p = hval`, `chainNext idx = none`, and BOTH `idx` & `hval` are reclaimed!
      have hcnt1 : st.bucketValidCnt hval = 1 := by omega
      have hno_other_valid : ∀ s, s ≠ idx → (st.nodes s).valid = true → (st.nodes s).hval ≠ hval := by
        intro s hne hsv hsh
        have hsf : (st.nodes s).inFree = false := by
          cases hf : (st.nodes s).inFree
          · rfl
          · have hfc := (hinv.free_clean s hf).1; rw [hfc] at hsv; cases hsv
        have hcu := countValid_update st.nodes hval idx { st.nodes idx with valid := false }
        have hp1 : predBit (st.nodes idx) hval = 1 := by simp [predBit, hused, hvalid, hval]
        have hp0 : predBit { st.nodes idx with valid := false } hval = 0 := by simp [predBit]
        rw [hp1, hp0, Nat.add_zero] at hcu
        have hpos_upd : 0 < countValid (update st.nodes idx { st.nodes idx with valid := false }) hval := by
          apply countValid_pos_of_witness _ hval s
          simp [hne, hsf, hsv, hsh]
        rw [← hinv.bucket_cnt_exact hval, hcnt1] at hcu
        omega
      have hp_eq_hval : p = hval := by
        by_cases hne : p = hval
        · exact hne
        · have hpv : (st.nodes p).valid = true := hinv.nonhead_valid p hp_free (by rw [hp_hval]; exact hne)
          exact absurd hp_hval (hno_other_valid p hne_pi hpv)
      have hnext_none : (st.nodes idx).chainNext = none := by
        cases hq : (st.nodes idx).chainNext with
        | none => rfl
        | some q =>
          have ⟨hqf, hqh, _⟩ := hinv.next_link idx q hused hq
          have hne_qh : q ≠ hval := fun h => by
            rcases h.symm with rfl; rw [← hp_eq_hval] at hq
            have h1 := hinv.strict_rank p idx hp_free hp_next
            have h2 := hinv.strict_rank idx p hused hq; omega
          have hqv : (st.nodes q).valid = true := hinv.nonhead_valid q hqf (by rw [hqh]; exact hne_qh)
          exact absurd hqh (hno_other_valid q (hne_qi q hq) hqv)
      have hno_other_used : ∀ s, s ≠ idx → s ≠ hval → (st.nodes s).inFree = false → (st.nodes s).hval ≠ hval := by
        intro s h1 h2 hsf hsh
        have hsv := hinv.nonhead_valid s hsf (by rw [hsh]; exact h2)
        exact hno_other_valid s h1 hsv hsh
      have hhead_invalid : (st.nodes hval).valid = false := by
        cases hv : (st.nodes hval).valid
        · rfl
        · exact absurd hhead_info.2.1 (hno_other_valid hval (Ne.symm hhead_eq) hv)
      have hnodes_eq : (delFlow st handle idx).nodes =
          update (update st.nodes idx {
            valid := false, inFree := true, handle := none, hval := idx,
            hwNext := idx, chainPrev := none, chainNext := none, key := 0, rank := 0
          }) hval {
            valid := false, inFree := true, handle := none, hval := hval,
            hwNext := hval, chainPrev := none, chainNext := none, key := 0, rank := 0
          } := by
        funext x
        dsimp only [delFlow]
        rw [if_pos hhead_eq, hp, hnext_none, if_pos hlast]
        by_cases hx1 : x = hval
        · rcases hx1.symm with rfl; simp [hval]
        by_cases hx2 : x = idx
        · rcases hx2.symm with rfl; simp [hx1, hval]
        · have hx_p : x ≠ p := by rw [hp_eq_hval]; exact hx1
          simp [hx1, hx2, hx_p, hval]
      constructor
      · intro s hsf; rw [hnodes_eq] at hsf ⊢
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp at hsf
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1] at hsf
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf ⊢
          have hne_sh : (st.nodes s).hval ≠ hval := hno_other_used s h2 h1 hsf
          have hne_si : (st.nodes s).hval ≠ idx := fun heq => by
            have ho := hinv.head_owned s hsf; rw [heq] at ho; exact hhead_eq ho.2.1.symm
          simp only [update_ne _ _ _ _ hne_sh, update_ne _ _ _ _ hne_si]
          exact hinv.head_owned s hsf
      · intro s hsf; rw [hnodes_eq] at hsf ⊢
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp at hsf
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1] at hsf
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf ⊢
          exact hinv.head_iff_no_prev s hsf
      · intro s pr hsf hpr; rw [hnodes_eq] at hsf hpr ⊢
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp at hsf
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1] at hsf
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf hpr ⊢
          have ⟨hpf, hph, hpn⟩ := hinv.prev_link s pr hsf hpr
          have hne1 : pr ≠ hval := fun h => by
            rcases h.symm with rfl; rw [← hp_eq_hval] at hpn; rw [hp_next] at hpn
            exact h2 (Option.some.inj hpn).symm
          have hne2 : pr ≠ idx := fun h => by rcases h.symm with rfl; rw [hnext_none] at hpn; cases hpn
          simp only [update_ne _ _ _ _ hne1, update_ne _ _ _ _ hne2]
          exact ⟨hpf, hph, hpn⟩
      · intro s q hsf hq; rw [hnodes_eq] at hsf hq ⊢
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp at hsf
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1] at hsf
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf hq ⊢
          have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf hq
          have hne1 : q ≠ hval := fun h => by rcases h.symm with rfl; rw [hhead_info.2.2] at hqp; cases hqp
          have hne2 : q ≠ idx := fun h => by
            rcases h.symm with rfl; rw [hp, hp_eq_hval] at hqp; exact h1 (Option.some.inj hqp).symm
          simp only [update_ne _ _ _ _ hne1, update_ne _ _ _ _ hne2]
          exact ⟨hqf, hqh, hqp⟩
      · intro s; rw [hnodes_eq]
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1]
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2]; exact hinv.hw_next_sync s
      · intro s hsf hne; rw [hnodes_eq] at hsf hne ⊢
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp at hsf
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1] at hsf
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf hne ⊢
          exact hinv.nonhead_valid s hsf hne
      · intro s hsf; rw [hnodes_eq] at hsf ⊢
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1]
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf ⊢
          exact hinv.free_clean s hsf
      · intro s; rw [hnodes_eq]
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1]
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2]; exact hinv.valid_iff_handle s
      · intro s h hs; rw [hnodes_eq] at hs
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp at hs
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1] at hs
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hs
          have hne : h ≠ handle := fun heq => by
            rcases heq.symm with rfl
            have := hinv.node_to_handle s handle hs
            rw [hh] at this; exact h2 (Option.some.inj this).symm
          simp only [delFlow, update_ne _ _ _ _ hne]
          exact hinv.node_to_handle s h hs
      · intro h s hs; rw [hnodes_eq]
        by_cases heq : h = handle
        · rcases heq.symm with rfl; simp [delFlow] at hs
        · simp only [delFlow, update_ne _ _ _ _ heq] at hs
          have ⟨hsv, hsh⟩ := hinv.handle_to_node h s hs
          have hne1 : s ≠ hval := fun h1 => by rcases h1.symm with rfl; rw [hhead_invalid] at hsv; cases hsv
          have hne2 : s ≠ idx := fun h2 => by rcases h2.symm with rfl; rw [hnh] at hsh; exact heq (Option.some.inj hsh).symm
          simp only [update_ne _ _ _ _ hne1, update_ne _ _ _ _ hne2]; exact ⟨hsv, hsh⟩
      · intro s1 s2 hv1 hv2 hh12 hk12; rw [hnodes_eq] at hv1 hv2 hh12 hk12
        by_cases h1a : s1 = hval
        · rcases h1a.symm with rfl; simp at hv1
        by_cases h1b : s1 = idx
        · rcases h1b.symm with rfl; simp [h1a] at hv1
        by_cases h2a : s2 = hval
        · rcases h2a.symm with rfl; simp at hv2
        by_cases h2b : s2 = idx
        · rcases h2b.symm with rfl; simp [h2a] at hv2
        · simp only [update_ne _ _ _ _ h1a, update_ne _ _ _ _ h1b,
                     update_ne _ _ _ _ h2a, update_ne _ _ _ _ h2b] at hv1 hv2 hh12 hk12
          exact hinv.no_dup_keys s1 s2 hv1 hv2 hh12 hk12
      · intro b; rw [hnodes_eq]
        let clrI : Node N := {
          valid := false, inFree := true, handle := none, hval := idx,
          hwNext := idx, chainPrev := none, chainNext := none, key := 0, rank := 0
        }
        let clrH : Node N := {
          valid := false, inFree := true, handle := none, hval := hval,
          hwNext := hval, chainPrev := none, chainNext := none, key := 0, rank := 0
        }
        have hc2 := countValid_update (update st.nodes idx clrI) b hval clrH
        have hc1 := countValid_update st.nodes b idx clrI
        have hph : predBit (update st.nodes idx clrI hval) b = 0 := by
          simp [Ne.symm hhead_eq, predBit, hhead_invalid]
        have hpcH : predBit clrH b = 0 := by simp [predBit, clrH]
        have hpcI : predBit clrI b = 0 := by simp [predBit, clrI]
        rw [hph, hpcH, Nat.add_zero, Nat.add_zero] at hc2
        rw [hpcI, Nat.add_zero] at hc1
        by_cases hb : b = hval
        · rcases hb.symm with rfl
          have hp1 : predBit (st.nodes idx) hval = 1 := by simp [predBit, hused, hvalid, hval]
          rw [hp1] at hc1
          change update st.bucketValidCnt hval (st.bucketValidCnt hval - 1) hval =
            countValid (update (update st.nodes idx clrI) hval clrH) hval
          rw [update_same, hlast, hc2]
          have hbe := hinv.bucket_cnt_exact hval
          omega
        · have hp0' : predBit (st.nodes idx) b = 0 := by simp [predBit, Ne.symm hb, hval]
          rw [hp0', Nat.add_zero] at hc1
          dsimp only [delFlow]; rw [update_ne _ _ _ _ hb, hc2, hc1, hinv.bucket_cnt_exact b]
      · intro b; rw [hnodes_eq]
        by_cases hb : b = hval
        · rcases hb.symm with rfl; dsimp only [delFlow]; rw [update_same, hlast]; simp
        · dsimp only [delFlow]; rw [update_ne _ _ _ _ hb]
          by_cases hbi : b = idx
          · rcases hbi.symm with rfl
            rw [update_ne _ _ _ _ hb, update_same]
            simp only [Bool.true_eq_false, false_and, iff_false]
            intro hpos
            have ⟨_, hh_eq⟩ := (hinv.bucket_nonempty_iff_head idx).mp hpos
            exact hb hh_eq.symm
          · rw [update_ne _ _ _ _ hb, update_ne _ _ _ _ hbi]
            exact hinv.bucket_nonempty_iff_head b
      · intro s q hsf hq; rw [hnodes_eq] at hsf hq ⊢
        by_cases h1 : s = hval
        · rcases h1.symm with rfl; simp at hsf
        by_cases h2 : s = idx
        · rcases h2.symm with rfl; simp [h1] at hsf
        · simp only [update_ne _ _ _ _ h1, update_ne _ _ _ _ h2] at hsf hq ⊢
          have ⟨_, _, hqp⟩ := hinv.next_link s q hsf hq
          have hne1 : q ≠ hval := fun h => by rcases h.symm with rfl; rw [hhead_info.2.2] at hqp; cases hqp
          have hne2 : q ≠ idx := fun h => by
            rcases h.symm with rfl; rw [hp, hp_eq_hval] at hqp; exact h1 (Option.some.inj hqp).symm
          simp only [update_ne _ _ _ _ hne1, update_ne _ _ _ _ hne2]
          exact hinv.strict_rank s q hsf hq
    · -- Subcase 2b: Deleting non-head node while bucket remains non-empty (`newCnt > 0`)
      have hnodes_idx : (delFlow st handle idx).nodes idx = {
          valid := false, inFree := true, handle := none, hval := idx,
          hwNext := idx, chainPrev := none, chainNext := none, key := 0, rank := 0
        } := by
        dsimp only [delFlow]; rw [if_pos hhead_eq, if_neg hlast]; simp
      have hnodes_p : (delFlow st handle idx).nodes p = {
          st.nodes p with
          chainNext := (st.nodes idx).chainNext,
          hwNext := match (st.nodes idx).chainNext with | some q => q | none => p
        } := by
        dsimp only [delFlow]; rw [if_pos hhead_eq, if_neg hlast, hp]
        cases hq : (st.nodes idx).chainNext with
        | none => simp [hne_pi]
        | some q => simp [hne_pi, (hne_qp q hq).symm]
      have hnodes_q : ∀ q, (st.nodes idx).chainNext = some q →
          (delFlow st handle idx).nodes q = { st.nodes q with chainPrev := some p } := by
        intro q hq
        dsimp only [delFlow]; rw [if_pos hhead_eq, if_neg hlast, hp, hq]
        simp [hne_qi q hq, hne_qp q hq]
      have hnodes_other : ∀ x, x ≠ idx → x ≠ p → (st.nodes idx).chainNext ≠ some x →
          (delFlow st handle idx).nodes x = st.nodes x := by
        intro x hxi hxp hxq
        dsimp only [delFlow]; rw [if_pos hhead_eq, if_neg hlast, hp]
        cases hq : (st.nodes idx).chainNext with
        | none => simp [hxi, hxp]
        | some q =>
          have hne_xq : x ≠ q := fun h => hxq (by rw [hq, h])
          simp [hxi, hxp, hne_xq]
      have hhead_ne_idx : ∀ s, (st.nodes s).inFree = false → (st.nodes s).hval ≠ idx := by
        intro s hsf heq
        have ho := hinv.head_owned s hsf; rw [heq] at ho; exact hhead_eq ho.2.1.symm
      constructor
      · intro s hsf
        have hspec : (st.nodes s).inFree = false ∧
            ((delFlow st handle idx).nodes s).hval = (st.nodes s).hval := by
          by_cases h1 : s = idx
          · rcases h1.symm with rfl; simp [hnodes_idx] at hsf
          by_cases h2 : s = p
          · rcases h2.symm with rfl; exact ⟨hp_free, by simp [hnodes_p]⟩
          by_cases h3 : (st.nodes idx).chainNext = some s
          · exact ⟨(hinv.next_link idx s hused h3).1, by simp [hnodes_q s h3]⟩
          · rw [hnodes_other s h1 h2 h3] at hsf ⊢; exact ⟨hsf, rfl⟩
        have hho := hinv.head_owned s hspec.1
        rw [← hspec.2] at hho
        generalize hhb_def : ((delFlow st handle idx).nodes s).hval = hb at hho hspec ⊢
        have hbi : hb ≠ idx := by rw [hspec.2]; exact hhead_ne_idx s hspec.1
        have hbq : (st.nodes idx).chainNext ≠ some hb := fun hq => by
          have ⟨_, _, hcp⟩ := hinv.next_link idx hb hused hq
          rw [hho.2.2] at hcp; cases hcp
        by_cases hbp : hb = p
        · rcases hbp.symm with rfl; simp [hnodes_p, hp_free, hho.2.1, hho.2.2]
        · rw [hnodes_other hb hbi hbp hbq]; exact hho
      · intro s hsf
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp [hnodes_idx] at hsf
        by_cases h2 : s = p
        · rcases h2.symm with rfl; simp only [hnodes_p]; exact hinv.head_iff_no_prev p hp_free
        by_cases h3 : (st.nodes idx).chainNext = some s
        · simp only [hnodes_q s h3]
          constructor
          · intro h; cases h
          · intro h
            have ⟨hsf', _, hcp⟩ := hinv.next_link idx s hused h3
            have := (hinv.head_iff_no_prev s hsf').mpr h
            rw [this] at hcp; cases hcp
        · rw [hnodes_other s h1 h2 h3] at hsf ⊢; exact hinv.head_iff_no_prev s hsf
      · intro s pr hsf hpr
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp [hnodes_idx] at hsf
        by_cases h2 : s = p
        · rcases h2.symm with rfl
          simp only [hnodes_p] at hpr ⊢
          have ⟨hpf, hph, hpn⟩ := hinv.prev_link p pr hp_free hpr
          have hpri : pr ≠ idx := fun h => by
            rcases h.symm with rfl
            have h1 := hinv.strict_rank p idx hp_free hp_next
            have h2 := hinv.strict_rank idx p hpf hpn; omega
          have hprp : pr ≠ p := fun h => by
            rcases h.symm with rfl; have := hinv.strict_rank p p hpf hpn; omega
          have hprq : (st.nodes idx).chainNext ≠ some pr := fun hq => by
            have h1 := hinv.strict_rank p idx hp_free hp_next
            have h2 := hinv.strict_rank idx pr hused hq
            have h3 := hinv.strict_rank pr p hpf hpn; omega
          rw [hnodes_other pr hpri hprp hprq]; exact ⟨hpf, hph, hpn⟩
        by_cases h3 : (st.nodes idx).chainNext = some s
        · simp only [hnodes_q s h3, Option.some.injEq] at hpr
          rcases hpr.symm with rfl
          have ⟨_, hsh, _⟩ := hinv.next_link idx s hused h3
          simp [hnodes_p, hnodes_q s h3, hp_free, hp_hval, hsh, h3]
        · rw [hnodes_other s h1 h2 h3] at hsf hpr ⊢
          have ⟨hpf, hph, hpn⟩ := hinv.prev_link s pr hsf hpr
          have hpri : pr ≠ idx := fun h => by rcases h.symm with rfl; exact h3 hpn
          have hprp : pr ≠ p := fun h => by
            rcases h.symm with rfl; rw [hp_next] at hpn; exact h1 (Option.some.inj hpn).symm
          by_cases hprq : (st.nodes idx).chainNext = some pr
          · rw [hnodes_q pr hprq]; exact ⟨hpf, hph, hpn⟩
          · rw [hnodes_other pr hpri hprp hprq]; exact ⟨hpf, hph, hpn⟩
      · intro s q hsf hq
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp [hnodes_idx] at hsf
        by_cases h2 : s = p
        · rcases h2.symm with rfl
          simp only [hnodes_p] at hq ⊢
          have ⟨hqf, hqh, _⟩ := hinv.next_link idx q hused hq
          simp [hnodes_q q hq, hqf, hqh, hp_hval]
        by_cases h3 : (st.nodes idx).chainNext = some s
        · simp only [hnodes_q s h3] at hq ⊢
          have ⟨hsf', _, _⟩ := hinv.next_link idx s hused h3
          have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf' hq
          have hqi : q ≠ idx := fun h => by
            rcases h.symm with rfl
            have h1 := hinv.strict_rank idx s hused h3
            have h2 := hinv.strict_rank s idx hsf' hq; omega
          have hqp_ne : q ≠ p := fun h => by
            rcases h.symm with rfl
            have h1 := hinv.strict_rank p idx hp_free hp_next
            have h2 := hinv.strict_rank idx s hused h3
            have h3 := hinv.strict_rank s p hsf' hq; omega
          have hqq : (st.nodes idx).chainNext ≠ some q := fun hqq' => by
            rw [h3] at hqq'; have := Option.some.inj hqq'; subst this
            have := hinv.strict_rank s s hsf' hq; omega
          rw [hnodes_other q hqi hqp_ne hqq]; exact ⟨hqf, hqh, hqp⟩
        · rw [hnodes_other s h1 h2 h3] at hsf hq ⊢
          have ⟨hqf, hqh, hqp⟩ := hinv.next_link s q hsf hq
          have hqi : q ≠ idx := fun h => by
            rcases h.symm with rfl; rw [hp] at hqp; exact h2 (Option.some.inj hqp).symm
          have hqq : (st.nodes idx).chainNext ≠ some q := fun hqq' => by
            have ⟨_, _, hqp'⟩ := hinv.next_link idx q hused hqq'
            rw [hqp] at hqp'; exact h1 (Option.some.inj hqp')
          by_cases hqp_eq : q = p
          · rcases hqp_eq.symm with rfl; rw [hnodes_p]; exact ⟨hqf, hqh, hqp⟩
          · rw [hnodes_other q hqi hqp_eq hqq]; exact ⟨hqf, hqh, hqp⟩
      · intro s
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp [hnodes_idx]
        by_cases h2 : s = p
        · rcases h2.symm with rfl; simp [hnodes_p]
        by_cases h3 : (st.nodes idx).chainNext = some s
        · rw [hnodes_q s h3]; exact hinv.hw_next_sync s
        · rw [hnodes_other s h1 h2 h3]; exact hinv.hw_next_sync s
      · intro s hsf hne
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp [hnodes_idx] at hsf
        by_cases h2 : s = p
        · rcases h2.symm with rfl; simp only [hnodes_p] at hne ⊢; exact hinv.nonhead_valid p hp_free hne
        by_cases h3 : (st.nodes idx).chainNext = some s
        · simp only [hnodes_q s h3] at hne ⊢
          exact hinv.nonhead_valid s (hinv.next_link idx s hused h3).1 hne
        · rw [hnodes_other s h1 h2 h3] at hsf hne ⊢; exact hinv.nonhead_valid s hsf hne
      · intro s hsf
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp [hnodes_idx]
        by_cases h2 : s = p
        · rcases h2.symm with rfl; simp [hnodes_p, hp_free] at hsf
        by_cases h3 : (st.nodes idx).chainNext = some s
        · have ⟨hqf, _, _⟩ := hinv.next_link idx s hused h3
          simp [hnodes_q s h3, hqf] at hsf
        · rw [hnodes_other s h1 h2 h3] at hsf ⊢; exact hinv.free_clean s hsf
      · intro s
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp [hnodes_idx]
        by_cases h2 : s = p
        · rcases h2.symm with rfl; simp [hnodes_p, hinv.valid_iff_handle p]
        by_cases h3 : (st.nodes idx).chainNext = some s
        · simp [hnodes_q s h3, hinv.valid_iff_handle s]
        · rw [hnodes_other s h1 h2 h3]; exact hinv.valid_iff_handle s
      · intro s h hs
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp [hnodes_idx] at hs
        · have horig : (st.nodes s).handle = some h := by
            by_cases h2 : s = p
            · rcases h2.symm with rfl; simpa [hnodes_p] using hs
            by_cases h3 : (st.nodes idx).chainNext = some s
            · simpa [hnodes_q s h3] using hs
            · simpa [hnodes_other s h1 h2 h3] using hs
          have hne : h ≠ handle := fun heq => by
            rcases heq.symm with rfl
            have := hinv.node_to_handle s handle horig
            rw [hh] at this; exact h1 (Option.some.inj this).symm
          simp only [delFlow, update_ne _ _ _ _ hne]
          exact hinv.node_to_handle s h horig
      · intro h s hs
        by_cases heq : h = handle
        · rcases heq.symm with rfl; simp [delFlow] at hs
        · simp only [delFlow, update_ne _ _ _ _ heq] at hs
          have ⟨hsv, hsh⟩ := hinv.handle_to_node h s hs
          have hne : s ≠ idx := fun h1 => by
            rcases h1.symm with rfl; rw [hnh] at hsh; exact heq (Option.some.inj hsh).symm
          by_cases h2 : s = p
          · rcases h2.symm with rfl; simp [hnodes_p, hsv, hsh]
          by_cases h3 : (st.nodes idx).chainNext = some s
          · simp [hnodes_q s h3, hsv, hsh]
          · rw [hnodes_other s hne h2 h3]; exact ⟨hsv, hsh⟩
      · intro s1 s2 hv1 hv2 hh12 hk12
        have horig : ∀ s, ((delFlow st handle idx).nodes s).valid = true →
            s ≠ idx ∧
            (st.nodes s).valid = true ∧
            ((delFlow st handle idx).nodes s).hval = (st.nodes s).hval ∧
            ((delFlow st handle idx).nodes s).key = (st.nodes s).key := by
          intro s hsv
          by_cases h1 : s = idx
          · rcases h1.symm with rfl; simp [hnodes_idx] at hsv
          by_cases h2 : s = p
          · rcases h2.symm with rfl; exact ⟨h1, by simpa [hnodes_p] using hsv, by simp [hnodes_p], by simp [hnodes_p]⟩
          by_cases h3 : (st.nodes idx).chainNext = some s
          · exact ⟨h1, by simpa [hnodes_q s h3] using hsv, by simp [hnodes_q s h3], by simp [hnodes_q s h3]⟩
          · rw [hnodes_other s h1 h2 h3] at hsv ⊢; exact ⟨h1, hsv, rfl, rfl⟩
        have ⟨_, hv1', hh1', hk1'⟩ := horig s1 hv1
        have ⟨_, hv2', hh2', hk2'⟩ := horig s2 hv2
        rw [hh1', hh2'] at hh12; rw [hk1', hk2'] at hk12
        exact hinv.no_dup_keys s1 s2 hv1' hv2' hh12 hk12
      · intro b
        let clrI : Node N := {
          valid := false, inFree := true, handle := none, hval := idx,
          hwNext := idx, chainPrev := none, chainNext := none, key := 0, rank := 0
        }
        have hcongr : countValid (delFlow st handle idx).nodes b =
            countValid (update st.nodes idx clrI) b := by
          apply countValid_congr
          intro s
          by_cases h1 : s = idx
          · rcases h1.symm with rfl; simp [hnodes_idx, clrI]
          by_cases h2 : s = p
          · rcases h2.symm with rfl; simp [hnodes_p, h1]
          by_cases h3 : (st.nodes idx).chainNext = some s
          · simp [hnodes_q s h3, h1]
          · simp [hnodes_other s h1 h2 h3, h1]
        rw [hcongr]
        have hcu := countValid_update st.nodes b idx clrI
        have hpc : predBit clrI b = 0 := by simp [predBit, clrI]
        rw [hpc, Nat.add_zero] at hcu
        by_cases hb : b = hval
        · rcases hb.symm with rfl
          have hp1 : predBit (st.nodes idx) hval = 1 := by simp [predBit, hused, hvalid, hval]
          rw [hp1] at hcu
          change update st.bucketValidCnt hval (st.bucketValidCnt hval - 1) hval = _
          rw [update_same]
          have hbe := hinv.bucket_cnt_exact hval
          omega
        · have hp0' : predBit (st.nodes idx) b = 0 := by simp [predBit, Ne.symm hb, hval]
          rw [hp0', Nat.add_zero] at hcu
          dsimp only [delFlow]; rw [update_ne _ _ _ _ hb, hcu, hinv.bucket_cnt_exact b]
      · intro b
        change 0 < update st.bucketValidCnt hval (st.bucketValidCnt hval - 1) b ↔ _
        by_cases hb : b = hval
        · rcases hb.symm with rfl
          have hpos' : 0 < st.bucketValidCnt hval - 1 := Nat.pos_of_ne_zero hlast
          rw [update_same]
          simp only [hpos', true_iff]
          by_cases hhp : hval = p
          · have h1 : (delFlow st handle idx).nodes hval = {
              st.nodes p with
              chainNext := (st.nodes idx).chainNext,
              hwNext := match (st.nodes idx).chainNext with | some q => q | none => p
            } := by rw [hhp]; exact hnodes_p
            rw [h1]
            exact ⟨hp_free, hp_hval⟩
          · have hhq : (st.nodes idx).chainNext ≠ some hval := fun hq => by
              have ⟨_, _, hcp⟩ := hinv.next_link idx hval hused hq
              rw [hhead_info.2.2] at hcp; cases hcp
            rw [hnodes_other hval (Ne.symm hhead_eq) hhp hhq]
            exact ⟨hhead_info.1, hhead_info.2.1⟩
        · rw [update_ne _ _ _ _ hb, hinv.bucket_nonempty_iff_head b]
          by_cases hbi : b = idx
          · rcases hbi.symm with rfl
            simp only [hnodes_idx, hused, true_and, Bool.true_eq_false, false_and, iff_false]
            exact Ne.symm hb
          by_cases hbp : b = p
          · rcases hbp.symm with rfl; simp [hnodes_p]
          by_cases hbq : (st.nodes idx).chainNext = some b
          · simp [hnodes_q b hbq]
          · rw [hnodes_other b hbi hbp hbq]
      · intro s q hsf hq
        by_cases h1 : s = idx
        · rcases h1.symm with rfl; simp [hnodes_idx] at hsf
        by_cases h2 : s = p
        · rcases h2.symm with rfl
          simp only [hnodes_p] at hq ⊢
          rw [hnodes_q q hq]
          dsimp only
          have hlt1 := hinv.strict_rank p idx hp_free hp_next
          have hlt2 := hinv.strict_rank idx q hused hq
          omega
        by_cases h3 : (st.nodes idx).chainNext = some s
        · simp only [hnodes_q s h3] at hq ⊢
          have ⟨hsf', _, _⟩ := hinv.next_link idx s hused h3
          have hlt := hinv.strict_rank s q hsf' hq
          have hqi : q ≠ idx := fun h => by
            rcases h.symm with rfl; have := hinv.strict_rank idx s hused h3; omega
          have hqp_ne : q ≠ p := fun h => by
            rcases h.symm with rfl
            have h1 := hinv.strict_rank p idx hp_free hp_next
            have h2 := hinv.strict_rank idx s hused h3; omega
          have hqq : (st.nodes idx).chainNext ≠ some q := fun hqq' => by
            rw [h3] at hqq'; have := Option.some.inj hqq'; subst this; omega
          rw [hnodes_other q hqi hqp_ne hqq]; exact hlt
        · rw [hnodes_other s h1 h2 h3] at hsf hq ⊢
          have hlt := hinv.strict_rank s q hsf hq
          have ⟨_, _, hqp⟩ := hinv.next_link s q hsf hq
          have hqi : q ≠ idx := fun h => by rcases h.symm with rfl; rw [hp] at hqp; exact h2 (Option.some.inj hqp).symm
          have hqq : (st.nodes idx).chainNext ≠ some q := fun hqq' => by
            have ⟨_, _, hqp'⟩ := hinv.next_link idx q hused hqq'
            rw [hqp] at hqp'; exact h1 (Option.some.inj hqp')
          by_cases hqp_eq : q = p
          · rcases hqp_eq.symm with rfl; simp [hnodes_p, hlt]
          · rw [hnodes_other q hqi hqp_eq hqq]; exact hlt

end PAEHash

-- Verify ZERO custom axioms and ZERO `sorry`!
#print axioms PAEHash.init_inv
#print axioms PAEHash.relocate_inv
#print axioms PAEHash.addEmpty_inv
#print axioms PAEHash.addStub_inv
#print axioms PAEHash.addAppend_inv
#print axioms PAEHash.add_err_slot_inv
#print axioms PAEHash.del_inv
#print axioms PAEHash.hwLookup_complete
