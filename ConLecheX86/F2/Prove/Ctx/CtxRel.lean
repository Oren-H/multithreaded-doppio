import ConLecheX86.M3k.Spec
import X86WP.Core
import X86WP.Heap.Store

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2.Prove.Ctx

/-- Word `k` of the place `p`. -/
def cwd (ws : List (BitVec 32)) (p k : Nat) : Nat := (ws.getD (4 * p + k) 0#32).toNat

/-- The type of the variable at the place `p`; none at an empty place. -/
def tyAt (st : Store) (l : List Handle) (p : Nat) : Option Handle := l[p]?.bind fun v => if v = 0 then none else st.varTy v

/-- How many places below `d` hold a variable of the type `T`: the model's `nameCount` (`tyCount_eq`), said of the entries that are nodes, so that a store that
grows cannot change it. -/
def tyCount (st : Store) (l : List Handle) (d : Nat) (T : Handle) : Nat := (l.take d).countP fun v => decide (v ≠ 0 ∧ st.varTy v = some T)

/-- **The table stands for the names given.** -/
structure CtxTab (st : Store) (opened : List Handle) (lows : List Nat) (top : BitVec 64) (ws : List (BitVec 32)) : Prop where
  len : ws.length = 262144
  top : top.toNat = opened.length
  le : opened.length ≤ 65536
  lowsLen : lows.length = opened.length
  /-- the first word: the node, 0 at an empty place -/
  node : ∀ p v, opened[p]? = some v → cwd ws p 0 = v
  /-- a name's number counts the names of its type below it -/
  name : ∀ p v, opened[p]? = some v → v ≠ 0 → ∃ T, st.viewE? v = some (.fvar (nameBase + tyCount st opened p T) T)
  /-- an empty place is its own first -/
  hole : ∀ p, opened[p]? = some 0 → cwd ws p 1 = p
  /-- the second word: the least place of the type -/
  first : ∀ p T, tyAt st opened p = some T → cwd ws p 1 ≤ p ∧ tyAt st opened (cwd ws p 1) = some T ∧ ∀ q, q < cwd ws p 1 → tyAt st opened q ≠ some T
  /-- the third word at the least place of a type: the last place of that type -/
  last : ∀ p T, tyAt st opened p = some T → cwd ws p 1 = p →
    p ≤ cwd ws p 2 ∧ tyAt st opened (cwd ws p 2) = some T ∧ ∀ q, cwd ws p 2 < q → tyAt st opened q ≠ some T
  /-- the third word at any other place: the place before of that type -/
  prev : ∀ p T, tyAt st opened p = some T → cwd ws p 1 ≠ p →
    cwd ws p 2 < p ∧ tyAt st opened (cwd ws p 2) = some T ∧ ∀ q, cwd ws p 2 < q → q < p → tyAt st opened q ≠ some T
  /-- the fourth word: the least handle of the nest up to here -/
  low : ∀ p v, opened[p]? = some v → v ≠ 0 → lows[p]? = some (cwd ws p 3)
  /-- it is no larger than the name itself -/
  lowLe : ∀ p v, opened[p]? = some v → v ≠ 0 → cwd ws p 3 ≤ v

/-- **A name's node holds its place** in its last unit. -/
def CtxPlaces (opened : List Handle) (us : List (BitVec 32)) : Prop :=
  ∀ p v, opened[p]? = some v → v ≠ 0 → (us.getD (v + 5) 0#32).toNat = p

/-- Nothing is open: whatever the words are. -/
theorem CtxTab.empty (st : Store) {ws : List (BitVec 32)} (h : ws.length = 262144) : CtxTab st [] [] 0#64 ws where
  len := h
  top := rfl
  le := Nat.zero_le _
  lowsLen := rfl
  node := fun p v h => by simp at h
  name := fun p v h => by simp at h
  hole := fun p h => by simp at h
  first := fun p T h => by simp [tyAt] at h
  last := fun p T h => by simp [tyAt] at h
  prev := fun p T h => by simp [tyAt] at h
  low := fun p v h => by simp at h
  lowLe := fun p v h => by simp at h

/-- **Only the nodes of the entries are read**: another store with the same nodes at them. -/
theorem CtxTab.congr {st st' : Store} {l : List Handle} {lows : List Nat} {top : BitVec 64} {ws : List (BitVec 32)}
    (h : CtxTab st l lows top ws) (hn : ∀ v w, v ∈ l → v ≠ 0 → st.viewE? v = some w → st'.viewE? v = some w) : CtxTab st' l lows top ws := by
  have hty : ∀ v, v ∈ l → v ≠ 0 → st'.varTy v = st.varTy v := by
    intro v hv h0
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨T, hT⟩ := h.name p v hp h0
    unfold Store.varTy
    rw [hT, hn v _ hv h0 hT]
  have hat : ∀ p, tyAt st' l p = tyAt st l p := by
    intro p
    unfold tyAt
    cases hp : l[p]? with
    | none => rfl
    | some v =>
      show (if v = 0 then none else st'.varTy v) = if v = 0 then none else st.varTy v
      split
      · rfl
      · rename_i h0
        exact hty v (List.mem_of_getElem? hp) h0
  have hct : ∀ p T, tyCount st' l p T = tyCount st l p T := by
    intro p T
    unfold tyCount
    apply List.countP_congr
    intro v hv
    by_cases h0 : v = 0
    · simp [h0]
    · rw [hty v (List.mem_of_mem_take hv) h0]
  exact
    { len := h.len, top := h.top, le := h.le, lowsLen := h.lowsLen, node := h.node, hole := h.hole, low := h.low, lowLe := h.lowLe
      name := fun p v hp h0 => by
        obtain ⟨T, hT⟩ := h.name p v hp h0
        exact ⟨T, by rw [hct]; exact hn v _ (List.mem_of_getElem? hp) h0 hT⟩
      first := fun p T hp => by simp only [hat] at hp ⊢; exact h.first p T hp
      last := fun p T hp => by simp only [hat] at hp ⊢; exact h.last p T hp
      prev := fun p T hp => by simp only [hat] at hp ⊢; exact h.prev p T hp }

/-- The store grows. -/
theorem CtxTab.ext {st st' : Store} {l : List Handle} {lows : List Nat} {top : BitVec 64} {ws : List (BitVec 32)}
    (h : CtxTab st l lows top ws) (hx : Store.Ext st st') : CtxTab st' l lows top ws :=
  h.congr fun _ _ _ _ hv => hx.viewE? hv

theorem varTy_zero {st : Store} (hwf : st.WF) : st.varTy 0 = none := by
  unfold Store.varTy
  cases h : st.viewE? 0 with
  | none => rfl
  | some w => exact absurd (ConLecheX86.Link.viewE_pos hwf h) (Nat.lt_irrefl 0)

/-- In a well-formed store 0 is no node: the count is the model's. -/
theorem tyCount_eq {st : Store} (hwf : st.WF) (l : List Handle) (d : Nat) (T : Handle) : tyCount st l d T = nameCount st l d T := by
  unfold tyCount nameCount
  apply List.countP_congr
  intro v _
  by_cases h0 : v = 0
  · subst h0; simp [varTy_zero hwf]
  · simp [h0]

/-- The table's cells: the count, the cut's word of `ctx_close`, the words. -/
def CtxCells (S : BitVec 64) (top : BitVec 64) (low : BitVec 32) (ws : List (BitVec 32)) : SepProp :=
  ((S + 3672#64) ↦₆₄ top) ∗ ((S + 3680#64) ↦₃₂ low) ∗ X86WP.Heap.pointsToWords32 (S + 277872640#64) ws

end ConLecheX86.F2.Prove.Ctx
