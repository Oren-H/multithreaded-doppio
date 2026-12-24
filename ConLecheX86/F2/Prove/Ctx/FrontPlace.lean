import ConLecheX86.F2.Prove.Ctx.CtxRel
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.Tag2
import X86WP.Policy

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Ctx

structure FvOK (st : Store) (fv : List (BitVec 32)) : Prop where
  len : fv.length = 1024
  node : ∀ j, fv.getD j 0#32 ≠ 0#32 → ∃ i T, st.viewE? (fv.getD j 0#32).toNat = some (.fvar i T)

theorem FvOK.zero (st : Store) : FvOK st (List.replicate 1024 0#32) := by
  refine ⟨List.length_replicate, fun j hj => absurd ?_ hj⟩
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge j 1024 with h | h
  · rw [List.getElem?_replicate_of_lt h]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_replicate]; exact h)]; rfl

theorem FvOK.mono {st st' : Store} {fv : List (BitVec 32)} (h : FvOK st fv) (hn : ∀ v w, st.viewE? v = some w → st'.viewE? v = some w) : FvOK st' fv :=
  ⟨h.len, fun j hj => let ⟨i, T, hw⟩ := h.node j hj; ⟨i, T, hn _ _ hw⟩⟩

/-- The store grows. -/
theorem FvOK.ext {st st' : Store} {fv : List (BitVec 32)} (h : FvOK st fv) (hx : Ext st st') : FvOK st' fv := h.mono fun _ _ hv => hx.viewE? hv

theorem FvOK.set {st : Store} {fv : List (BitVec 32)} (h : FvOK st fv) (j : Nat) {v : BitVec 32} {n T : Nat} (hv : st.viewE? v.toNat = some (.fvar n T)) : FvOK st (fv.set j v) := by
  refine ⟨by rw [List.length_set]; exact h.len, fun i hi => ?_⟩
  have e : (fv.set j v).getD i 0#32 = if j = i ∧ j < fv.length then v else fv.getD i 0#32 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h1 : j = i
    · subst h1
      by_cases h2 : j < fv.length
      · simp [h2]
      · simp [h2]
    · simp [h1]
  rw [e] at hi ⊢
  split at hi
  · rename_i hc; rw [ite_eq_left hc]; exact ⟨n, T, hv⟩
  · rename_i hc; rw [ite_eq_right hc]; exact h.node i hi

theorem FvOK.find {st : Store} {us : List (BitVec 32)} {fv : List (BitVec 32)} (h : FvOK st fv) (har : ArenaOK2 st us) (hwf : st.WF) {j n T : Nat} (hn : n < 2 ^ 32) (hT : T < 2 ^ 32)
    (ht : (us.getD (fv.getD j 0#32).toNat 0).toNat % 256 = 2) (hk : u64At us ((fv.getD j 0#32).toNat + 2) = pack n T) : st.viewE? (fv.getD j 0#32).toNat = some (.fvar n T) := by
  by_cases h0 : fv.getD j 0#32 = 0#32
  · rw [h0] at ht
    rw [show (0#32 : BitVec 32).toNat = 0 from rfl, har.unit0] at ht
    exact absurd ht (by decide)
  · obtain ⟨i, T', hw⟩ := h.node j h0
    obtain ⟨ent, he, hnode⟩ := ConLecheX86.Prove.F11.entry_of_viewE hw
    have hf := ConLecheX86.F2.Prove.F11.viewE_fields har hw
    have hent : st.nodes[(fv.getD j 0#32).toNat]? = some ent := he
    have hi : i < 2 ^ 32 := by have := hwf.fits _ _ hent; rw [hnode] at this; simpa [Node.fits] using this
    have hT' : T' < 2 ^ 32 := by
      have h1 := hwf.kids_lt (ConLecheX86.Link.node?_of_viewE hw) T' (by simp [Node.kids])
      exact Nat.lt_trans h1 (fv.getD j 0#32).isLt
    have e : pack i T' = pack n T := hf.symm.trans hk
    obtain ⟨e1, e2⟩ := pack_inj hi hT' hn hT e
    rw [hw, e1, e2]

def FvCells (S : BitVec 64) (fv : List (BitVec 32)) : SepProp := X86WP.Heap.pointsToWords32 (S + 2637824#64) fv

def pairs : List (BitVec 32) → List (BitVec 64)
  | a :: b :: l => (b ++ a) :: pairs l
  | _ => []

theorem pairs_length : ∀ l : List (BitVec 32), (pairs l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [pairs]
  | a :: b :: l => by simp only [pairs, List.length_cons, pairs_length l]; lia

theorem words32_pairs : ∀ (a : BitVec 64) (l : List (BitVec 32)), l.length % 2 = 0 → X86WP.Heap.pointsToWords32 a l = (a ↦₆₄* pairs l)
  | _, [], _ => rfl
  | _, [_], h => absurd h (by simp)
  | a, x :: y :: l, h => by
    have e1 : (y ++ x).extractLsb' 0 32 = x := by
      ext i hi; simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, ↓reduceIte, BitVec.getLsbD_eq_getElem]
    have e2 : (y ++ x).extractLsb' 32 32 = y := by
      ext i hi; simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, show ¬ 32 + i < 32 by lia, ↓reduceIte, Nat.add_sub_cancel_left, BitVec.getLsbD_eq_getElem hi]
    have ih := words32_pairs (a + 4#64 + 4#64) l (by simp only [List.length_cons] at h; lia)
    show ((a ↦₃₂ x) ∗ ((a + 4#64) ↦₃₂ y) ∗ X86WP.Heap.pointsToWords32 (a + 4#64 + 4#64) l) = ((a ↦₆₄ (y ++ x)) ∗ ((a + 8#64) ↦₆₄* pairs l))
    rw [ih, pointsTo64_halves, e1, e2, SepProp.sepConj_assoc, show a + 4#64 + 4#64 = a + 8#64 by rw [BitVec.add_assoc]; rfl]

theorem FvCells_pairs {S : BitVec 64} {fv : List (BitVec 32)} (h : fv.length = 1024) : FvCells S fv = ((S + 2637824#64) ↦₆₄* pairs fv) := words32_pairs _ _ (by rw [h])

theorem pairs_zero : ∀ n : Nat, pairs (List.replicate (2 * n) 0#32) = List.replicate n 0#64
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by lia, List.replicate_succ, List.replicate_succ, List.replicate_succ, pairs, pairs_zero n]
    rfl

theorem FvCells_zero (S : BitVec 64) : FvCells S (List.replicate 1024 0#32) = ((S + 2637824#64) ↦₆₄* List.replicate 512 0#64) := by
  rw [FvCells_pairs List.length_replicate]; exact congrArg _ (pairs_zero 512)

def FvAcc [X86WP.XHost] (S : BitVec 64) : Prop := X86WP.WrOK (S + 2637824#64) 4096

end ConLecheX86.F2.Prove.Ctx
