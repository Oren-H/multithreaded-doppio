import ConLecheX86.Prove.F11.NestState
import X86WP.Heap.Lend

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.NestSt

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Nest (KeyRO KChain)

/-! ## The derived `BEq` of `NestKey` -/

/-- Componentwise equality of two keys: what M4b's derived `BEq` asks. -/
def NkEq (a b : NestKey) : Prop := a.cname = b.cname ∧ a.lvls = b.lvls ∧ a.ds = b.ds

/-- **M4b's derived `BEq` on `NestKey`** is componentwise equality. -/
theorem nk_beq_iff (a b : NestKey) : (a == b) = true ↔ NkEq a b := by
  cases a; cases b
  show (instBEqNestKey.beq _ _) = true ↔ _
  simp only [instBEqNestKey.beq, Bool.and_eq_true, beq_iff_eq, NkEq]

theorem nk_beq_false {a b : NestKey} (h : ¬ NkEq a b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd ((nk_beq_iff a b).1 hb) h

theorem nkEq_symm {a b : NestKey} (h : NkEq a b) : NkEq b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-! ## `contains` along the chain -/

/-- One more key that differs from `k`: `k` is still not among the keys before. -/
theorem contains_snoc_false {pre : List NestKey} {k k' : NestKey} (hp : pre.contains k = false)
    (hne : ¬ NkEq k' k) : (pre ++ [k']).contains k = false := by
  rw [List.contains_append, hp, Bool.false_or, List.contains_cons, List.contains_nil, Bool.or_false]
  exact nk_beq_false (fun h => hne (nkEq_symm h))

/-- A key equal to `k` in the chain: `k` is among the keys. -/
theorem contains_mid_true (pre post : List NestKey) {k k' : NestKey} (he : NkEq k' k) :
    (pre ++ k' :: post).contains k = true := by
  rw [List.contains_append, List.contains_cons, (nk_beq_iff k k').2 (nkEq_symm he), Bool.true_or, Bool.or_true]

/-! ## The views are read-only -/

open X86WP.Heap.Lend

variable [XHost]

omit [XHost] in
theorem roPlain_words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih => rw [pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem roPlain_HsRO (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) := by
  unfold HsRO
  exact ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem roPlain_KeyRO (A : BitVec 64) (k : NestKey) : ROPlain (KeyRO A k) := by
  unfold KeyRO
  exact ROPlain.sepExists fun _ =>
    (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_HsRO _ _))

theorem roPlain_KChain : ∀ (h : BitVec 64) (ks : List NestKey), ROPlain (KChain h ks)
  | h, [] => by simp only [KChain]; exact ROPlain.pure _
  | h, _ :: ks => by
    simp only [KChain]
    exact ROPlain.sepExists fun nx => (ROPlain.pure _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
      ((roPlain_KeyRO _ _).sepConj (roPlain_KChain nx ks)))

/-- The chain and the KEY `ib_key_in` reads, held twice: one copy is walked, the other handed back. -/
theorem keyIn_dup (c K : BitVec 64) (ks : List NestKey) (k : NestKey) :
    (KChain c ks ∗ KeyRO K k) ⊢ (KChain c ks ∗ KeyRO K k) ∗ (KChain c ks ∗ KeyRO K k) :=
  Lend.dup ((roPlain_KChain c ks).sepConj (roPlain_KeyRO K k))

end ConLecheX86.Prove.F11.NestSt
