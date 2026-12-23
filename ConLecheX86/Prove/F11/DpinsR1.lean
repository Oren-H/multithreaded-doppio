import ConLecheX86.Prove.F11.DpinsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R1

omit [XHost] in
theorem dropL {P Q : SepProp} : P ∗ Q ⊢ Q ∗ anyHeap := by
  rw [sepConj_comm]; exact sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem dropR {P Q : SepProp} : P ∗ Q ⊢ P ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem tr {P Q X : SepProp} (h1 : P ⊢ Q ∗ anyHeap) (h2 : Q ⊢ X ∗ anyHeap) : P ⊢ X ∗ anyHeap := by
  refine entails_trans h1 (entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem ro_pair {P X1 X2 : SepProp} (hP : ROPlain P) (h1 : P ⊢ X1 ∗ anyHeap) (h2 : P ⊢ X2 ∗ anyHeap) :
    P ⊢ (X1 ∗ X2) ∗ anyHeap := by
  refine entails_trans (Lend.dup hP) (entails_trans (sepConj_mono h1 h2) ?_)
  rw [sepConj_assoc X1 anyHeap (X2 ∗ anyHeap), sepConj_left_comm anyHeap X2 anyHeap,
    ← sepConj_assoc X1 X2 (anyHeap ∗ anyHeap)]
  exact sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem sat_pure_front {φ : Prop} {X : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ X) : φ ∧ m ⊨ X := by
  obtain ⟨h, hh, hm⟩ := h
  rw [pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hm⟩

omit [XHost] in
theorem shuffle {α : Type} {A S M : SepProp} {Φ : α → Prop} {L : α → SepProp} :
    (A ∗ ((∃∗ v, ⌜Φ v⌝ ∗ L v) ∗ S)) ∗ M ⊢ ∃∗ v, ⌜Φ v⌝ ∗ ((A ∗ (L v ∗ S)) ∗ M) := by
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun v => Entails.sepExists_right v ?_
  rw [sepConj_assoc (⌜Φ v⌝) (L v) S, sepConj_pure_left_comm A, sepConj_assoc (⌜Φ v⌝)]
  exact fun _ h => h

theorem wc_rs (a : PinsA) (w : W) : W.cells a w ⊢ (shRecs a.hdr ↦₆₄ᵣ* w.rw) ∗ anyHeap := by
  unfold W.cells; exact tr dropL (tr dropL (tr dropL (tr dropR dropR)))

theorem wc_rsLps (a : PinsA) (w : W) : W.cells a w ⊢ rsLpsRO w.rw a.p.recs ∗ anyHeap := by
  unfold W.cells; exact tr dropL (tr dropL (tr dropL (tr dropR dropL)))

theorem wc_shl (a : PinsA) (w : W) :
    W.cells a w ⊢ (shLps a.hdr ↦₃₂ᵣ* (BitVec.ofNat 32 a.p.lps.length :: w.vl)) ∗ anyHeap := by
  unfold W.cells; exact tr dropL (tr dropL (tr dropL (tr dropL dropR)))

omit [XHost] in
theorem absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem front {A Q : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ Q) : m ⊨ anyHeap ∗ Q :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem sw_ofNat {n m : Nat} (h : m = n) (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 m := by
  subst h; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem and1_zero {x : BitVec 32} (h : x &&& 1#32 = 0#32) : x.getLsbD 0 = false := by
  have := congrArg (fun y => y.getLsbD 0) h
  simpa using this

omit [XHost] in
theorem and1_ne {x : BitVec 32} (h : (x &&& 1#32 == 0#32) = false) : x.getLsbD 0 = true := by
  cases hx : x.getLsbD 0
  · exfalso
    have : x &&& 1#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hj0 : j = 0
      · subst hj0; simp only [BitVec.getLsbD_one, Bool.and_true, decide_true]; first | exact hx | (simp at hx ⊢; exact hx)
      · simp [BitVec.getLsbD_one, hj0]
    simp [this] at h
  · rfl

omit [XHost] in
theorem dec32 {x : BitVec 64} {n : Nat} (h : x.toNat = n) (h0 : 0 < n) (h1 : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 x - 1#32)).toNat = n - 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, h]
  omega

end R1

end ConLecheX86.Prove.F11.Pins
