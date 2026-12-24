import ConLecheX86.Prove.Nat.LimbHelp

open Kraken.X64

open X86WP.Heap X86WP.Mech
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.Nat

open ConLecheX86.Prove.Nat

/-- What the caller reads after `nat_sqr`: NOFIT exactly when the buffer has fewer than `2 n` words; else `out[0, r)`,
`r ≤ 2 n`, reads as the square of `a`, canonical for a canonical `a`, and only `out[0, 2 n)` is written. -/
def SqrResult (x : SqArgs) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.o.length ∧
  if x.o.length < 2 * x.a.length then r = NOFIT ∧ o' = x.o
  else r.toNat ≤ 2 * x.a.length ∧
    natOfWords (o'.take r.toNat) = natOfWords x.a ^ 2 ∧
    o'.drop (2 * x.a.length) = x.o.drop (2 * x.a.length) ∧
    (Canonical x.a → Canonical (o'.take r.toNat))

/-- What `nat_sqr` answers is what `nat_mul` answers for the two equal factors. -/
theorem sqrResult_iff (x : SqArgs) (r : BitVec 64) (o' : List (BitVec 64)) :
    SqrResult x r o' ↔ MulResult x.mul r o' := by
  change SqrResult x r o' ↔ (o'.length = x.o.length ∧
    if x.o.length < x.a.length + x.a.length then r = NOFIT ∧ o' = x.o
    else r.toNat ≤ x.a.length + x.a.length ∧
      natOfWords (o'.take r.toNat) = natOfWords x.a * natOfWords x.a ∧
      o'.drop (x.a.length + x.a.length) = x.o.drop (x.a.length + x.a.length) ∧
      (Canonical x.a → Canonical x.a → Canonical (o'.take r.toNat)))
  rw [SqrResult, Nat.two_mul, Nat.pow_two]
  refine and_congr_right fun _ => ?_
  by_cases hc : x.o.length < x.a.length + x.a.length
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, fun ha _ => h.2.2.2 ha⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, fun ha => h.2.2.2 ha ha⟩⟩

variable [XHost]

/-- The contract of `nat_sqr`: `a` (`n ≥ 1` words) lent read-only, `out` owned and disjoint from it; no stack word
(`Meets 0`). -/
def natSqrC : Contract SqArgs where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* x.o)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.po ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.o.length ∧
    1 ≤ x.a.length ∧ x.a.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜SqrResult x s.regs.rax.toBitVec o'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o'))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.po (8 * x.o.length)

theorem natSqrC_eq : natSqrC =
    {
      pre := fun x _ =>
        (x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* x.o),
      args := fun x t =>
        t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
          t.regs.rdx.toBitVec = x.po ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.o.length ∧
          1 ≤ x.a.length ∧ x.a.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53,
      post := fun x _ s =>
        ∃∗ o' : List (BitVec 64), ⌜SqrResult x s.regs.rax.toBitVec o'⌝ ∗
          ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o')),
      acc := fun x _ =>
        X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.po (8 * x.o.length) } := rfl

omit [XHost] in
/-- What the caller keeps of the kernel's post: the pure fact and the out buffer. -/
theorem keep_last2 (φ : Prop) (A B : SepProp) : ⌜φ⌝ ∗ (A ∗ B) ⊢ (⌜φ⌝ ∗ B) ∗ anyHeap := by
  rw [SepProp.sepConj_comm A B, ← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_right (SepProp.entails_anyHeap _)

/-- `nat_sqr` with its number owned by the caller. -/
def natSqrOwnC : Contract SqArgs :=
  lendC natSqrC (fun x _ => x.pa ↦₆₄* x.a) (fun x _ => x.po ↦₆₄* x.o)
    (fun x _ s => ∃∗ o' : List (BitVec 64), ⌜SqrResult x s.regs.rax.toBitVec o'⌝ ∗ (x.po ↦₆₄* o'))

theorem natSqrOwn_meets {d : Nat} {e : Int64} (h : natSqrC.Meets d e) : natSqrOwnC.Meets d e := by
  refine meets_lend h _ (fun x _ => x.pa ↦₆₄ᵣ* x.a) _ _ (fun x _ => Lends.pointsToWords64 _ _)
    (fun x _ => by simp only [natSqrC]; exact SepProp.entails_refl _)
    (fun x _ s => ?_) (fun x _ s => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.pointsToWords64 _ _))
  simp only [natSqrC]
  refine Lend.post_sepExists fun o' => ?_
  exact keep_last2 _ _ _

end ConLecheX86.F2.Prove.Nat
