module

public import ConLecheX86.Hand.Own.Weak
public import ConLecheX86.F2.Check.TwoStepLemmas

@[expose] public section

namespace ConLecheX86.Hand.Own.WeakLemmas

open ConLecheX86.Check ConLecheX86.Check.V2 ConLecheX86.Check.V2.FirstReturn ConLecheX86.Check.V2.TwoStepLemmas
open ConLecheX86.Hand.Own.Claim ConLecheX86.Hand.Own.Weak
open X86WP.Heap

section Placed

variable [Host]

/-- **Step one's first-return form from its "eventually" form, at the same `Q`.** -/
theorem parseFirst_of_parseW {CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop} {Q : CallArgs → List (BitVec 8) → Prop}
    {code ro : Program} {k0 k1 : Nat}
    (h : ParseStepAtW CI (ParseConcl Q code ro) code ro k0 k1) :
    ParseStepAtW CI (ParseConclFirst Q code ro) code ro k0 k1 := by
  intro a R ra t hCall hIn hAp hOut
  exact firstReach_of_eventually returnedParse_backAt hOut (h a R ra t hCall hIn hAp)

/-- **Step two's first-return form from its "eventually" form, at the same `Q`.** -/
theorem foldFirst_of_foldW {CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop} {Claim : CallArgs → BitVec 64 → Prop}
    {Q : CallArgs → List (BitVec 8) → Prop} {code ro : Program} {k0 k1 : Nat}
    (h : FoldStepAtW CI Q (FoldConcl Claim code ro) code ro k0 k1) :
    FoldStepAtW CI Q (FoldConclFirst Claim code ro) code ro k0 k1 := by
  intro a w R ra t hP hw hCall hIn hAp hOut
  exact firstReach_of_eventually_fold returnedFold_backAt hOut (h a w R ra t hP hw hCall hIn hAp)

end Placed

/-- **The first-return form of the two steps from the "eventually" form** (same `Q`, every text). -/
theorem twoStepGFirstW_of_GW {CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop} {Claim : CallArgs → BitVec 64 → Prop}
    {code ro : Program} (h : TwoStepGW CI Claim code ro) : TwoStepGFirstW CI Claim code ro := by
  intro h64 _ k0 k1 hc0 hc1
  obtain ⟨Q, h1, h2⟩ := h h64 k0 k1 hc0 hc1
  exact ⟨Q, parseFirst_of_parseW h1, foldFirst_of_foldW h2⟩

/-- **The two-call form with `ClaimOwn` from its "eventually" clauses.** -/
theorem twoStepOwnW_of_G {CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop} {code ro : Program} (hC : V2.ClosedText code ro)
    (hp : PARSE_ENTRY ∈ Kraken.Program.labels code) (hf : FOLD_ENTRY ∈ Kraken.Program.labels code)
    (h : TwoStepGW CI ClaimOwn code ro) : TwoStepOwnW CI code ro :=
  ⟨hC, hp, hf, h, twoStepGFirstW_of_GW h⟩

end ConLecheX86.Hand.Own.WeakLemmas
