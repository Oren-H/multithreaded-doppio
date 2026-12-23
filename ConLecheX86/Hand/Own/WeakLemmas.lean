module

public import ConLecheX86.Hand.Own.Weak
public import ConLecheX86.F2.Check.TwoStepLemmas

open Kraken.X64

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
    (h : ParseStepAtW CI (ParseConclIn Q code ro) code ro k0 k1) :
    ParseStepAtW CI (ParseConclFirst Q code ro) code ro k0 k1 := by
  intro a R ra t hCall hIn hAp hOut
  exact firstReach_of_stepIn returnedParse_backAt (fun _ hs => hs.1) hOut (h a R ra t hCall hIn hAp)

/-- **Step two's first-return form from its "eventually" form, at the same `Q`.** -/
theorem foldFirst_of_foldW {CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop} {Claim : CallArgs → BitVec 64 → Prop}
    {Q : CallArgs → List (BitVec 8) → Prop} {code ro : Program} {k0 k1 : Nat}
    (h : FoldStepAtW CI Q (FoldConclIn Claim code ro) code ro k0 k1) :
    FoldStepAtW CI Q (FoldConclFirst Claim code ro) code ro k0 k1 := by
  intro a w R ra t hP hw hCall hIn hAp hOut
  exact firstReach_of_stepIn returnedFold_backAt (fun _ hs => hs.1) hOut (h a w R ra t hP hw hCall hIn hAp)

end Placed

/-- **The first-return form of the two steps from the "eventually" form** (same `Q`, every text). -/
theorem twoStepGFirstW_of_GW {CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop} {Claim : CallArgs → BitVec 64 → Prop}
    {code ro : Program} (h : TwoStepGWIn CI Claim code ro) : TwoStepGFirstW CI Claim code ro := by
  intro h64 _ k0 k1 hc0 hc1
  obtain ⟨Q, h1, h2⟩ := h h64 k0 k1 hc0 hc1
  exact ⟨Q, parseFirst_of_parseW h1, foldFirst_of_foldW h2⟩

/-- The "eventually" form from the one with every step in the text. -/
theorem twoStepGW_of_In {CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop} {Claim : CallArgs → BitVec 64 → Prop}
    {code ro : Program} (h : TwoStepGWIn CI Claim code ro) : TwoStepGW CI Claim code ro := by
  intro h64 _ k0 k1 hc0 hc1
  obtain ⟨Q, h1, h2⟩ := h h64 k0 k1 hc0 hc1
  exact ⟨Q, fun a R ra t hc hi ha => eventually_of_stepIn (h1 a R ra t hc hi ha),
    fun a w R ra t hP hw hc hi ha => eventually_of_stepIn (h2 a w R ra t hP hw hc hi ha)⟩

/-- **The two-call form with `ClaimOwn` from its "eventually" clauses.** -/
theorem twoStepOwnW_of_G {CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop} {code ro : Program} (hC : V2.ClosedText code ro)
    (hp : PARSE_ENTRY ∈ Kraken.Program.labels code) (hf : FOLD_ENTRY ∈ Kraken.Program.labels code)
    (h : TwoStepGWIn CI ClaimOwn code ro) : TwoStepOwnW CI code ro :=
  ⟨hC, hp, hf, twoStepGW_of_In h, twoStepGFirstW_of_GW h⟩

end ConLecheX86.Hand.Own.WeakLemmas
