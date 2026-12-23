module

public import ConLecheX86.Check.TwoStepStatement
public import ConLecheX86.Isa.Statement2Bridge

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Check.Strong

/-- Acceptance at con-leche's own prelude and pin list is acceptance at some prelude and some pin list. -/
theorem claimSome_of_claimAcc {a : CallArgs} {c : BitVec 64} (h : ClaimAcc a c) : ClaimSome a c :=
  fun hc => pureAcceptsOwn_pureAccepts (h hc)

/-- A weaker claim gives a weaker two-step form (the same `P` at every placement). -/
theorem twoStepStatementWith_mono {C D : CallArgs → BitVec 64 → Prop} (hCD : ∀ a c, C a c → D a c)
    {code ro : Program} (h : TwoStepStatementWith C code ro) : TwoStepStatementWith D code ro := by
  obtain ⟨hcl, hp, hf, hG, hF⟩ := h
  refine ⟨hcl, hp, hf, fun h64 => ?_, fun h64 => ?_⟩
  · intro _ k0 k1 hc0 hc1
    obtain ⟨P, hpar, hfold⟩ := hG h64 k0 k1 hc0 hc1
    refine ⟨P, hpar, ?_⟩
    intro a w R ra t hP hw hcall hin hap
    exact V2.eventually_post_mono
      (fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hCD _ _ hs.2.2.2.2⟩)
      (hfold a w R ra t hP hw hcall hin hap)
  · intro _ k0 k1 hc0 hc1
    obtain ⟨P, hpar, hfold⟩ := hF h64 k0 k1 hc0 hc1
    refine ⟨P, hpar, ?_⟩
    intro a w R ra t hP hw hcall hin hap hout
    exact V2.firstReach_post_mono
      (fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hCD _ _ hs.2.2.2.2⟩)
      (hfold a w R ra t hP hw hcall hin hap hout)

/-- **The statement at con-leche's own prelude and pin list implies the statement at some prelude and some pin
list.** -/
theorem twoStepSomeStatementOf_of_statement {code ro : Program} (h : TwoStepStatementOf code ro) :
    TwoStepSomeStatementOf code ro :=
  twoStepStatementWith_mono (fun _ _ => claimSome_of_claimAcc) h

end ConLecheX86.Check.Strong
