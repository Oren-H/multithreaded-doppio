import ConLecheX86Text.Version30
import ConLecheX86.Hand.Own.WeakLemmas
import ConLecheX86.Hand.Own.PinCells

open Kraken.X64

namespace ConLecheX86.Hand.Own.Top

open ConLecheX86.Check ConLecheX86.Check.V2 ConLecheX86.Hand.Own.Claim ConLecheX86.Hand.Own.Weak
open ConLecheX86.Hand.Own.WeakLemmas ConLecheX86.Hand.Own.PinCells

/-- **The two-call form with the claim `ClaimOwn` at the call predicate `CallInE`.** -/
def TwoStepOwnOf (code ro : Program) : Prop :=
  TwoStepOwnW @CallInE code ro

def TwoStepF2Own : Prop :=
  TwoStepOwnOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata

/-- The two-call form with `ClaimOwn` from the closed text, its two labels and the "eventually" clauses. -/
theorem twoStepOwn_of_G {code ro : Program} (hC : V2.ClosedText code ro)
    (hp : PARSE_ENTRY ∈ Kraken.Program.labels code) (hf : FOLD_ENTRY ∈ Kraken.Program.labels code)
    (h : TwoStepGWIn @CallInE ClaimOwn code ro) : TwoStepOwnOf code ro :=
  twoStepOwnW_of_G hC hp hf h

end ConLecheX86.Hand.Own.Top
