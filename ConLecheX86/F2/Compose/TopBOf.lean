import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.F2.Compose.ClosedF2
import ConLecheX86.F2.Check.TwoStepLemmas
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.Hand.Own.Top
import ConLecheX86.Hand.Own.Weak
import ConLecheX86.Hand.Own.PinCells
import ConLecheX86.F2.Compose.SketchBText

open Kraken.X64

namespace ConLecheX86.F2.Compose.TopB

open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.F2.Compose.B (C R)

set_option maxRecDepth 100000 in
theorem parse_entry_mem :
    ConLecheX86.Check.V2.PARSE_ENTRY ∈ Kraken.Program.labels ConLecheX86.Text.Version29.code := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fold_entry_mem :
    ConLecheX86.Check.V2.FOLD_ENTRY ∈ Kraken.Program.labels ConLecheX86.Text.Version29.code := by
  decide +kernel

theorem twoStepF2_of_links
    (P : ∀ [Host], Nat → Nat → CallArgs → List (BitVec 8) → Prop)
    (hParse : ∀ [Host] (k0 k1 : Nat), Code C k0 → Code R k1 →
      ConLecheX86.Hand.Own.Weak.ParseStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE (ConLecheX86.Hand.Own.Weak.ParseConclIn (P k0 k1) C R) C R k0 k1)
    (hFold : ∀ [Host] (k0 k1 : Nat), Code C k0 → Code R k1 →
      ConLecheX86.Hand.Own.Weak.FoldStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE (P k0 k1) (ConLecheX86.Hand.Own.Weak.FoldConclIn ConLecheX86.Hand.Own.Claim.ClaimOwn C R)
        C R k0 k1) :
    ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  ConLecheX86.Hand.Own.Top.twoStepOwn_of_G ConLecheX86.F2.Compose.f2_closed
    parse_entry_mem fold_entry_mem
    (fun _ _ k0 k1 hc hr => ⟨P k0 k1, hParse k0 k1 hc hr, hFold k0 k1 hc hr⟩)

end ConLecheX86.F2.Compose.TopB
