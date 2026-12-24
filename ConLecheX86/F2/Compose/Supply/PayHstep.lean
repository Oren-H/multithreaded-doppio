import ConLecheX86Text.Version30
import ConLecheX86.Carry.Tie
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.Values.EntryTen
import ConLecheX86.F2.Compose.Supply.CallsXFacts
import ConLecheX86.F2.Compose.Supply.CallsXFamC16
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Compose.Supply.CallsXFactsText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model (DeclH Lim2)
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.Prove.F9.Decl (basisC)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St St.rs fvW RecLiveW IfaceWholeLaws IfaceWholeLawsR)

namespace ConLecheX86.F2.Compose.Supply.PayHstep

theorem facts_at_call_closed :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
      ConLecheX86.Text.F2.fn.env_facts_ok <:+: ConLecheX86.Text.Version30.code → ∀ a : CallArgs,
      (ConLecheX86.Prove.F9.Decl.factsC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
        (Kraken.Labels.label! "env_facts_ok") := by
  intro _ _ hfacts a
  exact ConLecheX86.F2.Compose.Supply.CallsXFacts.facts_at_call (ro := ConLecheX86.Text.Version30.rodata) hfacts a

end ConLecheX86.F2.Compose.Supply.PayHstep

/-! ## Axioms, read on this commit -/
