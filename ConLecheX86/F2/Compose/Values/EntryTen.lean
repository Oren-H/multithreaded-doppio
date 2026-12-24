import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Supply.CallsXFamC16
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.Values.HbasisIMc

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Decl (basisC factsC)

namespace ConLecheX86.F2.Compose.Values

set_option maxRecDepth 100000 in
theorem f2_env_facts_ok_infix :
    ConLecheX86.Text.F2.fn.env_facts_ok <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.env_facts_ok]
  delta ConLecheX86.Text.Version30.code
  infix_tree

/-- The code block of `decl_step`'s theorem is the text's `decl_step`. -/
theorem decl_step_code_eq :
    ConLecheX86.Prove.F9.Decl.Step.code = ConLecheX86.Text.Version30.fn.decl_step := by rfl

set_option maxRecDepth 100000 in
/-- The code block of `decl_step`'s theorem is a part of the text. -/
theorem decl_step_infix :
    ConLecheX86.Prove.F9.Decl.Step.code <:+: ConLecheX86.Text.Version30.code := by
  rw [decl_step_code_eq]
  delta ConLecheX86.Text.Version30.code
  infix_tree

theorem hfacts_IMc
    (facts_at_call : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
      ConLecheX86.Text.F2.fn.env_facts_ok <:+: ConLecheX86.Text.Version30.code → ∀ a : CallArgs,
      (factsC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0 (Kraken.Labels.label! "env_facts_ok")) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
      (factsC (ConLecheX86.F2.Compose.ValueM.IMc a)).Meets 0 (Kraken.Labels.label! "env_facts_ok") := by
  intro a _ _
  exact facts_at_call f2_env_facts_ok_infix a

theorem hstep_IMc
    (basisX_at_family : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k →
      ∀ a, (basisC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0 (Kraken.Labels.label! "basis_names_ok"))
    (facts_at_call : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
      ConLecheX86.Text.F2.fn.env_facts_ok <:+: ConLecheX86.Text.Version30.code → ∀ a : CallArgs,
      (factsC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0 (Kraken.Labels.label! "env_facts_ok"))
    (hgate : ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
      (ConLecheX86.Prove.F9.ArmX.gateXC (ConLecheX86.F2.Compose.ValueM.IMc a)).Meets 0
        (Kraken.Labels.label! "decl_gate")) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
      (ConLecheX86.Prove.F9.ArmX.stepXC (ConLecheX86.F2.Compose.ValueM.IMc a)).Meets 0
        (Kraken.Labels.label! "decl_step") := by
  intro a _ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata) decl_step_infix
  exact ConLecheX86.Compose.Supply.CallsXFam.stepX_at_family
    (fun a' => ConLecheX86.F2.Compose.ValueM.IMc a') hk (fun a' => hgate a')
    (fun a' => ConLecheX86.F2.Compose.Values.Hbasis.hbasis_IMc basisX_at_family a')
    (fun a' => hfacts_IMc facts_at_call a') a

end ConLecheX86.F2.Compose.Values
