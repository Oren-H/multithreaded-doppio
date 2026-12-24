import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueFamilyMText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl (basisC)

namespace ConLecheX86.F2.Compose.Values.Hbasis

set_option maxRecDepth 100000 in
theorem f2_basis_names_ok_infix :
    ConLecheX86.Text.F2.fn.basis_names_ok <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.basis_names_ok]
  delta ConLecheX86.Text.Version30.code
  infix_tree

theorem hbasis_IMc
    (basisX_at_family : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k →
      ∀ a, (basisC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0 (Kraken.Labels.label! "basis_names_ok")) :
    ∀ (a : CallArgs), ∀ [XHost]
      [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
      (basisC (ConLecheX86.F2.Compose.ValueM.IMc a)).Meets 0 (Kraken.Labels.label! "basis_names_ok") := by
  intro a _ _
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata) f2_basis_names_ok_infix
  exact basisX_at_family hk a

end ConLecheX86.F2.Compose.Values.Hbasis
