import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.SketchB
import ConLecheX86.F2.Entries.BridgeProof

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)

namespace ConLecheX86.F2.Compose.B

/-- **`RO3` at an empty input is `RO2`**: the input's read-only cells are none. -/
theorem ro3_noInput [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ro k0 k1 (noInput a) = RO2 code ro k0 k1 a := by
  show pointsToBytesRO a.inp (bytesOf ByteArray.empty) ∗ (pointsToBytesRO a.pins (bytesOf a.pb) ∗
    textImage code ro k0 k1) = _
  have e : bytesOf ByteArray.empty = [] := rfl
  rw [e]
  exact emp_sepConj _

theorem htbl2_of_htbl [XHost] {code ro : Program} {k0 k1 : Nat}
    (h : ∀ a, ConLecheX86.Prove.F9.ClCheck.RO3 code ro k0 k1 a ⊢
      ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ ConLecheX86.Prove.F9.ClCheck.RO3 code ro k0 k1 a)
    (a : CallArgs) :
    RO2 code ro k0 k1 a ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 a := by
  rw [← ro3_noInput]
  exact h (noInput a)

set_option maxRecDepth 100000 in
theorem f2_cl_reject_infix : ConLecheX86.Text.F2.fn.cl_reject <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.cl_reject]
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem f2_cl_decline_infix : ConLecheX86.Text.F2.fn.cl_decline <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.cl_decline]
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem f2_cl_exhausted_infix : ConLecheX86.Text.F2.fn.cl_exhausted <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.cl_exhausted]
  delta ConLecheX86.Text.Version14.code
  infix_tree

end ConLecheX86.F2.Compose.B
