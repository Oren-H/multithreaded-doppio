import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.F9.ArmX
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ArmX

/-- **An arm with the table lent to it, marking**: `armXC` at `ArmsIR`, i.e. `armCR A tag` holding
`nat_op_tbl`'s words read only. -/
noncomputable abbrev armXCR [XHost] (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR) (tag : Nat) :=
  withTbl (ConLecheX86.F2.Prove.F9.Arms.armCR A tag)

end ConLecheX86.F2.Prove.F9.ArmX
