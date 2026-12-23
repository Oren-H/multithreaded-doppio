import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.M3a.RedBase
import ConLecheX86.M3b.Iface
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.LitK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
noncomputable section
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- `lit_ok`'s model: the literal flag of the mask. -/
def litOkM (x : N1) (fe : EnvV) (_ : Bool) : RM Bool :=
  if x.v = 1 then Red.natLitHF2 fe else if x.v = 4 then Red.byteLitH fe else Red.strLitH fe

/-- `str_lit_to_ctor`'s model: the string's constructor term. -/
def strLitM (x : N1) (_ : EnvV) (_ : Bool) : RM Handle := do
  Red.strLitToCtorF2 (← Red.strOf x.v)

variable (V : KView) [XHost]

/-- **`lit_ok(edi mask)`** in the knot form: `eax` = the literal flag of the mask. -/
def litOkK (nd : Nat) : Contract (KArgs V N1) :=
  rmC V { regs := ConLecheX86.Prove.F7.N1.regsMask, res := resB, need := nd } litOkM fuelTop

/-- **`lit_ok(edi = 4)`**: `eax` = the flag of a byte array literal. -/
def litByteK (nd : Nat) : Contract (KArgs V Unit) :=
  rmC V { regs := fun _ _ t => t.regs.rdi.toBitVec.toNat % 2 ^ 32 = 4, res := resB, need := nd }
    (fun _ fe _ => Red.byteLitH fe) fuelTop

/-- **`str_table_ok()`**: `eax` = `strTableOk` at the view. -/
def strTableK (nd : Nat) : Contract (KArgs V Unit) :=
  rmC V { regs := fun _ _ _ => True, res := resB, need := nd } (fun _ fe _ => fe.strTableH) fuelTop

/-- **`byte_table_ok()`**: `eax` = `byteTableOk` at the view. -/
def byteTableK (nd : Nat) : Contract (KArgs V Unit) :=
  rmC V { regs := fun _ _ _ => True, res := resB, need := nd } (fun _ fe _ => fe.byteTableH) fuelTop

/-- **`of_list_on()`**: `eax` = the guard of the old string-literal rule at the view. -/
def ofListOnK (nd : Nat) : Contract (KArgs V Unit) :=
  rmC V { regs := fun _ _ _ => True, res := resB, need := nd } (fun _ fe _ => Red.ofListOnHF2 fe) fuelTop

/-- **`str_lit_to_ctor(edi sh)`** in the knot form: `rax` = the constructor term of the string of `sh`. -/
def strLitK (nd : Nat) : Contract (KArgs V N1) :=
  rmC V { regs := ConLecheX86.Prove.F7.N1.regsStr, res := resH, need := nd } strLitM fuelTop

/-- **`str_of_list_expand(edi a, esi b)`** in the knot form: `rax` = `Red.strOfListExpandH fe a b` (0 = `none`): the
constructor term of the string literal `a` against an application `b` of `String.ofList`. -/
def strExpK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.HH) :=
  rmC V { regs := ConLecheX86.Prove.F7.HH.regs, res := ConLecheX86.Prove.F7.resOH, need := nd }
    (fun x fe _ => Red.strOfListExpandHF2 fe x.a x.b) fuelTop

end
end ConLecheX86.F2.Prove.F7
