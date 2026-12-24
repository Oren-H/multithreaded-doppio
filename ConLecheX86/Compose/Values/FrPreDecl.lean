import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Layout (W_DECL C_DECL W_BLOCK C_BLOCK W_END)
open ConLecheX86.Prove.F0.Layout (at' nb words64_zero)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclsOK DeclAcc)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof padOf)

namespace ConLecheX86.Compose.Values.FrPreDecl

/-- `Wof a + c` as an offset of `a.work`. -/
theorem wof_add (a : CallArgs) (c : Nat) :
    Wof a + BitVec.ofNat 64 c = a.work + BitVec.ofNat 64 ((padOf a.work).toNat + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Wof, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `Wof a` as an offset of `a.work`. -/
theorem wof_eq (a : CallArgs) : Wof a = a.work + BitVec.ofNat 64 (padOf a.work).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [Wof, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end ConLecheX86.Compose.Values.FrPreDecl
