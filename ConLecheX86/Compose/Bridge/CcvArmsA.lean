import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F11.StreamClosedK
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F5.Spine
import AsmRead
import ConLecheX86.Prove.F5.Wscoped2C
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.CalleesC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.F9.Arms.Whole
open ConLecheX86.Prove.Store (StoreCells StoreImgOK StoreAcc StoreImg HotCells)
open ConLecheX86.Prove.F5.Read (RdArgs RdCells hasLooseBVarInC)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Prove.View (WholeCells)

namespace ConLecheX86.Compose.Bridge.CcvArmsA

variable [XHost] (O : Outer)

/-- A 0/1 register answer is `resZ`'s. -/
theorem resZ_of_toNat {s : MachineData} {b : Bool} (h : s.regs.rax.toBitVec.toNat = b.toNat) :
    (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true := by
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at h <;> simp only [reduceCtorEq, iff_false,
    iff_true, Ne, Decidable.not_not] <;> bv_omega

variable {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

end ConLecheX86.Compose.Bridge.CcvArmsA
