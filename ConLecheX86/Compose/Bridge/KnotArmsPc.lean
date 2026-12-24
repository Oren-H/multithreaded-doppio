import ConLecheX86.Compose.Bridge.KnotArms
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.M3a.RedLink

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.Compose.Bridge.KnotArms

namespace ConLecheX86.Compose.Bridge.KnotArmsPc

open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Arms.Whole

section
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

/-! ## 1. `lvl_equiv` -/

/-- The knot's arguments. -/
def lvlK (p : Handle × Handle) : ConLecheX86.Prove.Lvl.Equiv.HH := ⟨p.1, p.2⟩

/-- The core's `isEquivL` under a constant name (see `KnotArms.coreInfer`). -/
def coreEqv (C : CoreI) : Handle → Handle → WM C.CS (Option Bool) := C.isEquivL

omit [XHost] in
/-- The code `0/1/2` in `rax` is `res012`'s. -/
theorem res012_of_ocode {s : MachineData} {o : Option Bool}
    (h : s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode o) :
    (s.regs.rax.toBitVec.setWidth 32 = 1#32 → o = some true) ∧
      (s.regs.rax.toBitVec.setWidth 32 = 0#32 → o = some false) := by
  cases o with
  | none =>
    simp only [ConLecheX86.Prove.Lvl.LvlC.ocode] at h
    refine ⟨fun hw => ?_, fun hw => ?_⟩ <;> exfalso <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  | some b =>
    cases b with
    | false =>
      simp only [ConLecheX86.Prove.Lvl.LvlC.ocode] at h
      exact ⟨fun hw => by exfalso; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), fun _ => rfl⟩
    | true =>
      simp only [ConLecheX86.Prove.Lvl.LvlC.ocode] at h
      exact ⟨fun _ => rfl, fun hw => by exfalso; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩

/-! ## 2. `st_mk_lzero` -/

/-- The knot's answer of `st_mk_lzero`: `rax` is the handle of the node `.l .zero`. -/
def lzR (h : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = h ∧ σ'.store.node? h = some (.l .zero)

end

end ConLecheX86.Compose.Bridge.KnotArmsPc
