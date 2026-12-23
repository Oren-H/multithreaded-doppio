import ConLecheX86.Compose.Bridge.KnotArms
import ConLecheX86.Compose.Bridge.CcvArmsA

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Compose.Bridge.KnotArms

namespace ConLecheX86.Compose.Bridge.KnotArmsDefeq

open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Arms.Whole

section
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

/-- The knot's arguments of the arms' `defeq(rdi a, rsi b, rdx 0)`: the two terms, depth 0. -/
def defeqK (p : Handle × Handle) : ConLecheX86.Prove.F7.HHD := ⟨p.1, p.2, 0⟩

/-- The knot's model of `defeq` at the model's knot and rank `fuelTop`. -/
def defeqM (x : ConLecheX86.Prove.F7.HHD) (fe : EnvV) (e : Bool) : RM Bool :=
  (ConLecheX86.Prove.F7.theKnot m3Bodies fe ConLecheX86.Prove.F7.fuelTop e).defeq x.d x.a x.b

/-- `F7.defeqC` at the model's knot is the knot form with the model `defeqM`. -/
theorem defeqC_eq (WL : WholeLaws) :
    ConLecheX86.Prove.F7.defeqC (KV WL) (ConLecheX86.Prove.F7.theKnot m3Bodies) ConLecheX86.Prove.F7.fuelTop =
      ConLecheX86.Prove.F7.rmC (KV WL)
        { regs := ConLecheX86.Prove.F7.HHD.regs, res := ConLecheX86.Prove.F7.resB, need := 0 } defeqM
        ConLecheX86.Prove.F7.fuelTop := rfl

/-- A live expression node that decodes is a view of the store (the knot's `LiveE`). -/
theorem liveK_of_arms {σ : St} {h : Handle} (hle : ConLecheX86.Prove.F9.Arms.LiveE (armsWhole O L) σ h) :
    ConLecheX86.Prove.F7.LiveE σ.rs.store h := by
  obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.mp hle.2
  obtain ⟨v0, hv0, -⟩ := ConLecheX86.Prove.F10.B3.node_of_decodeE hev
  have hv0' : σ.rs.store.viewE? h = some v0 := hv0
  show (σ.rs.store.viewE? h).isSome = true
  rw [hv0'] <;> rfl

/-- The core's `defeq` under a constant name (see `KnotArms.coreInfer`). -/
def coreDefeq (C : CoreI) : EnvV → Nat → Handle → Handle → WM C.CS Bool := C.defeq

end

end ConLecheX86.Compose.Bridge.KnotArmsDefeq
