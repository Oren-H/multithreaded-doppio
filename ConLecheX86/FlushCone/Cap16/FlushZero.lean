import ConLecheX86.FlushCone.Cap16.PromoteInst
import ConLecheX86.Prove.Cap16.ZeroSide.DefsJ
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.F9.FlushInstComp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.Decl (Iface Cells AccD StackCells)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs partC)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.FlushInst (KeepW TiledW capViewCM)
open ConLecheX86.Prove.F9.ClCheckCap (FlSemW InvW envW)

namespace ConLecheX86.Prove.Cap16.PartZero

open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.Cap16.Part119 (PromoData)

/-! ## 1. The pure step at `theFlushCM` -/

abbrev zeroSt (Z A : Nat) (σ : St) : St :=
  { ConLecheX86.Link.Kept.retopDS Z A σ with
    core := { (ConLecheX86.Link.Kept.retopDS Z A σ).core with loc := {} }
    pst := { σ.pst with parsed := #[], next := 0 } }

section
variable [XHost] {F11 Front : Outer} {M : LMap} {Lw : Nat}

end

/-! ## 2. The machine part: `Callees.zero` from `zsCJ` -/

section
variable [XHost] {I : Iface} {F : FlushI I} {W : BvarView I} {RV : RehashView I F W} {D : PromoData I}
  {promote zero : I.P.St → I.G → I.P.St → I.G → Prop}

end

end ConLecheX86.Prove.Cap16.PartZero
