import ConLecheX86.FlushCone.Cap16.PromoteInst
import ConLecheX86.Prove.Cap16.ZeroSide.DefsJ

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.Decl (Iface Cells AccD)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.Cap16.ZeroSide (ZsArgs ZsCells ZsArgsOK ZsArgsAcc WalkOut ZsArgsJ ZsCellsJ ZsArgsOKJ
  ZsArgsAccJ)

namespace ConLecheX86.Prove.Cap16.PartZero

open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.Cap16.Part119 (M2Pure PostPure PostCells PromoData ghost frame)

variable [XHost] {I : Iface} {F : FlushI I}

/-- **The ten witnesses of `M3`'s existential**, in its order. -/
structure M3W (I : Iface) where
  s : I.P.St
  g : I.G
  img' : StoreImg
  gg : GenImg
  lo : BitVec 64
  img2 : StoreImg
  vi2 : StoreTImg
  e2 : EnvImg
  st2 : Store
  rho : Handle → Handle

/-- **`M3`'s pure part** at the state `(s', g')` and a witness. -/
def M3Pure (F : FlushI I) (W : BvarView I) (RV : RehashView I F W) (D : PromoData I)
    (promote : I.P.St → I.G → I.P.St → I.G → Prop) (S B : BitVec 64) (s' : I.P.St) (g' : I.G)
    (w : M3W I) : Prop :=
  promote w.s w.g s' g' ∧ (s', g') = D.after S B w.s w.g w.img2 w.vi2 w.e2 w.st2 w.rho ∧ F.Tiled w.s w.g ∧
    I.Inv w.s w.g ∧ M2Pure W RV S B w.s w.g w.img' w.gg ∧
    PostPure S (ghost W RV D S B w.s w.g w.img' w.gg w.lo) w.img2 w.vi2 w.e2 w.st2 w.rho ∧ D.VQ S B w.s w.g

end ConLecheX86.Prove.Cap16.PartZero
