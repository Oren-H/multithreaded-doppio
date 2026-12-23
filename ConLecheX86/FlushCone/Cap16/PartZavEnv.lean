import ConLecheX86.FlushCone.Cap16.ZeroAfterView
import ConLecheX86.FlushCone.Cap16.EnvRetop

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws fvW)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.Cap16 (RehashView)

namespace ConLecheX86.Prove.Cap16.PartZavEnv

open ConLecheX86.Prove.Cap16.PartZero (M3W M3Pure zeroSt)
open ConLecheX86.Prove.F9.FlushInst (theFlushCM)
open ConLecheX86.Prove.Cap16.PartStep (ICM)
open ConLecheX86.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.Prove.Cap16.PartZeroCM (szOf gzOf)
open ConLecheX86.Prove.Cap16.EnvRetop207 (envOKW_zeroSt hOKW_zeroSt)

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L))
  {RV : RehashView (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L) W}
  {promote : St → DG (theOuterCM F11 Front M Lw) → St → DG (theOuterCM F11 Front M Lw) → Prop}

def EnvAtPromoted (scan : BitVec 64 → BitVec 64 → St → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  ∀ (S B : BitVec 64) (s' : St) (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)),
    M3Pure (theFlushCM M F11 Front Lw L) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w →
    ConLecheX86.Prove.View.wEnvOK (fvW s') s'.core.store w.img2 g'.w.env ∧
      ConLecheX86.Prove.View.hOKW (fvW s') s'.core.store g'.w.hs ∧
      (ConLecheX86.Prove.F9.IfaceWholeM.AccW M S B → ConLecheX86.Prove.View.wEnvAcc S B g'.w.env)

end

end ConLecheX86.Prove.Cap16.PartZavEnv
