import ConLecheX86.F2.FlushCone.Cap16.EnvLegBFlags
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.Prove.Env (EnvImg EnvAcc EnvGeom)

namespace ConLecheX86.F2.Prove.Cap16.EnvLegBAcc

open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)

section

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

theorem acc_at_promoted (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (h : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
      ConLecheX86.F2.Prove.View.wEnvAcc S B g'.w.env := by
  intro hA
  obtain ⟨-, hafter, -, -, -, hPost, hVQ, -⟩ := h
  have hg' := congrArg Prod.snd hafter
  simp only at hg'
  subst hg'
  have hPure : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B w.s w.g := hVQ.1
  have hacc : EnvAcc w.g.w.env := (hPure.2.1 hA).2.2.1
  have hgeom : EnvGeom w.g.w.env w.e2 := hPost.2.2.2.1
  exact EnvAcc.of_geom hacc hgeom

end

end ConLecheX86.F2.Prove.Cap16.EnvLegBAcc
