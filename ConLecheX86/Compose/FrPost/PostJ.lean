import ConLecheX86.Compose.FrPost.FrameJ
import ConLecheX86.Prove.F9.ClCheckCapAssemble
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F10.PrepCuts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.F9.ClEnvGeomM
import ConLecheX86.Prove.F10.FrMainCC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (FrontOut FrontGhost TopModel)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)

namespace ConLecheX86.Compose.FrPost.PostJ

variable {code ro : Program} [XHost]

section
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16 ConLecheX86.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (BiTabs BiCells HRel boolW)
open ConLecheX86.Prove.F10.Prep (HoistSpec ofOrder)
open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Prove.F10.FrMainC16

/-- **The capped post's pure block** at one return ghost `g`, with `r14 = S`,
`r15 = B`, written with that file's own opens. -/
def postFactsJ {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8))
    (x : Args T F H) (g : Out T F H) (S B : BitVec 64) : Prop :=
  runSteps x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧
      startM g.rN.st = .ok g.p0 ∧ streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧
      startM g.p1.st = .ok g.p2 ∧ streamM room g.p2 (splitLines (bytesU x.inB)) = .ok g.p3 ∧
      prepH g.p3.st g.p1.decls g.p3.decls = .ok (ofOrder (g.p1.decls ++ g.p3.decls) g.ord) ∧
      (∀ c ∈ g.ord, c < (g.p1.decls ++ g.p3.decls).size) ∧
      ImgOK g.p3 g.img g.ids ∧ (frV T).ok g.p3.st g.img g.vi ∧ (F.view g.p1.decls).ok g.p3 g.wi ∧
      StoreAcc B S g.img ∧ T.V.acc S g.vi ∧
      IdAcc g.ids ∧ (F.view g.p1.decls).acc S g.wi ∧ HRel g.rN.H g.hs ∧
      H.acc S g.hi ∧ F.keep x.wi g.wi ∧
      (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧
      ConLecheX86.Prove.F10.BiInit.Geom x.bi.img g.img

end

end ConLecheX86.Compose.FrPost.PostJ
