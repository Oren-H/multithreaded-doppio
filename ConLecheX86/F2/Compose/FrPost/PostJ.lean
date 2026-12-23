import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Hand.Own.PinCells

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (FrontOut FrontGhost TopModel)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)

namespace ConLecheX86.F2.Compose.FrPost.PostJ
open_if_ns ConLecheX86.Compose.FrPost.PostJ
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable {code ro : Program} [XHost]

section
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16
open_if_ns ConLecheX86.Prove.F1.PgView
open_if_ns ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (HRel boolW)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs BiCells)
open ConLecheX86.Prove.F10.Prep (ofOrder)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.Prove.F1 (bytesU)
open_if_ns ConLecheX86.Prove.F10.FrMainC16
open_if_ns ConLecheX86.F2.Prove.F10.FrMainC16

/-- **The capped post's pure block** at one return ghost `g`, with `r14 = S`,
`r15 = B`, written with that file's own opens. -/
def postFactsJ {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8))
    (x : Args T F H) (g : Out T F H) (S B : BitVec 64) : Prop :=
  runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧
      startMF2 g.rN.st = .ok g.p0 ∧ ConLecheX86.F2.Prove.F1.Lines.streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧
      startMF2 g.p1.st = .ok g.p2 ∧ ConLecheX86.F2.Prove.F10.FrMainC16.InputM room g.p2 (splitLines (bytesU x.inB)) g.p3 ∧
      prepH g.p3.st g.p1.decls g.p3.decls = .ok (ofOrder (g.p1.decls ++ g.p3.decls) g.ord) ∧
      (∀ c ∈ g.ord, c < (g.p1.decls ++ g.p3.decls).size) ∧
      ImgOK g.p3 g.img g.ids ∧ (frV T).ok g.p3.st g.img g.vi ∧ (F.view g.p1.decls).ok g.p3 g.wi ∧
      StoreAcc2 B S g.img ∧ T.V.acc S g.vi ∧
      IdAcc g.ids ∧ (F.view g.p1.decls).acc S g.wi ∧ HRel g.rN.H g.hs ∧
      H.acc S g.hi ∧ F.keep x.wi g.wi ∧
      (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧
      F2.Prove.F10.BiInit.Geom x.bi.img g.img

def postCellsJ {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} (preB : List (BitVec 8))
    (x : Args T F H) (g : Out T F H) (S B : BitVec 64) : SepProp :=
  BiCells T B S g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) x.bi.ws x.bi.bs ∗
    (IdCells S g.ids ∗ (DeclCells S (F.d g.wi) ∗ F.cells S g.wi)) ∗
    Fixed preB x S ∗ ((S + 1104#64) ↦₆₄ 5#64) ∗
    (ConLecheX86.Prove.F10.Prep.OrderCells S
        ⟨x.o.ob, g.ord.length, g.ord.map (BitVec.ofNat 32) ++ x.o.cells.drop g.ord.length⟩ ∗
      H.cells S g.hi) ∗
    (((S + 1416#64) ↦₆₄ ConLecheX86.Hand.Own.Weak.pnA) ∗
      ((S + 1424#64) ↦₆₄ BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen) ∗
      ((S + 848#64) ↦₆₄ 0#64) ∗ ((S + 856#64) ↦₆₄ 0#64)) ∗
    ConLecheX86.Prove.F1.Rn.TabCells S g.tabs ∗ ConLecheX86.F2.Prove.F1.PsLines2.RdMem S

/-- **The capped post's cells without the renumbering tables and the line reader's memory**: what the fold's view reads. -/
def postCellsJ0 {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} (preB : List (BitVec 8))
    (x : Args T F H) (g : Out T F H) (S B : BitVec 64) : SepProp :=
  BiCells T B S g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) x.bi.ws x.bi.bs ∗
    (IdCells S g.ids ∗ (DeclCells S (F.d g.wi) ∗ F.cells S g.wi)) ∗
    Fixed preB x S ∗ ((S + 1104#64) ↦₆₄ 5#64) ∗
    (ConLecheX86.Prove.F10.Prep.OrderCells S
        ⟨x.o.ob, g.ord.length, g.ord.map (BitVec.ofNat 32) ++ x.o.cells.drop g.ord.length⟩ ∗
      H.cells S g.hi) ∗
    (((S + 1416#64) ↦₆₄ ConLecheX86.Hand.Own.Weak.pnA) ∗
      ((S + 1424#64) ↦₆₄ BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen) ∗
      ((S + 848#64) ↦₆₄ 0#64) ∗ ((S + 856#64) ↦₆₄ 0#64))

/-- The capped post's cells are those of `postCellsJ0`, the renumbering tables and the line reader's memory. -/
theorem postCellsJ_eq {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} (preB : List (BitVec 8))
    (x : Args T F H) (g : Out T F H) (S B : BitVec 64) :
    postCellsJ preB x g S B = (postCellsJ0 preB x g S B ∗ (ConLecheX86.Prove.F1.Rn.TabCells S g.tabs ∗ ConLecheX86.F2.Prove.F1.PsLines2.RdMem S)) := by
  unfold postCellsJ postCellsJ0
  simp only [sepConj_assoc]

/-- **The renumbering tables and the line reader's memory go with what nothing reads after the parse.** -/
theorem cells_drop {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} {preB : List (BitVec 8)}
    {x : Args T F H} {g : Out T F H} {S B : BitVec 64} {Fr G : SepProp}
    (h : postCellsJ0 preB x g S B ∗ Fr ⊢ G ∗ anyHeap) : postCellsJ preB x g S B ∗ Fr ⊢ G ∗ anyHeap := by
  rw [postCellsJ_eq, show (postCellsJ0 preB x g S B ∗ (ConLecheX86.Prove.F1.Rn.TabCells S g.tabs ∗ ConLecheX86.F2.Prove.F1.PsLines2.RdMem S)) ∗ Fr =
    (postCellsJ0 preB x g S B ∗ Fr) ∗ (ConLecheX86.Prove.F1.Rn.TabCells S g.tabs ∗ ConLecheX86.F2.Prove.F1.PsLines2.RdMem S) by ac_rfl]
  refine entails_trans (sepConj_mono h (entails_anyHeap _)) ?_
  rw [sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

end

/-- **The call's premises of `hpost`** at the capped map, as one proposition (the twin of
`FrPost.FrCall`, with `ELM.ElOK` for `EL.ElOK`), and last the call's pin fields at the text's pin data
(`PinsAt`). -/
def FrCallJ (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : Prop :=
  F2.Prove.F9.ClCheck.ELM.ElOK a ∧ BootOK a ∧ SliceOk a.inp a.b.size ∧
    a.pb.size < 2 ^ 64 ∧ SliceOk a.work a.wlen ∧ a.b.size < 2 ^ 64 ∧ a.pb.size < 2 ^ 64 ∧
    GrantAcc code ro k0 k1 a ∧ ConLecheX86.Hand.Own.PinCells.PinsAt a

def FrontPureJ (M : CallArgs → TopModel) (a : CallArgs) (q : FrontGhost (M a).I) : Prop :=
  (M a).I.P.front a.b a.pb = .ok (q.σ0, q.rs) ∧ ConLecheX86.Prove.F9.Decl.DeclShape q.d ∧
    q.os.length < 2 ^ 32 ∧ ConLecheX86.Prove.F9.Decl.RecsV (M a).I q.d q.os q.rs ∧
    (∀ r ∈ q.rs, (M a).I.Live q.σ0 r) ∧
    (M a).I.LoOK q.g0 (F2.Prove.F9.ClCheck.ELM.lo a) ∧
    ConLecheX86.Prove.F9.Decl.AccD (M a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) q.d ∧
    X86WP.RdOK q.ob (4 * q.os.length)

end ConLecheX86.F2.Compose.FrPost.PostJ
