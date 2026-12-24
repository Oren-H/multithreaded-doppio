import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Prove.F10.FrMainTwinC16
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
import ConLecheX86.F2.Prove.F10.FrMainCutsC16
import ConLecheX86.F2.Prove.F10.FrMainPureC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.PartTwinC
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
import ConLecheX86.Prove.F10.FrMainTwinC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (FrontOut FrontGhost TopModel)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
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
open ConLecheX86.F2.Prove.F10.FrMainC16.Twin (frMainCT)
open ConLecheX86.F2.Compose.FrPost.PostJ (postFactsJ postCellsJ)

namespace ConLecheX86.F2.Compose.Supply.PostFactsT
open_if_ns ConLecheX86.Compose.Supply.PostFactsT
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

variable [XHost]

/-- **The twinned post's pure block**: `postFactsJ`'s nineteen conjuncts and
the two keeps, in ONE flat chain, as `frMainCT` has them. -/
def postFactsJT {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8))
    (HK : H.Img → H.Img → Prop) (x : Args T F H) (g : Out T F H) (S B : BitVec 64) : Prop :=
  runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧
      startMF2 g.rN.st = .ok g.p0 ∧ ConLecheX86.F2.Prove.F10.FrMainC16.InputM room g.p0 (splitLines (bytesU preB)) g.p1 ∧
      startMF2 g.p1.st = .ok g.p2 ∧ ConLecheX86.F2.Prove.F10.FrMainC16.InputM room g.p2 (splitLines (bytesU x.inB)) g.p3 ∧
      prepH g.p3.st g.p1.decls g.p3.decls = .ok (ofOrder (g.p1.decls ++ g.p3.decls) g.ord) ∧
      (∀ c ∈ g.ord, c < (g.p1.decls ++ g.p3.decls).size) ∧
      ConLecheX86.F2.Prove.F1.Gap.GapAt g.p3 g.img g.ids g.gp ∧ (frV T).ok g.p3.st g.img g.vi ∧ (F.view g.p1.decls).ok g.p3 g.wi ∧
      StoreAcc2 B S g.img ∧ T.V.acc S g.vi ∧
      IdAcc g.ids ∧ (F.view g.p1.decls).acc S g.wi ∧ HRel g.rN.H g.hs ∧
      H.acc S g.hi ∧ F.keep x.wi g.wi ∧
      (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧
      F2.Prove.F10.BiInit.Geom x.bi.img g.img ∧
      ConLecheX86.Prove.Twin.IdKeepW x.ids g.ids ∧ HK x.hi g.hi

theorem frMainCT_post_eq {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} (room : Room)
    (preB : List (BitVec 8)) (HK : H.Img → H.Img → Prop) (x : Args T F H) (t s : MachineData) :
    (frMainCT T F room H preB HK).post x t s =
      ∃∗ g, ⌜postFactsJT room preB HK x g t.regs.r14.toBitVec t.regs.r15.toBitVec⌝ ∗
        postCellsJ preB x g t.regs.r14.toBitVec t.regs.r15.toBitVec :=
  rfl

theorem facts_landed {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} {room : Room} {preB : List (BitVec 8)}
    {HK : H.Img → H.Img → Prop} {x : Args T F H} {g : Out T F H} {S B : BitVec 64}
    (h : postFactsJT room preB HK x g S B) : postFactsJ room preB x g S B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, -, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- **The law of the id maps, out of the block**, for the three cell lengths the carve's supplier takes (`KindOK.len`). The eighth
conjunct. -/
theorem facts_gap {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} {room : Room} {preB : List (BitVec 8)}
    {HK : H.Img → H.Img → Prop} {x : Args T F H} {g : Out T F H} {S B : BitVec 64}
    (h : postFactsJT room preB HK x g S B) : ConLecheX86.F2.Prove.F1.Gap.GapAt g.p3 g.img g.ids g.gp := by
  obtain ⟨_, _, _, _, _, _, _, h8, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  exact h8

/-- **The access to the id maps, out of the block**: with it where the expressions' masks begin (`OffAcc`). -/
theorem facts_idAcc {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} {room : Room} {preB : List (BitVec 8)}
    {HK : H.Img → H.Img → Prop} {x : Args T F H} {g : Out T F H} {S B : BitVec 64}
    (h : postFactsJT room preB HK x g S B) : IdAcc g.ids := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, _, _, _, _, _, _, _, _⟩ := h
  exact h13

/-- **The two keeps, out of the block**, for the carve's supplier. -/
theorem facts_keeps {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} {room : Room} {preB : List (BitVec 8)}
    {HK : H.Img → H.Img → Prop} {x : Args T F H} {g : Out T F H} {S B : BitVec 64}
    (h : postFactsJT room preB HK x g S B) :
    ConLecheX86.Prove.Twin.IdKeepW x.ids g.ids ∧ HK x.hi g.hi := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk1, hk2⟩ := h
  exact ⟨hk1, hk2⟩

end ConLecheX86.F2.Compose.Supply.PostFactsT
