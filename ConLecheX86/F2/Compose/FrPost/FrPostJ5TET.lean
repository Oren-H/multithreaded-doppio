import ConLecheX86.Compose.FrPost.FrPostJ5TE
import ConLecheX86.F2.Compose.Supply.PostFactsT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86Text.F2
import ConLecheX86.F2.Flush.Tiers2
import ConLecheX86.F2.Prove.Env.InstallW
import ConLecheX86.F2.Prove.Env.FactsOk
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.F1.PiValidate
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F11.DepthC
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Nat.Make
import ConLecheX86.F2.Prove.Nat.View
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMapInit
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
import ConLecheX86.F2.Prove.F10.FrMainREC16
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F10.FrMainTwinC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelInit
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Prove.F10.FrMainTwinC16
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.FrPost.HalfMT

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Decl (Iface Cells OrderCells StackCells AccD DeclShape RecsV)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.Compose.FrPost.PostJ (frMainC16_post_eq)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ FrontPureJ)
open ConLecheX86.F2.Compose.FrPostM.HalfMT (XT)
open ConLecheX86.F2.Prove.F10.FrMainC16.Twin (frMainCT)
open ConLecheX86.Compose.FrPost.FrMainPostJ5TE (absorb_exPTE)

namespace ConLecheX86.F2.Compose.FrPost.FrPostJ5TET
open_if_ns ConLecheX86.Compose.FrPost.FrPostJ5TET
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable [XHost]

theorem fr_post_jc5TET {code ro : Program} {k0 k1 : Nat} (M : CallArgs → TopModel)
    (E : ∀ a, (M a).I.G → Prop)
    {T : BiTabs} {F : F2.Prove.F1.PgView.RestFam} {room : ConLecheX86.Model.Parse.Room}
    {H : F2.Prove.F10.Prep.HoistSpec} {preB : List (BitVec 8)} {D : Nat} (HK : H.Img → H.Img → Prop) (a : CallArgs)
    (x : Args T F H)
    (qOf : F2.Prove.F10.FrMainC16.Out T F H → FrontGhost (M a).I)
    (hq : ∀ g, FrCallJ code ro k0 k1 a →
      postFactsJ room preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) → FrontPureJ M a (qOf g))
    (hE : ∀ g, FrCallJ code ro k0 k1 a →
      postFactsJ room preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) → E a (qOf g).g0)
    (hcells : ∀ g, FrCallJ code ro k0 k1 a →
      postFactsJ room preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      postCellsJ preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) ∗ FrFJ5 a ⊢
        ((Cells (M a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (qOf g).d (qOf g).σ0 (qOf g).g0 ∗
            OrderCells (Wof a) (qOf g).ob (qOf g).os) ∗ XT H (Wof a) g.ids g.hi) ∗ anyHeap) :
    ∀ (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc code ro k0 k1 a →
      (withArea (frMainCT T F room H preB HK) (D + 16)).res (x, F2.Prove.F9.ClCheck.ELM.lo a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT T F room H preB HK) (D + 16)).post (x, F2.Prove.F9.ClCheck.ELM.lo a) e e' ∗
          FrFJ5 a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)
            (F2.Prove.F9.ClCheck.ELM.lo a) e ∗
          (∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g (Wof a)
            (F2.Prove.F9.ClCheck.ELM.B a)⌝ ∗
            XT H (Wof a) g.ids g.hi)) ∗ anyHeap := by
  intro e e' h14 h15 _hsp hok hboot hinp hpin hwork hbsz hlen hgr _hres hPA
  have hc : FrCallJ code ro k0 k1 a := ⟨hok, hboot, hinp, hpin, hwork, hbsz, hlen, hgr, hPA⟩
  show ((frMainCT T F room H preB HK).post x e e' ∗
    ConLecheX86.Prove.F9.Decl.StackCells (F2.Prove.F9.ClCheck.ELM.lo a) e) ∗ FrFJ5 a ⊢ _
  rw [ConLecheX86.F2.Compose.Supply.PostFactsT.frMainCT_post_eq, h14, h15]
  exact absorb_exPTE (E a)
    (fun g => ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g (Wof a)
      (F2.Prove.F9.ClCheck.ELM.B a))
    (fun g => postCellsJ preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a))
    (fun g => XT H (Wof a) g.ids g.hi)
    (FrFJ5 a) qOf (fun g hg => hq g hc (ConLecheX86.F2.Compose.Supply.PostFactsT.facts_landed hg))
    (fun g hg => hE g hc (ConLecheX86.F2.Compose.Supply.PostFactsT.facts_landed hg))
    (fun g hg => hcells g hc (ConLecheX86.F2.Compose.Supply.PostFactsT.facts_landed hg))

end ConLecheX86.F2.Compose.FrPost.FrPostJ5TET
