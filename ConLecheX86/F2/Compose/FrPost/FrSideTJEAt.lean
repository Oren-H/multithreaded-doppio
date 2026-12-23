import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Prove.F9.ClFixed
import ConLecheX86.Prove.F9.ClCheckJoinAssemble
import ConLecheX86.Prove.F9.ClCheckCapE
import ConLecheX86.Prove.F9.ClCheckCapTierLaw
import ConLecheX86.Prove.F9.PartFrontOutE
import ConLecheX86.Prove.F9.ClCheckCapAssemble
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.Supply.ResetTwin
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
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
import ConLecheX86.F2.Prove.F10.FrMainC16T
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.FrMainCutsC16
import ConLecheX86.F2.Prove.F10.FrMainPureC16
import ConLecheX86.F2.Prove.F10.FrMainREC16
import ConLecheX86.F2.Prove.F10.FrMainRFC16T
import ConLecheX86.F2.Prove.F10.FrMainRKC16T
import ConLecheX86.F2.Prove.F10.FrMainRPC16T
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F10.FrMainRET
import ConLecheX86.F2.Prove.F10.FrMainTwinC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.PartTwinC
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
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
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
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Compose.FrPost.FrMainBlockJ5MT
import ConLecheX86.Compose.Values.PartsTM
import ConLecheX86.Compose.FrPost.FrSideTJ5MImc
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F10.PartTwinC
import X86WP.Mech.Conseq
import ConLecheX86.Compose.Supply.PartHpostT
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.FrPost.FrPostJ5TET
import ConLecheX86.F2.Compose.FrPost.HalfMT
import ConLecheX86.F2.Compose.Supply.PartHpostT
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F9.ClCheckJoinAssembleTE
import ConLecheX86.F2.Compose.FrPost.FrMainPremJ5
import ConLecheX86.F2.Compose.FrPost.FrMainArgsJ5
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5MT
import ConLecheX86.F2.Compose.FrPost.HaccJ5M

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout (W_STACK_LO W_STACK_HI_SM)
open ConLecheX86.Check (Code CallArgs SliceOk textImage)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK RO3 GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F10.BiInit (RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16 (frMainC)
open ConLecheX86.F2.Prove.F10.FrMainC16.Twin (frMainCT)
open ConLecheX86.F2.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.Compose.FrPost.FrMainBlockJ5M (frxM_ok)
open ConLecheX86.Compose.FrPost.FrMainBlockJ5MT (frMainBlockJ5MT)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Compose.Value (prelude3)
open ConLecheX86.Check (Code CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (FrontOut FrontOutE TopModel FrontGhost)
open ConLecheX86.Prove.F9.Decl (Cells OrderCells)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args Out frMainC)
open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hiKeep16)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ FrontPureJ)
open ConLecheX86.F2.Compose.FrPostM.HalfMT (XT)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf mapAtOf_M)
open ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc (TIimc)
open ConLecheX86.Prove.F9.Top (FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf)

namespace ConLecheX86.F2.Compose.FrPost.FrSideTJEAt
open_if_ns ConLecheX86.Compose.FrPost.FrSideTJEAt
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable [XHost]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def frSideTJE5MT {code ro : Program} (M : CallArgs → TopModel) (E : ∀ a, (M a).I.G → Prop) (k0 k1 : Nat) (TI : CallArgs → SepProp)
    {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} {D : Nat}
    (HK : hoistV.Img → hoistV.Img → Prop) (hpre : ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.FrPreJ5Stmt)
    (h2 : ∀ a, ElOK a → D + 16 ≤ (mapOf a).stackHi - 8 - W_STACK_LO)
    (fm : ∀ mp : MapAt, (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room
      hoistV preB HK).Meets (D + 16) (Kraken.Labels.label! "fr_main"))
    (hdup : textImage code ro k0 k1 ⊢ RoFix preB ∗ textImage code ro k0 k1)
    (hrc : ∀ a, RO3 code ro k0 k1 a ⊢ RoCells (xgJ5 a).bi.ws (xgJ5 a).bi.bs ∗ RO3 code ro k0 k1 a)
    (hdeps : ∀ a, RO3 code ro k0 k1 a ⊢ (depsA ↦ᵣ depsBytes) ∗ RO3 code ro k0 k1 a)
    (hfrro : ∀ a, RO3 code ro k0 k1 a ⊢ ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap)
    (hargs : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 →
      (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV preB HK).args (xgJ5 a) e)
    (hacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code ro k0 k1 a →
      (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV preB HK).acc (xgJ5 a) e)
    (hpostT : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc code ro k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV preB HK) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV preB HK) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' ∗ FrFJ5 a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TI a) ∗ anyHeap) :
    ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE code ro M E k0 k1 TI where
  side := ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5MT.frMainBlockJ5MT M k0 k1 HK hpre h2 fm hdup hrc hdeps hfrro hargs hacc
    (fun a e e' h1 hB h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      entails_trans (hpostT a e e' h1 hB h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
        (entails_trans (sepConj_mono_left (sepConj_mono_left
            (ConLecheX86.Prove.F9.Top.frontOutE_weak _ _ _ _ _ _ _ _)))
          ConLecheX86.Compose.ValuesM.sep_drop_mid))
  fr_postT := by
    intro a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg hres hPA
    dsimp only [ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5MT.frMainBlockJ5MT] at hres ⊢
    rw [ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.frxM_ok hok] at hres ⊢
    exact hpostT a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg hres hPA

def frSideTJE5MAT {code : Program} (M : CallArgs → TopModel) (E : ∀ a, (M a).I.G → Prop) (k0 k1 : Nat) (TI : CallArgs → SepProp)
    {room : ConLecheX86.Model.Parse.Room} {D : Nat}
    (HK : hoistV.Img → hoistV.Img → Prop) (hpre : ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.FrPreJ5Stmt)
    (hro : Code ConLecheX86.Text.Version14.rodata k1)
    (hD : D + 16 ≤ W_STACK_HI_SM - 8 - W_STACK_LO)
    (fm : ∀ mp : MapAt, (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room
      hoistV prelude3 HK).Meets (D + 16) (Kraken.Labels.label! "fr_main"))
    (hacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code ConLecheX86.Text.Version14.rodata k0 k1 a →
      (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV prelude3 HK).acc (xgJ5 a) e)
    (hpostT : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc code ConLecheX86.Text.Version14.rodata k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' ∗ FrFJ5 a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TI a) ∗ anyHeap) :
    ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE code ConLecheX86.Text.Version14.rodata M E k0 k1 TI :=
  ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJE5MT M E k0 k1 TI HK hpre (ConLecheX86.F2.Compose.FrPost.FrMainPremJ5.h2_sm hD) fm
    (ConLecheX86.F2.Compose.FrPost.FrMainPremJ5.hdup_c3 hro) (ConLecheX86.F2.Compose.FrPost.FrMainPremJ5.hrc_c3 hro)
    (ConLecheX86.F2.Compose.FrPost.FrMainPremJ5.hdeps_c3 hro)
    (ConLecheX86.F2.Compose.FrPost.FrMainPremJ5.hfrro_c3 hro)
    (fun a e _ _ _ hok hb _ _ hw hbs => ConLecheX86.F2.Compose.FrPost.FrMainArgsJ5.hargs_xgJ5 (room := room) a e hb hok hw hbs)
    hacc hpostT

/-- **`hpostT`**: the premise the twinned builder takes, from this row's pieces and the three inputs of other
rows. -/
theorem hpostEAt (M : CallArgs → ConLecheX86.Prove.F9.Top.TopModel) (E : ∀ a, (M a).I.G → Prop) (k0 k1 : Nat) {room : ConLecheX86.Model.Parse.Room} {D : Nat}
    (qOf : ∀ a : CallArgs,
      Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV →
        FrontGhost (M a).I)
    (hq : ∀ (a : CallArgs) g, FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
      postFactsJ room prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      FrontPureJ M a (qOf a g))
    (hE : ∀ (a : CallArgs) g, FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
      postFactsJ room prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      E a (qOf a g).g0)
    (hcells : ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
      postFactsJ room prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      postCellsJ prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) ∗ FrFJ5 a ⊢
        ((Cells (M a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (qOf a g).d (qOf a g).σ0
              (qOf a g).g0 ∗
            OrderCells (Wof a) (qOf a g).ob (qOf a g).os) ∗ XT hoistV (Wof a) g.ids g.hi) ∗ anyHeap) :
    ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf)
        room hoistV prelude3 hiKeep16) (D + 16)).res (xgJ5 a, F2.Prove.F9.ClCheck.ELM.lo a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf)
        room hoistV prelude3 hiKeep16) (D + 16)).post (xgJ5 a, F2.Prove.F9.ClCheck.ELM.lo a) e e' ∗
          FrFJ5 a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)
          (F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TIimc a) ∗ anyHeap := by
  intro a e e' h14 h15 hsp hok hboot hinp hpin hwork hbsz hlen hgr hres hPA
  refine entails_trans
    (ConLecheX86.F2.Compose.FrPost.FrPostJ5TET.fr_post_jc5TET (D := D) M
      (fun a => E a) hiKeep16 a (xgJ5 a) (qOf a) (fun g => hq a g) (fun g => hE a g)
      (fun g => hcells a g) e e' h14 h15 hsp hok hboot hinp hpin hwork hbsz hlen hgr hres hPA) ?_
  refine entails_trans (sepConj_mono_left (sepConj_mono_right
    (ConLecheX86.F2.Compose.Supply.PartHpostT.room_of_facts (room := room) a hok))) ?_
  exact ConLecheX86.Compose.Supply.PartHpostT.merge_any _ _

noncomputable def frSideTJEAtT (M : CallArgs → ConLecheX86.Prove.F9.Top.TopModel) (E : ∀ a, (M a).I.G → Prop) (k0 k1 : Nat) {room : ConLecheX86.Model.Parse.Room} {D : Nat}
    (HK : hoistV.Img → hoistV.Img → Prop) (hpre : ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.FrPreJ5Stmt)
    (hro : Code ConLecheX86.Text.Version14.rodata k1)
    (hD : D + 16 ≤ W_STACK_HI_SM - 8 - W_STACK_LO)
    (fm : ∀ mp : MapAt, (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room
      hoistV prelude3 HK).Meets (D + 16) (Kraken.Labels.label! "fr_main"))
    (hacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
      (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV prelude3 HK).acc (xgJ5 a) e)
    (hpostT : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' ∗ FrFJ5 a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TIimc a) ∗ anyHeap) :
    ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE ConLecheX86.Text.Version14.code
      ConLecheX86.Text.Version14.rodata M E k0 k1 TIimc :=
  ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJE5MAT M E k0 k1 TIimc HK hpre hro hD fm
    hacc hpostT

noncomputable def frSideTJEAtAT [inst : XHost] {codeH : Program} {k0h k1h : Nat} {a₀ : CallArgs}
    {t₀ : MachineData} (M : CallArgs → ConLecheX86.Prove.F9.Top.TopModel) (E : ∀ a, (M a).I.G → Prop) (k0 k1 : Nat) {room : ConLecheX86.Model.Parse.Room} {D : Nat}
    (HK : hoistV.Img → hoistV.Img → Prop) (hpre : ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.FrPreJ5Stmt)
    (hro : Code ConLecheX86.Text.Version14.rodata k1)
    (hroH : Code ConLecheX86.Text.Version14.rodata k1h)
    (hdata : ∀ d ∈ ConLecheX86.Text.Version14.rodata, ConLecheX86.Check.isInstrDir d = false)
    (hX : inst = ConLecheX86.Engine.xhostOf codeH ConLecheX86.Text.Version14.rodata k0h k1h a₀ t₀)
    (htab : ConLecheX86.Prove.F1.PgTables.TabAcc)
    (hdesc : ConLecheX86.Prove.F1.Desc.DescAcc)
    (hcls : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512)
    (h_nil : ∀ j, j < 16 → @ConLecheX86.Check.V2.ImageSet inst.toHost ConLecheX86.Text.Version14.code
      ConLecheX86.Text.Version14.rodata k0 k1 ((ConLecheX86.Prove.F1.PfNat.nilAddr.toNat + j) % 2 ^ 64))
    (h_pre : ∀ j, j < prelude3.length → @ConLecheX86.Check.V2.ImageSet inst.toHost
      ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1
      ((ConLecheX86.Prove.F10.FrMainC16.preA.toNat + j) % 2 ^ 64))
    (h_preLen : ∀ j, j < 8 → @ConLecheX86.Check.V2.ImageSet inst.toHost ConLecheX86.Text.Version14.code
      ConLecheX86.Text.Version14.rodata k0 k1 ((ConLecheX86.Prove.F10.FrMainC16.preLenA.toNat + j) % 2 ^ 64))
    (hD : D + 16 ≤ W_STACK_HI_SM - 8 - W_STACK_LO)
    (fm : ∀ mp : MapAt, (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room
      hoistV prelude3 HK).Meets (D + 16) (Kraken.Labels.label! "fr_main"))
    (hpostT : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' ∗ FrFJ5 a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TIimc a) ∗ anyHeap) :
    ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE ConLecheX86.Text.Version14.code
      ConLecheX86.Text.Version14.rodata M E k0 k1 TIimc :=
  ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJEAtT M E k0 k1 HK hpre hro hD fm
    (ConLecheX86.F2.Compose.FrPost.HaccJ5M.hacc_xgJ5M (room := room) hroH hdata hX htab hdesc hcls h_nil h_pre h_preLen)
    hpostT

end ConLecheX86.F2.Compose.FrPost.FrSideTJEAt
