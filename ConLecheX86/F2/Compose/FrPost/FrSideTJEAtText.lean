import ConLecheX86.F2.Compose.FrPost.FrSideTJEAt
import ConLecheX86.F2.Compose.FrPost.HaccJ5M
import ConLecheX86.F2.Compose.FrPost.FrMainArgsJ5
import ConLecheX86.F2.Compose.FrPost.FrMainPremJ5Text
import ConLecheX86.F2.Compose.Supply.PartHpostT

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
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Compose.Value (prelude3)
open ConLecheX86.Check (Code CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (FrontOut FrontOutE TopModel FrontGhost)
open ConLecheX86.Prove.F9.Decl (Cells OrderCells)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args Out frMainC)
open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hiKeep16)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsN FrontPureJ)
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

def frSideTJE5MAT {code : Program} (M : CallArgs → TopModel) (E : ∀ a, (M a).I.G → Prop) (k0 k1 : Nat) (TI : CallArgs → SepProp)
    {room : ConLecheX86.Model.Parse.Room} {D : Nat}
    (HK : hoistV.Img → hoistV.Img → Prop) (hpre : ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.FrPreJ5Stmt)
    (hro : Code ConLecheX86.Text.Version26.rodata k1)
    (hD : D + 16 ≤ W_STACK_HI_SM - 8 - W_STACK_LO - ConLecheX86.Hand.Prove.F0.MasksLayout.RD_LOW)
    (fm : ∀ mp : MapAt, (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room
      hoistV prelude3 HK).Meets (D + 16) (Kraken.Labels.label! "fr_main"))
    (hacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code ConLecheX86.Text.Version26.rodata k0 k1 a →
      (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV prelude3 HK).acc (xgJ5 a) e)
    (hpostT : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc code ConLecheX86.Text.Version26.rodata k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' ∗ FrFJ5 a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TI a) ∗ anyHeap) :
    ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE code ConLecheX86.Text.Version26.rodata M E k0 k1 TI :=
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
    (hq : ∀ (a : CallArgs) g, FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
      postFactsJ room prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      FrontPureJ M a (qOf a g))
    (hE : ∀ (a : CallArgs) g, FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
      postFactsJ room prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      E a (qOf a g).g0)
    (hcells : ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
      postFactsJ room prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      postCellsN prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) ∗ FrFJ5 a ⊢
        ((Cells (M a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (qOf a g).d (qOf a g).σ0
              (qOf a g).g0 ∗
            OrderCells (Wof a) (qOf a g).ob (qOf a g).os) ∗ XT hoistV (Wof a) g.ids g.hi) ∗ anyHeap) :
    ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf)
        room hoistV prelude3 hiKeep16) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf)
        room hoistV prelude3 hiKeep16) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' ∗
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
    (hro : Code ConLecheX86.Text.Version26.rodata k1)
    (hD : D + 16 ≤ W_STACK_HI_SM - 8 - W_STACK_LO - ConLecheX86.Hand.Prove.F0.MasksLayout.RD_LOW)
    (fm : ∀ mp : MapAt, (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room
      hoistV prelude3 HK).Meets (D + 16) (Kraken.Labels.label! "fr_main"))
    (hacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
      (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV prelude3 HK).acc (xgJ5 a) e)
    (hpostT : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' ∗ FrFJ5 a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TIimc a) ∗ anyHeap) :
    ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE ConLecheX86.Text.Version26.code
      ConLecheX86.Text.Version26.rodata M E k0 k1 TIimc :=
  ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJE5MAT M E k0 k1 TIimc HK hpre hro hD fm
    hacc hpostT

noncomputable def frSideTJEAtAT [inst : XHost] {codeH : Program} {k0h k1h : Nat} {a₀ : CallArgs}
    {t₀ : MachineData} (M : CallArgs → ConLecheX86.Prove.F9.Top.TopModel) (E : ∀ a, (M a).I.G → Prop) (k0 k1 : Nat) {room : ConLecheX86.Model.Parse.Room} {D : Nat}
    (HK : hoistV.Img → hoistV.Img → Prop) (hpre : ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.FrPreJ5Stmt)
    (hro : Code ConLecheX86.Text.Version26.rodata k1)
    (hroH : Code ConLecheX86.Text.Version26.rodata k1h)
    (hdata : ∀ d ∈ ConLecheX86.Text.Version26.rodata, ConLecheX86.Check.isInstrDir d = false)
    {Q : Nat → Prop} (hX : inst = (ConLecheX86.Engine.xhostOf codeH ConLecheX86.Text.Version26.rodata k0h k1h a₀ t₀).narrow Q)
    (htab : ConLecheX86.Prove.F1.PgTables.TabAcc)
    (hdesc : ConLecheX86.Prove.F1.Desc.DescAcc)
    (hcls : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512)
    (h_nil : ∀ j, j < 16 → @ConLecheX86.Check.V2.ImageSet inst.toHost ConLecheX86.Text.Version26.code
      ConLecheX86.Text.Version26.rodata k0 k1 ((ConLecheX86.Prove.F1.PfNat.nilAddr.toNat + j) % 2 ^ 64))
    (h_pre : ∀ j, j < prelude3.length → @ConLecheX86.Check.V2.ImageSet inst.toHost
      ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1
      ((ConLecheX86.Prove.F10.FrMainC16.preA.toNat + j) % 2 ^ 64))
    (h_preLen : ∀ j, j < 8 → @ConLecheX86.Check.V2.ImageSet inst.toHost ConLecheX86.Text.Version26.code
      ConLecheX86.Text.Version26.rodata k0 k1 ((ConLecheX86.Prove.F10.FrMainC16.preLenA.toNat + j) % 2 ^ 64))
    (hD : D + 16 ≤ W_STACK_HI_SM - 8 - W_STACK_LO - ConLecheX86.Hand.Prove.F0.MasksLayout.RD_LOW)
    (fm : ∀ mp : MapAt, (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room
      hoistV prelude3 HK).Meets (D + 16) (Kraken.Labels.label! "fr_main"))
    (hpostT : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV prelude3 HK) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' ∗ FrFJ5 a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TIimc a) ∗ anyHeap) :
    ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE ConLecheX86.Text.Version26.code
      ConLecheX86.Text.Version26.rodata M E k0 k1 TIimc :=
  ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJEAtT M E k0 k1 HK hpre hro hD fm
    (ConLecheX86.F2.Compose.FrPost.HaccJ5M.hacc_xgJ5M (room := room) hroH hdata hX htab hdesc hcls h_nil h_pre h_preLen)
    hpostT

end ConLecheX86.F2.Compose.FrPost.FrSideTJEAt
