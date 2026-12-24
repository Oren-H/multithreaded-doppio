import ConLecheX86.F2.Compose.PinsF2MPlaced
import ConLecheX86.F2.Compose.FrPost.PostBack
import ConLecheX86.F2.Compose.FrPost.HEPay
import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.PinsF2MAreas
import ConLecheX86.F2.Compose.PinsF2MHostTie
import ConLecheX86.F2.Prove.F10.FrMainKeepVW
import ConLecheX86.F2.Compose.PinsF2MHostTieText
import ConLecheX86.F2.Compose.PinsF2MStackK
import ConLecheX86.F2.Compose.PinsF2MHsxText
import ConLecheX86.F2.Compose.PinsF2MRest

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontOutE FrontGhost)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.PinsM (ERec2 PinE2 qOf154_pinAreaM)
open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw KeepR)
open ConLecheX86.F2.Prove.F0.LayoutMap (areas topAreas)

/-! ## 1. The absorption step at `K` -/

section L1

open ConLecheX86.Prove.F9.Decl (Iface Cells OrderCells StackCells AccD DeclShape RecsV)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args Out frMainC)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ postCellsN FrontPureJ)
open ConLecheX86.F2.Compose.FrPostM.HalfMT (XT)
open ConLecheX86.F2.Prove.F10.FrMainC16.Twin (frMainCT)

namespace ConLecheX86.F2.Compose.PinsM.ChainK

variable [XHost]

theorem fr_post_jc5TET_SK {code ro : Program} {k0 k1 : Nat} (Rg : BitVec 64 → HeapCell → Prop)
    (M : CallArgs → TopModel)
    (E : ∀ a, FrontGhost (M a).I → Prop)
    {T : BiTabs} {F : F2.Prove.F1.PgView.RestFam} {room : ConLecheX86.Model.Parse.Room}
    {H : F2.Prove.F10.Prep.HoistSpec} {preB : List (BitVec 8)} {D : Nat} (HK : H.Img → H.Img → Prop) (a : CallArgs)
    (x : Args T F H)
    (K : Contract (Args T F H)) (BK : Out T F H → Prop)
    (hK : ∀ t s : MachineData, K.post x t s ⊢
      ∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g t.regs.r14.toBitVec
          t.regs.r15.toBitVec ∧ BK g⌝ ∗
        postCellsJ preB x g t.regs.r14.toBitVec t.regs.r15.toBitVec)
    (qOf : Out T F H → FrontGhost (M a).I)
    (hq : ∀ g, FrCallJ code ro k0 k1 a →
      postFactsJ room preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) → FrontPureJ M a (qOf g))
    (hE : ∀ g, FrCallJ code ro k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) → BK g → E a (qOf g))
    (hcells : ∀ g, FrCallJ code ro k0 k1 a →
      postFactsJ room preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      postCellsN preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) ∗ FrFJ5 a ⊢
        ((Cells (M a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (qOf g).d (qOf g).σ0 (qOf g).g0 ∗
            OrderCells (Wof a) (qOf g).ob (qOf g).os) ∗ XT H (Wof a) g.ids g.hi) ∗ anyHeap)
    (hsupp : ∀ g, FrCallJ code ro k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      BK g →
      Supp Rg
        (Cells (M a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (qOf g).d (qOf g).σ0 (qOf g).g0 ∗
          OrderCells (Wof a) (qOf g).ob (qOf g).os))
    (hsx : ∀ g, FrCallJ code ro k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      Supp Rg (XT H (Wof a) g.ids g.hi))
    (hst : ∀ e : MachineData, FrCallJ code ro k0 k1 a →
      e.regs.rsp.toBitVec = F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      Supp Rg (StackCells (F2.Prove.F9.ClCheck.ELM.lo a) e)) :
    ∀ (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc code ro k0 k1 a →
      (withArea K (D + 16)).res (x, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea K (D + 16)).post (x, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' ∗ FrFJ5 a ⊢
        SupportedIn Rg
          (ConLecheX86.F2.Entries.FrontOutQ (M a).I (E a) a.b a.pb (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)
              (F2.Prove.F9.ClCheck.ELM.lo a) e ∗
            (∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g (Wof a)
              (F2.Prove.F9.ClCheck.ELM.B a)⌝ ∗
              XT H (Wof a) g.ids g.hi)) ∗ anyHeap := by
  intro e e' h14 h15 hsp hok hboot hinp hpin hwork hbsz hlen hgr _hres hPA
  have hc : FrCallJ code ro k0 k1 a := ⟨hok, hboot, hinp, hpin, hwork, hbsz, hlen, hgr, hPA⟩
  show (K.post x e e' ∗ StackCells (ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e) ∗ FrFJ5 a ⊢ _
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (hK e e'))) ?_
  rw [h14, h15]
  refine entails_trans (sepConj_mono_left ConLecheX86.F2.Compose.FrPost.PostBack.post_back) ?_
  refine entails_trans (ConLecheX86.F2.Compose.PinsM.Supp.absorb_exPTE_S Rg (E a)
    (fun g => ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g (Wof a)
      (F2.Prove.F9.ClCheck.ELM.B a) ∧ BK g)
    (fun g => postCellsN preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a))
    (fun g => XT H (Wof a) g.ids g.hi)
    (FrFJ5 a) qOf (fun g hg => hq g hc (ConLecheX86.F2.Compose.Supply.PostFactsT.facts_landed hg.1))
    (fun g hg => hE g hc hg.1 hg.2)
    (fun g hg => hcells g hc (ConLecheX86.F2.Compose.Supply.PostFactsT.facts_landed hg.1))
    (fun g hg => hsupp g hc hg.1 hg.2)
    (fun g hg => hsx g hc hg.1)
    (hst e hc hsp)) ?_
  exact sepConj_mono_left (ConLecheX86.F2.Compose.PinsM.Supp.supportedIn_mono (sepConj_mono_right
    (sepExists_elim fun g => pure_elim fun hg => entails_trans (pure_intro hg.1) (fun _ hh => ⟨g, hh⟩))))

/-- **`K`'s post in `withArea` entails the twin's**: the pure block loses `BK`. -/
theorem post_weakK {T : BiTabs} {F : F2.Prove.F1.PgView.RestFam} {room : ConLecheX86.Model.Parse.Room}
    {H : F2.Prove.F10.Prep.HoistSpec} {preB : List (BitVec 8)} {HK : H.Img → H.Img → Prop}
    (K : Contract (Args T F H)) (BK : Out T F H → Prop) (x : Args T F H)
    (hK : ∀ t s : MachineData, K.post x t s ⊢
      ∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room preB HK x g t.regs.r14.toBitVec
          t.regs.r15.toBitVec ∧ BK g⌝ ∗
        postCellsJ preB x g t.regs.r14.toBitVec t.regs.r15.toBitVec)
    (D : Nat) (lo : BitVec 64) (e e' : MachineData) (Fr : SepProp) :
    (withArea K D).post (x, lo) e e' ∗ Fr ⊢ (withArea (frMainCT T F room H preB HK) D).post (x, lo) e e' ∗ Fr := by
  show (K.post x e e' ∗ _) ∗ Fr ⊢ ((frMainCT T F room H preB HK).post x e e' ∗ _) ∗ Fr
  refine sepConj_mono_left (sepConj_mono_left ?_)
  rw [ConLecheX86.F2.Compose.Supply.PostFactsT.frMainCT_post_eq]
  refine entails_trans (hK e e') ?_
  exact sepExists_elim fun g => pure_elim fun hg => entails_trans (pure_intro hg.1) (fun _ hh => ⟨g, hh⟩)

end ConLecheX86.F2.Compose.PinsM.ChainK

end L1

/-! ## 2. `hpostEAt` and `hpostT_at` at `K` -/

section L2

open ConLecheX86.Check (Code)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.Decl (Cells OrderCells)
open ConLecheX86.Prove.F9.ClCheck (Lof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args Out frMainC)
open ConLecheX86.F2.Prove.F10.FrMainC16.Twin (frMainCT)
open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hiKeep16)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.F2.Compose.Value (prelude3)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ postCellsN FrontPureJ)
open ConLecheX86.F2.Compose.FrPostM.HalfMT (XT)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf mapAtOf_M)
open ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc (TIimc)
open ConLecheX86.F2.Compose.FrPost.HqJ5At (imAtAt QJSAt)

namespace ConLecheX86.F2.Compose.PinsM.ChainK

variable [XHost]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem hpostEAt_SK (M : CallArgs → ConLecheX86.Prove.F9.Top.TopModel) (E : ∀ a, FrontGhost (M a).I → Prop) (k0 k1 : Nat)
    (Rg : CallArgs → BitVec 64 → HeapCell → Prop)
    {room : ConLecheX86.Model.Parse.Room} {D : Nat}
    (qOf : ∀ a : CallArgs,
      Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV →
        FrontGhost (M a).I)
    (K : ∀ a : CallArgs,
      Contract (Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV))
    (BK : ∀ a : CallArgs,
      Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV → Prop)
    (hK : ∀ (a : CallArgs) (t s : MachineData), (K a).post (xgJ5 a) t s ⊢
      ∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room prelude3 hiKeep16 (xgJ5 a) g
          t.regs.r14.toBitVec t.regs.r15.toBitVec ∧ BK a g⌝ ∗
        postCellsJ prelude3 (xgJ5 a) g t.regs.r14.toBitVec t.regs.r15.toBitVec)
    (hq : ∀ (a : CallArgs) g, FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      postFactsJ room prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      FrontPureJ M a (qOf a g))
    (hE : ∀ (a : CallArgs) g, FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room prelude3 hiKeep16 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g → E a (qOf a g))
    (hcells : ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      postFactsJ room prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      postCellsN prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) ∗ FrFJ5 a ⊢
        ((Cells (M a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (qOf a g).d (qOf a g).σ0
              (qOf a g).g0 ∗
            OrderCells (Wof a) (qOf a g).ob (qOf a g).os) ∗ XT hoistV (Wof a) g.ids g.hi) ∗ anyHeap)
    (hsupp : ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room prelude3 hiKeep16 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (Rg a)
        (Cells (M a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (qOf a g).d (qOf a g).σ0 (qOf a g).g0 ∗
          OrderCells (Wof a) (qOf a g).ob (qOf a g).os))
    (hsx : ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT room prelude3 hiKeep16 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      Supp (Rg a)
        (XT hoistV (Wof a) g.ids g.hi))
    (hst : ∀ (a : CallArgs) (e : MachineData),
      FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      e.regs.rsp.toBitVec = F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      Supp (Rg a) (ConLecheX86.Prove.F9.Decl.StackCells (F2.Prove.F9.ClCheck.ELM.lo a) e)) :
    ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      (withArea (K a) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (K a) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' ∗
          FrFJ5 a ⊢
        SupportedIn (Rg a)
          (ConLecheX86.F2.Entries.FrontOutQ (M a).I (E a) a.b a.pb (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)
            (F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TIimc a) ∗ anyHeap := by
  intro a e e' h14 h15 hsp hok hboot hinp hpin hwork hbsz hlen hgr hres hPA
  refine entails_trans
    (fr_post_jc5TET_SK (D := D) (Rg a) M (fun a => E a) hiKeep16 a (xgJ5 a) (K a) (BK a) (hK a) (qOf a)
      (fun g => hq a g) (fun g => hE a g) (fun g => hcells a g) (fun g => hsupp a g) (fun g => hsx a g) (hst a)
      e e' h14 h15 hsp hok hboot hinp hpin hwork hbsz hlen hgr hres hPA) ?_
  refine entails_trans (sepConj_mono_left (ConLecheX86.F2.Compose.PinsM.Supp.supportedIn_mono (sepConj_mono_right
    (ConLecheX86.F2.Compose.Supply.PartHpostT.room_of_facts (room := room) a hok)))) ?_
  exact ConLecheX86.F2.Compose.PinsM.Supp.supportedIn_merge_any _ _

theorem hpostT_at_SK (h64 : System.Platform.numBits = 64) {k0 k1 : Nat} {D : Nat}
    (Rg : CallArgs → BitVec 64 → HeapCell → Prop)
    (E : ∀ a : CallArgs, FrontGhost (MMi a).I → Prop)
    (p1 : ∀ {L2 : ConLecheX86.Model.Lim2}, ConLecheX86.F2.Compose.FrPost.HqJ5.FrontPureMS (L2 := L2))
    (p2 : ConLecheX86.F2.Compose.FrPost.HqJ5.AccWJS ConLecheX86.Text.Version29.code
      ConLecheX86.Text.Version29.rodata k0 k1)
    (p3 : ConLecheX86.F2.Compose.FrPost.HqJ5.LoJS ConLecheX86.Text.Version29.code
      ConLecheX86.Text.Version29.rodata k0 k1)
    (p4 : ConLecheX86.F2.Compose.FrPost.HqJ5.ObJS ConLecheX86.Text.Version29.code
      ConLecheX86.Text.Version29.rodata k0 k1)
    (p6 : ConLecheX86.F2.Compose.FrPost.HqJ5.HdbJS)
    (p7 : ConLecheX86.F2.Compose.FrPost.HqJ5.Hord32JS)
    (p8 : ConLecheX86.F2.Compose.FrPost.HqJ5.Hlen32JS)
    (qOf : ∀ a : CallArgs,
      F2.Prove.F10.FrMainC16.Out
        (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
        (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf)
        F2.Prove.F10.HoistRoom.hoistV → FrontGhost (MMi a).I)
    (K : ∀ a : CallArgs,
      Contract (Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV))
    (BK : ∀ a : CallArgs,
      Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV → Prop)
    (hK : ∀ (a : CallArgs) (t s : MachineData), (K a).post (xgJ5 a) t s ⊢
      ∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) prelude3 hiKeep16
          (xgJ5 a) g t.regs.r14.toBitVec t.regs.r15.toBitVec ∧ BK a g⌝ ∗
        postCellsJ prelude3 (xgJ5 a) g t.regs.r14.toBitVec t.regs.r15.toBitVec)
    (hQ : ∀ (a : CallArgs) (_hok : ElOK a) g,
      QJSAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size
        (F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M)
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g a
        (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At
          (F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M) a g) (qOf a g))
    (hlaid : ∀ (a : CallArgs) g, FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      postFactsJ (fun _ _ => true) prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.Model.Store.Laid (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (L2 := (mapAtOf a).M.lim2 a.b.size)
        (F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M) a g).rs.store
        ((qOf a g).g0 : F2.Prove.F9.IfaceWhole.DG (F2.Compose.ValueM.outerAt ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw)).w.img.us)
    (hE : ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) prelude3 hiKeep16 (xgJ5 a) g (Wof a)
        (F2.Prove.F9.ClCheck.ELM.B a) → BK a g → E a (qOf a g))
    (hcells : ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      postFactsJ (fun _ _ => true) prelude3 (xgJ5 a) g (Wof a)
        (F2.Prove.F9.ClCheck.ELM.B a) →
      postCellsN prelude3 (xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) ∗ FrFJ5 a ⊢
        ((Cells (MMi a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (qOf a g).d (qOf a g).σ0
                (qOf a g).g0 ∗
              OrderCells (Wof a) (qOf a g).ob (qOf a g).os) ∗
            ConLecheX86.F2.Compose.FrPostM.HalfMT.XT hoistV (Wof a) g.ids g.hi) ∗
          anyHeap)
    (hsupp : ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) prelude3 hiKeep16 (xgJ5 a) g (Wof a)
        (F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (Rg a)
        (Cells (MMi a).I (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (qOf a g).d (qOf a g).σ0 (qOf a g).g0 ∗
          OrderCells (Wof a) (qOf a g).ob (qOf a g).os))
    (hsx : ∀ (a : CallArgs) g,
      FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) prelude3 hiKeep16 (xgJ5 a) g (Wof a)
        (F2.Prove.F9.ClCheck.ELM.B a) →
      Supp (Rg a)
        (ConLecheX86.F2.Compose.FrPostM.HalfMT.XT hoistV (Wof a) g.ids g.hi))
    (hst : ∀ (a : CallArgs) (e : MachineData),
      FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      e.regs.rsp.toBitVec = F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      Supp (Rg a) (ConLecheX86.Prove.F9.Decl.StackCells (F2.Prove.F9.ClCheck.ELM.lo a) e)) :
    ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a →
      (withArea (K a) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (K a) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e e' ∗ FrFJ5 a ⊢
        SupportedIn (Rg a)
          (ConLecheX86.F2.Entries.FrontOutQ (MMi a).I (E a) a.b a.pb (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)
            (F2.Prove.F9.ClCheck.ELM.lo a) e ∗
            ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc.TIimc a) ∗ anyHeap :=
  hpostEAt_SK (D := D) (fun a => MMi a) E k0 k1 Rg qOf K BK hK
    (ConLecheX86.F2.Compose.FrPost.HpostTAt.hq_at h64 p1 p2 p3 p4 p6 p7 p8 qOf hQ hlaid) hE hcells hsupp hsx hst

end ConLecheX86.F2.Compose.PinsM.ChainK

end L2

/-! ## 3. At `ERec2`, the twin ghost and the call's region -/

namespace ConLecheX86.F2.Compose.PinsM.ChainK

theorem pay_hpostT_rec2M_SK (h64 : System.Platform.numBits = 64)
    (Rg : ∀ [XHost], Nat → Nat → CallArgs → BitVec 64 → HeapCell → Prop)
    (K : ∀ [XHost] (a : CallArgs), Contract (ConLecheX86.F2.Prove.F10.FrMainC16.Args
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV))
    (BK : ∀ [XHost] (a : CallArgs), ConLecheX86.F2.Prove.F10.FrMainC16.Out
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV → Prop)
    (hK : ∀ [XHost] (a : CallArgs) (t s : MachineData),
      (K a).post (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) t s ⊢
        ∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
            ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g t.regs.r14.toBitVec t.regs.r15.toBitVec ∧ BK a g⌝ ∗
          ConLecheX86.F2.Compose.FrPost.PostJ.postCellsJ ConLecheX86.F2.Compose.Value.prelude3
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g t.regs.r14.toBitVec t.regs.r15.toBitVec)
    (hE : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.HpostTAtE.Etwin a
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)
    (hPl : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g → PlacedQ a (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g))
    (hcells : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.PostJ.postCellsN ConLecheX86.F2.Compose.Value.prelude3
          (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
          ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
        (((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
                (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
              ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os)) ∗
            ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
              g.ids g.hi) ∗
          anyHeap)
    (hsupp : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 → ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (Rg k0 k1 a)
        (ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
            (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
          ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os))
    (hsx : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 → ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      Supp (Rg k0 k1 a)
        (ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
          g.ids g.hi))
    (hst : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat) (a : CallArgs) (e : MachineData),
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      Supp (Rg k0 k1 a)
        (ConLecheX86.Prove.F9.Decl.StackCells (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e))
 :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 →
      ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
        e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
        e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
        ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → ConLecheX86.Prove.F9.ClCheck.BootOK a →
        ConLecheX86.Check.SliceOk a.inp a.b.size →
        a.pb.size < 2 ^ 64 → ConLecheX86.Check.SliceOk a.work a.wlen →
        a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
        ConLecheX86.Prove.F9.ClCheck.GrantAcc ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
          k0 k1 a →
        (ConLecheX86.Compose.Bridge.withArea (K a) (712 + 16)).res
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' →
        ConLecheX86.Hand.Own.PinCells.PinsAt a →
        (ConLecheX86.Compose.Bridge.withArea (K a) (712 + 16)).post
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' ∗
            ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
          SupportedIn (Rg k0 k1 a)
            (ConLecheX86.F2.Entries.FrontOutQ (MMi a).I (ERec2Q a)
              a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
              ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc.TIimc a) ∗ anyHeap := by
  intro inst hh k0 k1 hC0 hC1
  exact hpostT_at_SK (k0 := k0) (k1 := k1) (D := 712) h64 (fun a => Rg k0 k1 a)
    (fun a => ERec2Q a)
    ConLecheX86.F2.Compose.FrPost.PureM.front_pureMS
    (ConLecheX86.F2.Compose.FrPost.HqClosed.accWJS _ _ _ _)
    (ConLecheX86.F2.Compose.FrPost.LoJ.loJ _ _ _ _)
    (ConLecheX86.F2.Compose.FrPost.PartObJS.obJS _ _ _ _)
    ConLecheX86.F2.Compose.FrPost.HdbJ.hdb_JS
    ConLecheX86.F2.Compose.FrPost.Hord32J.hord32JS
    ConLecheX86.F2.Compose.FrPost.PartHlen32JS.hlen32JS
    ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154
    (fun a => K a) (fun a => BK a) (fun a => hK a)
    ConLecheX86.F2.Compose.FrPost.HpostTAtQ.hQ154
    (ConLecheX86.F2.Compose.FrPost.HEPay.laid_qAt h64)
    (fun a g hc hf hb => ⟨⟨⟨@hE inst hh k0 k1 a g hc (ConLecheX86.F2.Compose.Supply.PostFactsT.facts_landed hf), ConLecheX86.F2.Compose.Pins.qOf154_pinM a g⟩,
      qOf154_pinAreaM a g⟩, @hPl inst hh k0 k1 a g hc hf hb⟩)
    (@hcells inst hh k0 k1) (@hsupp inst hh k0 k1 hC0 hC1) (@hsx inst hh k0 k1 hC0 hC1) (@hst inst hh k0 k1)

theorem fr_post2_rec2M_K (h64 : System.Platform.numBits = 64)
    (K : ∀ [XHost] (a : CallArgs), Contract (ConLecheX86.F2.Prove.F10.FrMainC16.Args
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV))
    (BK : ∀ [XHost] (a : CallArgs), ConLecheX86.F2.Prove.F10.FrMainC16.Out
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV → Prop)
    (hK : ∀ [XHost] (a : CallArgs) (t s : MachineData),
      (K a).post (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) t s ⊢
        ∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
            ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g t.regs.r14.toBitVec t.regs.r15.toBitVec ∧ BK a g⌝ ∗
          ConLecheX86.F2.Compose.FrPost.PostJ.postCellsJ ConLecheX86.F2.Compose.Value.prelude3
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g t.regs.r14.toBitVec t.regs.r15.toBitVec)
    (hE : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.HpostTAtE.Etwin a
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)
    (hPl : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g → PlacedQ a (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g))
    (hcells : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.PostJ.postCellsN ConLecheX86.F2.Compose.Value.prelude3
          (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
          ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
        (((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
                (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
              ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os)) ∗
            ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
              g.ids g.hi) ∗
          anyHeap)
    (hsupp : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 → ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (ConLecheX86.F2.Compose.PinsM.Keep.RgKw ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
        (ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
            (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
          ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os))
    (hsx : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 → ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      Supp (ConLecheX86.F2.Compose.PinsM.Keep.RgKw ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
        (ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
          g.ids g.hi))
    (hst : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat) (a : CallArgs) (e : MachineData),
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      Supp (ConLecheX86.F2.Compose.PinsM.Keep.RgKw ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
        (ConLecheX86.Prove.F9.Decl.StackCells (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e))
 :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 →
      ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
        e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
        e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
        ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → ConLecheX86.Prove.F9.ClCheck.BootOK a →
        ConLecheX86.Check.SliceOk a.inp a.b.size →
        a.pb.size < 2 ^ 64 → ConLecheX86.Check.SliceOk a.work a.wlen →
        a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
        ConLecheX86.Prove.F9.ClCheck.GrantAcc ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
          k0 k1 a →
        (ConLecheX86.Compose.Bridge.withArea (K a) (712 + 16)).res
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' →
        ConLecheX86.Hand.Own.PinCells.PinsAt a →
        (ConLecheX86.Compose.Bridge.withArea (K a) (712 + 16)).post
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' ∗
            (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ KeepR a) ⊢
          SupportedIn (RegionCell ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
            (ConLecheX86.F2.Entries.FrontOutQ (MMi a).I (ERec2Q a)
              a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
              ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc.TIimc a) ∗
            ConLecheX86.F2.Compose.C.KeepCells a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ anyHeap := by
  intro inst hh k0 k1 hC0 hC1 a e e' h14 h15 hsp hok hboot hinp hpin hwork hbsz hlen hgr hres hPA
  have hJ := pay_hpostT_rec2M_SK h64
    (fun k0 k1 a => RgKw ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
    K BK hK hE hPl hcells hsupp hsx hst k0 k1 hC0 hC1 a e e' h14 h15 hsp hok hboot hinp hpin hwork hbsz hlen hgr hres hPA
  have s1 := ConLecheX86.F2.Compose.PinsM.Keep.extract_exactC (ConLecheX86.F2.Compose.PinsM.Keep.exact_pt64 _ _)
    (ConLecheX86.F2.Compose.PinsM.Keep.avoid_rgKw1 _) hJ
    (entails_trans (post_weakK (K a) (BK a) _ (hK a) _ _ e e' _)
      (ConLecheX86.F2.Compose.PinsM.Keep.post_fixed1 _ _ _ _ _ _ (Wof a) a.inp h14 rfl))
  have s1' := entails_trans s1 (Entails.of_eq (sepConj_assoc _ _ _).symm)
  have s2 := ConLecheX86.F2.Compose.PinsM.Keep.extract_exactC (ConLecheX86.F2.Compose.PinsM.Keep.exact_pt64 _ _)
    (ConLecheX86.F2.Compose.PinsM.Keep.avoidC_sepConj (ConLecheX86.F2.Compose.PinsM.Keep.avoid_rgKw2 _)
      (ConLecheX86.F2.Compose.PinsM.Keep.avoidC_of_avoidK (ConLecheX86.F2.Compose.PinsM.Keep.avoid_pt64_pt64 _ _ _ _
        (ConLecheX86.F2.Compose.PinsM.Keep.apart_1408_520 (Wof a))))) s1'
    (entails_trans (post_weakK (K a) (BK a) _ (hK a) _ _ e e' _)
      (ConLecheX86.F2.Compose.PinsM.Keep.post_fixed2 _ _ _ _ _ _ (Wof a) a.b.size h14
        (ConLecheX86.F2.Entries.BridgeProof.bytesOf_length a.b)))
  refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
  refine entails_trans (sepConj_mono_left s2) ?_
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left
    (ConLecheX86.F2.Compose.PinsM.Keep.supportedIn_weaken
      (Q' := RegionCell ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
      (fun x c h => h.1))))) ?_
  rw [← ConLecheX86.F2.Compose.PinsM.Keep.keep_split a]
  exact Entails.of_eq (by ac_rfl)

theorem fr_post2_rec2M_CK (h64 : System.Platform.numBits = 64)
    (K : ∀ [XHost] (a : CallArgs), Contract (ConLecheX86.F2.Prove.F10.FrMainC16.Args
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV))
    (BK : ∀ [XHost] (a : CallArgs), ConLecheX86.F2.Prove.F10.FrMainC16.Out
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV → Prop)
    (hK : ∀ [XHost] (a : CallArgs) (t s : MachineData),
      (K a).post (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) t s ⊢
        ∃∗ g, ⌜ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
            ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g t.regs.r14.toBitVec t.regs.r15.toBitVec ∧ BK a g⌝ ∗
          ConLecheX86.F2.Compose.FrPost.PostJ.postCellsJ ConLecheX86.F2.Compose.Value.prelude3
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g t.regs.r14.toBitVec t.regs.r15.toBitVec)
    (hE : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.HpostTAtE.Etwin a
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)
    (hPl : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g → PlacedQ a (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g))
    (hcells : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.PostJ.postCellsN ConLecheX86.F2.Compose.Value.prelude3
          (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
          ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
        (((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
                (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
              ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os)) ∗
            ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
              g.ids g.hi) ∗
          anyHeap)
    (hsupp : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 → ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (ConLecheX86.F2.Compose.PinsM.Keep.RgKw ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
        (ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
            (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
          ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os))
 :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 →
      ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
        e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
        e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
        ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → ConLecheX86.Prove.F9.ClCheck.BootOK a →
        ConLecheX86.Check.SliceOk a.inp a.b.size →
        a.pb.size < 2 ^ 64 → ConLecheX86.Check.SliceOk a.work a.wlen →
        a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
        ConLecheX86.Prove.F9.ClCheck.GrantAcc ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
          k0 k1 a →
        (ConLecheX86.Compose.Bridge.withArea (K a) (712 + 16)).res
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' →
        ConLecheX86.Hand.Own.PinCells.PinsAt a →
        (ConLecheX86.Compose.Bridge.withArea (K a) (712 + 16)).post
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' ∗
            (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ KeepR a) ⊢
          SupportedIn (RegionCell ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
            (ConLecheX86.F2.Entries.FrontOutQ (MMi a).I (ERec2Q a)
              a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
              ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc.TIimc a) ∗
            ConLecheX86.F2.Compose.C.KeepCells a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ anyHeap :=
  fr_post2_rec2M_K h64 K BK hK hE hPl hcells hsupp
    (fun k0 k1 hC0 hC1 a g hc hf => ConLecheX86.F2.Compose.PinsM.Hsx.hsx_of k0 k1 a hc.2.1
      (ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hc.1 hc.2.1 hc.2.2.2.2.1
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).nmap (4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cIdmap) (ConLecheX86.F2.Compose.PinsM.Areas.off_ge hc.1).1 (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true]))
      (ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hc.1 hc.2.1 hc.2.2.2.2.1
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).lmap (4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cIdmap) (ConLecheX86.F2.Compose.PinsM.Areas.off_ge hc.1).2.1 (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true]))
      (ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hc.1 hc.2.1 hc.2.2.2.2.1
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).emap (4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cIdmap) (ConLecheX86.F2.Compose.PinsM.Areas.off_ge hc.1).2.2.1 (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true]))
      (fun x b hx => ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hc.1 hc.2.1 hc.2.2.2.2.1
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).hoistix (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cHoistix (ConLecheX86.F2.Compose.PinsM.Areas.off_ge hc.1).2.2.2 (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true]) x b (by
          have hl : (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).hi.area.length = (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cHoistix := by
            show (List.replicate (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cHoistix (0#8 : BitVec 8)).length = _
            simp
          rw [hl] at hx; exact hx))
      (ConLecheX86.F2.Compose.PinsM.HostTie.hdeps_of_code k0 k1 hC0 hC1 a hc) g hf)
    (fun k0 k1 a e hc hsp => ConLecheX86.F2.Compose.PinsM.Keep.supp_weakenQ
      (fun x c h => ConLecheX86.F2.Compose.PinsM.Keep.rgKw_of_rgK x c h)
      (ConLecheX86.F2.Compose.PinsM.StackK.stack_rgK k0 k1 a e hc hsp))

theorem fr_post2_rec2M_VW (h64 : System.Platform.numBits = 64)
    (hE : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.HpostTAtE.Etwin a
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)
    (hcells : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.PostJ.postCellsN ConLecheX86.F2.Compose.Value.prelude3
          (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
          ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
        (((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
                (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
              ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os)) ∗
            ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
              g.ids g.hi) ∗
          anyHeap)
    (hsupp : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 → ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi g.vi ∧
        ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.BaseKeep (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi g.wi) →
      Supp (ConLecheX86.F2.Compose.PinsM.Keep.RgKw ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
        (ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
            (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
          ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os))
 :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version29.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version29.rodata k1 →
      ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
        e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
        e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
        ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → ConLecheX86.Prove.F9.ClCheck.BootOK a →
        ConLecheX86.Check.SliceOk a.inp a.b.size →
        a.pb.size < 2 ^ 64 → ConLecheX86.Check.SliceOk a.work a.wlen →
        a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
        ConLecheX86.Prove.F9.ClCheck.GrantAcc ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
          k0 k1 a →
        (ConLecheX86.Compose.Bridge.withArea (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.frMainCTVW (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf
            (fun _ _ => true) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV ConLecheX86.F2.Compose.Value.prelude3
            ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16) (712 + 16)).res
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' →
        ConLecheX86.Hand.Own.PinCells.PinsAt a →
        (ConLecheX86.Compose.Bridge.withArea (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.frMainCTVW (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf
            (fun _ _ => true) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV ConLecheX86.F2.Compose.Value.prelude3
            ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16) (712 + 16)).post
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' ∗
            (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ KeepR a) ⊢
          SupportedIn (RegionCell ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
            (ConLecheX86.F2.Entries.FrontOutQ (MMi a).I (ERec2Q a)
              a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
              ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc.TIimc a) ∗
            ConLecheX86.F2.Compose.C.KeepCells a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ anyHeap :=
  fr_post2_rec2M_CK h64
    (fun a => ConLecheX86.F2.Prove.F10.FrMainC16.Keep.frMainCTVW (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf
            (fun _ _ => true) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV ConLecheX86.F2.Compose.Value.prelude3
            ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16)
    (fun a g => ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi g.vi ∧
      ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.BaseKeep (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi g.wi)
    (fun _ _ _ _ hh => hh) hE (fun k0 k1 a g hc hf hb => placed_qAt k0 k1 a g hc hf hb) hcells hsupp

end ConLecheX86.F2.Compose.PinsM.ChainK
