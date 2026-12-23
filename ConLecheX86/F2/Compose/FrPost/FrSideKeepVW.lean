import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2
import ConLecheX86.F2.Prove.F10.FrMainKeepVW
import ConLecheX86.F2.Prove.F1.Rn.StreamIn
import ConLecheX86.F2.Compose.Bridge.FrPreJ5Keep
import ConLecheX86.F2.Compose.Supply.FValueG
import ConLecheX86.F2.Compose.PinsF2MRest
import ConLecheX86.F2.Compose.Supply.PayRo
import ConLecheX86.F2.Compose.Supply.PayCallees
import ConLecheX86.F2.Compose.Supply.PayHppK
import ConLecheX86.F2.Compose.Supply.PayStream
import ConLecheX86.F2.Compose.Supply.PayHcellsF2
import ConLecheX86.F2.Compose.FrPost.HEPay
import ConLecheX86.F2.Compose.FrPost.FrMainPremJ5

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost RdOK)
open ConLecheX86.Check (CallArgs Code SliceOk)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc RO3 zbytes)
open ConLecheX86.F2.Prove.F9.ClCheckJoin (FrSideTJE FrSideJ)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.Compose.FrPost.FrMainBlockJ (sigC sigC_meets)

namespace ConLecheX86.F2.Compose.FrPost.FrSideKeepVW

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- **A side with its contract replaced** by `C'` on the same ghost type: `C'` met, with `S`'s pre, taking `S`'s
args and acc, giving `S`'s ends and res, its post entailing `S`'s post. -/
def reC [XHost] {code ro : Program} {M : CallArgs → TopModel} {E : ∀ a, (M a).I.G → Prop} {k0 k1 : Nat}
    {TI : CallArgs → SepProp} (S : FrSideTJE code ro M E k0 k1 TI) (C' : Contract S.side.FA)
    (hm : C'.Meets 0 (Kraken.Labels.label! "fr_main"))
    (hpre : ∀ x t, C'.pre x t = S.side.frC.pre x t)
    (hargs : ∀ x t, S.side.frC.args x t → C'.args x t)
    (hacc : ∀ x t, S.side.frC.acc x t → C'.acc x t)
    (hends : ∀ x t a s, C'.ends x t a s → S.side.frC.ends x t a s)
    (hres : ∀ x t s, C'.res x t s → S.side.frC.res x t s)
    (hpost : ∀ x t s, C'.post x t s ⊢ S.side.frC.post x t s) :
    FrSideTJE code ro M E k0 k1 TI where
  side :=
    { FA := S.side.FA
      frC := C'
      fr := hm
      frx := S.side.frx
      FrF := S.side.FrF
      fr_pre := fun a e h1 h2 h3 h4 h5 h6 h7 => by
        rw [hpre]
        exact S.side.fr_pre a e h1 h2 h3 h4 h5 h6 h7
      fr_args := fun a e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        hargs _ _ (S.side.fr_args a e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
      fr_acc := fun a e h1 h2 h3 h4 h5 h6 h7 h8 => hacc _ _ (S.side.fr_acc a e h1 h2 h3 h4 h5 h6 h7 h8)
      fr_ends := fun a e a' s h => S.side.fr_ends a e a' s (hends _ _ _ _ h)
      fr_post := fun a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hr hPA =>
        entails_trans (sepConj_mono_left (hpost _ _ _))
          (S.side.fr_post a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (hres _ _ _ hr) hPA) }
  fr_postT := fun a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hr hPA =>
    entails_trans (sepConj_mono_left (hpost _ _ _))
      (S.fr_postT a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (hres _ _ _ hr) hPA)

abbrev CMVW [XHost] (mp : MapAt) :
    Contract (ConLecheX86.F2.Prove.F10.FrMainC16.Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M)
      (ConLecheX86.F2.Prove.F1.PgView.lineFc mp.M.cStrbuf) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV × BitVec 64) :=
  withArea (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.frMainCTVW mp.M mp.M.cStrbuf (fun _ _ => true)
    ConLecheX86.F2.Prove.F10.HoistRoom.hoistV ConLecheX86.F2.Compose.Value.prelude3
    ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16) (712 + 16)

/-- `bi_init`'s contract with the literal word at the stronger view, at every map, every `i0` and every word `lr`
(`fr_main_meetsVW`'s binder). -/
def HbiV : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (m : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m).V.Img) (lr : BitVec 64),
    (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP m i0)) lr).Meets 48 (Kraken.Labels.label! "bi_init")

/-- `fr_reset_ids`'s contract at the stronger view, at every map and every `i0`, reservation 272. -/
def HrsV : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (m : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m).V.Img),
    (ConLecheX86.F2.Compose.Supply.ResetTwin.frResetTC
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m)
          (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP m i0)))).Meets 272
      (Kraken.Labels.label! "fr_reset_ids")

def HpaV : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (mp : MapAt) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) pre,
    (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.Twin.frParseCT
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M)
          (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP mp.M i0)))
      ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) (fun _ _ => true))).Meets 496
      (Kraken.Labels.label! "fr_parse")

def HrnV : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (mp : MapAt) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) pre,
    (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Rn.rnFrontCT
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M)
          (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP mp.M i0)))
      ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) (fun _ _ => true))).Meets 496
      (Kraken.Labels.label! "rn_front")

theorem fmVW (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) (hrnV : HrnV) [XHost]
    [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (mp : MapAt) :
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.frMainCTVW mp.M mp.M.cStrbuf (fun _ _ => true)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV ConLecheX86.F2.Compose.Value.prelude3
      ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16).Meets (712 + 16) (Kraken.Labels.label! "fr_main") :=
  ConLecheX86.F2.Prove.F10.FrMainC16.Keep.fr_main_meetsVW
    (Classical.choose_spec ConLecheX86.F2.Compose.Supply.PayRo.pay_hk)
    (D := 712) (dr := 272) (dp := 496) (dq := 712)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hbiV mp.M) (hrsV mp.M) (hpaV mp) (hrnV mp)
    ConLecheX86.F2.Compose.Supply.PayHppK.pay_hpp_closed
    ConLecheX86.F2.Compose.Supply.PayCallees.pay_hpn
    (ConLecheX86.F2.Compose.Supply.PayStream.pay_hstream_closed h64)
    (ConLecheX86.F2.Prove.F1.Rn.streamInOK_closed h64 _)

noncomputable def frSideRec2K (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) (hrnV : HrnV)
    (k0 k1 : Nat) [inst : XHost] [hh : HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (_hc : Code ConLecheX86.Text.Version14.code k0) (hr : Code ConLecheX86.Text.Version14.rodata k1) :
    FrSideTJE ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata
      (fun a => ConLecheX86.F2.Compose.Supply.HclImcMAt.MMi a) ConLecheX86.F2.Compose.PinsM.ERec2 k0 k1
      (fun a => ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :=
  ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2.withKeep
    (ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJEAtAT
      (codeH := ConLecheX86.Text.Version14.code)
      (k0h := (Classical.choose (ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2.hostWit (inst := inst))).1)
      (k1h := (Classical.choose (ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2.hostWit (inst := inst))).2.1)
      (a₀ := (Classical.choose (ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2.hostWit (inst := inst))).2.2.1)
      (t₀ := (Classical.choose (ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2.hostWit (inst := inst))).2.2.2)
      (fun a => ConLecheX86.F2.Compose.Supply.HclImcMAt.MMi a) ConLecheX86.F2.Compose.PinsM.ERec2 k0 k1
      (room := fun _ _ => true) (D := 712)
      ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16 ConLecheX86.F2.Compose.Bridge.FrPreJ5.fr_preJ5_stmt hr
      (Classical.choose_spec (ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2.hostWit (inst := inst))).1
      ConLecheX86.F2.Compose.Supply.PayRo.pay_hdata
      (Classical.choose_spec (ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2.hostWit (inst := inst))).2
      ConLecheX86.F2.Compose.Supply.PayRo.pay_htab ConLecheX86.F2.Compose.Supply.PayRo.pay_hdesc
      ConLecheX86.F2.Compose.Supply.PayRo.pay_hcls
      (ConLecheX86.F2.Compose.Supply.TwinApplyG.nil_imgF2 hr)
      (ConLecheX86.F2.Compose.Supply.TwinApplyG.pre_imgF2 hr)
      (ConLecheX86.F2.Compose.Supply.TwinApplyG.preLen_imgF2 hr)
      (by decide)
      (fun mp => ConLecheX86.F2.Prove.F10.FrMainC16.Keep.meets_twin_of_Q (fmVW h64 hbiV hrsV hpaV hrnV mp))
      (ConLecheX86.F2.Compose.PinsM.pay_hpostT_rec2M h64
        (by intro _ _ k0 k1; exact ConLecheX86.F2.Compose.FrPost.HEPay.hE_qAt h64)
        (ConLecheX86.F2.Compose.Supply.PayHcellsF2.pay_hcells_closed h64) k0 k1))
    ConLecheX86.F2.Compose.PinsM.Keep.KeepR
    (fun a e h14 h15 hsp hok hb hw _ => by
      dsimp only [ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJEAtAT,
        ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJEAtT,
        ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJE5MAT,
        ConLecheX86.F2.Compose.FrPost.FrSideTJEAt.frSideTJE5MT,
        ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5MT.frMainBlockJ5MT]
      rw [ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.frxM_ok hok,
        ConLecheX86.Compose.FrPost.FrMainBlockJ5M.sigC_pre_mk]
      show _ ⊢ (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.CM (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 712
        ⟨ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a, ConLecheX86.Prove.F9.ClCheck.Lof a,
          ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok⟩).pre
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
        (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a)
      exact ConLecheX86.F2.Compose.Bridge.FrPreJ5.fr_preJ5K_stmt (712 + 16) a e
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) hb hok hw h14 h15 hsp
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).ids
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).wi
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).o
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).hi
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).i0
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).pa
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).pl
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).c0
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).d0
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).bimg
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).bhs
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).bbt
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).bbf
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_vi a)
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).tb
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).pb
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).inA
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5_ok a).inB
        (ConLecheX86.F2.Compose.FrPost.FrMainPremJ5.hdup_c3 hr)
        (ConLecheX86.F2.Compose.FrPost.FrMainPremJ5.hrc_c3 hr a)
        (ConLecheX86.F2.Compose.FrPost.FrMainPremJ5.hdeps_c3 hr a)
        (ConLecheX86.F2.Compose.FrPost.FrMainPremJ5.hfrro_c3 hr a))

noncomputable def frSideRec2VW (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) (hrnV : HrnV)
    (k0 k1 : Nat) [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (hc : Code ConLecheX86.Text.Version14.code k0) (hr : Code ConLecheX86.Text.Version14.rodata k1) :
    FrSideTJE ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata
      (fun a => ConLecheX86.F2.Compose.Supply.HclImcMAt.MMi a) ConLecheX86.F2.Compose.PinsM.ERec2 k0 k1
      (fun a => ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :=
  reC (frSideRec2K h64 hbiV hrsV hpaV hrnV k0 k1 hc hr) (sigC CMVW)
    (sigC_meets (fun mp => meets_area (fmVW h64 hbiV hrsV hpaV hrnV mp)))
    (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ h => h)
    (by
      rintro ⟨mp, y, lo⟩ t s
      exact sepConj_mono_left (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.frMainCTQ_post_le y t s))

/-- The side's ghost is the twin side's, `frxM`. -/
theorem frSideRec2VW_frx (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) (hrnV : HrnV)
    (k0 k1 : Nat) [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (hc : Code ConLecheX86.Text.Version14.code k0) (hr : Code ConLecheX86.Text.Version14.rodata k1) :
    (frSideRec2VW h64 hbiV hrsV hpaV hrnV k0 k1 hc hr).side.frx = ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.frxM :=
  rfl

/-- The side's frame is `FrFJ5 a ∗ KeepR a`. -/
theorem frSideRec2VW_FrF (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) (hrnV : HrnV)
    (k0 k1 : Nat) [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (hc : Code ConLecheX86.Text.Version14.code k0) (hr : Code ConLecheX86.Text.Version14.rodata k1) (a : CallArgs) :
    (frSideRec2VW h64 hbiV hrsV hpaV hrnV k0 k1 hc hr).side.FrF a =
      (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a) :=
  rfl

end ConLecheX86.F2.Compose.FrPost.FrSideKeepVW
