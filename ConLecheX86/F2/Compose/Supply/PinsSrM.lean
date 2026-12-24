import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F11.DpinsLemmas
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.MakerStrM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.NameNodup
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Store.GenChunkMkFull2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F11.StreamRecsECText
import ConLecheX86.F2.Prove.Store.MkNStr2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Supply.PinsSrM

theorem resSlots_wholeM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F11.Pins.ResSlots (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) := by
  intro fe st hs hok
  have hp : ConLecheX86.Prove.F9.Pin.PinsOK st hs := hok.bi
  refine ⟨hp.1, fun i hi => ?_⟩
  rw [← ConLecheX86.F2.Prove.F11.Pins.resWk_getD_idx i hi, ← ConLecheX86.F2.Prove.F11.Pins.resWk_getD_name i hi]
  exact ConLecheX86.Prove.F9.PinsB.pins_wk hp _

theorem pins_atM [XHost] {ro : Program}
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (pinsEC : (T : ConLecheX86.F2.Prove.F11.TierI) → Nat →
      Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Pins.PinsA))
    (ib_target_pins_meets_env : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.ib_target_pins k → ∀ (nd : Nat), 16 ≤ nd →
      ConLecheX86.F2.Prove.F11.Pins.ResSlots T.V →
      ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup") →
      (ConLecheX86.F2.Prove.F11.internStrK T nd).Meets 0 (Kraken.Labels.label! "st_intern_str") →
      (ConLecheX86.F2.Prove.F11.mkNStrK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr") →
      (ConLecheX86.F2.Prove.F11.mkNAnonK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon") →
      (pinsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nPi : Nat)
    (hnd : 16 ≤ nPi) :
    (pinsEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nPi).Meets 0
      (Kraken.Labels.label! "ib_target_pins") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Class1_ib_target_pins
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  obtain ⟨_, h_nn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_name_nodup
  obtain ⟨_, h_le⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_eq
  obtain ⟨_, h_lh⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
  obtain ⟨_, h_is⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_intern_str
  obtain ⟨_, h_gv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_var
  obtain ⟨_, h_gf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
  obtain ⟨_, h_ns⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_nstr
  obtain ⟨_, h_na⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_nanon
  have hgf := ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 h_gf
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 h_gf
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  have hres : ConLecheX86.F2.Prove.F11.Pins.ResSlots
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V := by
    rw [hV]; exact resSlots_wholeM M V.WL
  exact ib_target_pins_meets_env (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nPi hnd hres
    (ConLecheX86.F2.Prove.F9.LpsEq.lps_eq_meets_f2 h_le)
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al)
    (ConLecheX86.F2.Prove.F11.G0.NameNodup.ib_name_nodup_meets h_nn
      (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 h_lh))
    (ConLecheX86.F2.Compose.Bridge.MakerStrM.internStrKM_of_internStrC M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV
      (ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_full_f2 h_is h_gv) nPi)
    (ConLecheX86.F2.Compose.Bridge.MakerStrM.mkNStrKM_of_mkNStrC M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV
      (ConLecheX86.F2.Prove.Store.MkNStr.st_mk_nstr_meets h_ns hgf0) nPi)
    (ConLecheX86.F2.Compose.Bridge.MakerKM.mkNAnonK_of_mkNAnonCM M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV nPi (Nat.zero_le nPi)
      (ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets h_na hgf))

theorem sr_atM [XHost] {ro : Program}
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nSr : Nat)
    (hcv : (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nSr).Meets 0
        (Kraken.Labels.label! "check_constant_val")) :
    ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode nSr).Meets 0
        (Kraken.Labels.label! "ib_class_stream_recs") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Gen1_ib_class_stream_recs
  exact fun mode => ConLecheX86.F2.Prove.F11.StreamRecs.EC.ib_class_stream_recs_meets_env
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk mode nSr hcv

end ConLecheX86.F2.Compose.Supply.PinsSrM
