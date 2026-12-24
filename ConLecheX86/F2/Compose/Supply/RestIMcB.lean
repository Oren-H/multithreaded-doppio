import ConLecheX86.F2.Compose.Supply.CrDoorAt
import ConLecheX86.F2.Compose.Bridge.CrDoor
import ConLecheX86.F2.Compose.Supply.BlockWalksText
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Values.F9PinsGeoM
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F9.CrAll
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Prove.F9.CrEntry
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.CrFind
import ConLecheX86.F2.Prove.F9.CrGo
import ConLecheX86.F2.Prove.F9.CrGoCompose
import ConLecheX86.F2.Prove.F9.CrMark
import ConLecheX86.F2.Prove.F9.CrMarkB
import ConLecheX86.F2.Prove.F9.CrMiss
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F9.CrNames
import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.F2.Prove.F9.CrSecond
import ConLecheX86.F2.Prove.F9.CrShape
import ConLecheX86.F2.Prove.F9.CrTop
import ConLecheX86.F2.Prove.F9.LpCode2
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.PinsC16.Variant
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.Prove.Pins.StrC16
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.Lvl.SubstMText
import ConLecheX86.F2.Prove.PinsC16.VariantText
import ConLecheX86.F2.Compose.Values.F9PinsGeoMText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser X86WP

namespace ConLecheX86.F2.Compose.Supply.RestIMcB

theorem env_find_f2 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] :
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Values.F9PinsGeoM.pl_env_find
  exact ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hk

theorem consts_resolve_crTop_f2 {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] :
    ConLecheX86.F2.Compose.Bridge.CrDoor :=
  ConLecheX86.F2.Compose.Supply.crDoor_at ro

theorem pn_variant_f2 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    {dD : Nat} (hdD : dD ≤ 976)
    (hdump : ConLecheX86.F2.Prove.PinsC16.pnDumpC.Meets dD (Kraken.Labels.label! "pn_dump")) :
    ConLecheX86.F2.Prove.PinsC16.pnVariantEC.Meets (48 + dD) (Kraken.Labels.label! "pn_variant") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_pn_variant
  exact ConLecheX86.F2.Prove.PinsC16.Variant.pn_variant_meetsE hdump (by omega) hk

theorem lkeep_wTg [XHost] (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg i0) :=
  fun hwf hL hok => ⟨ConLecheX86.F2.Prove.View.lkeep_storeT hwf hL hok.1, hok.2⟩

def genPartG [XHost] (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    ConLecheX86.F2.Compose.Bridge.B11.GenPart (ConLecheX86.F2.Compose.Bridge.wTg i0) where
  gen i := i.gen
  fr S i := ConLecheX86.F2.Compose.Bridge.B11.genPartT.fr S i
  cells S i := ConLecheX86.F2.Compose.Bridge.B11.genPartT.cells S i
  ok h := ConLecheX86.F2.Compose.Bridge.B11.genPartT.ok h.1
  acc {S _} h := ConLecheX86.F2.Compose.Bridge.B11.genPartT.acc (S := S) h
  upd i g := { i with gen := g }
  upd_cells S i g := ConLecheX86.F2.Compose.Bridge.B11.genPartT.upd_cells S i g
  made hok hso hv hint hso' hgo hpo hgr hgb hgl hpz :=
    ⟨ConLecheX86.F2.Compose.Bridge.B11.genPartT.made hok.1 hso hv hint hso' hgo hpo hgr hgb hgl hpz, hok.2.1,
      hgb.trans hok.2.2.1, hgl.trans hok.2.2.2⟩
  upd_acc {S _ _} h hgb hgl := ConLecheX86.F2.Compose.Bridge.B11.genPartT.upd_acc (S := S) h hgb hgl

theorem lsucc_wTg {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.Store.mkLSuccVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
      (Kraken.Labels.label! "st_mk_lsucc") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lsucc
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_gen_fix
  exact ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (genPartG i0)
    (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets_full hk hkf)

theorem lmax_wTg {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.Store.mkLMaxVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
      (Kraken.Labels.label! "st_mk_lmax") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lmax
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_gen_fix
  exact ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (genPartG i0)
    (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets_full hk hkf)

theorem limax_wTg {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.Store.mkLIMaxVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
      (Kraken.Labels.label! "st_mk_limax") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_limax
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_gen_fix
  exact ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (genPartG i0)
    (ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets_full hk hkf)

theorem lvl_equiv_wTg_f2 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (hsubst : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Store.mkLSuccVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Store.mkLMaxVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "st_mk_lmax"))
    (himax : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Store.mkLIMaxVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "st_mk_limax")) :
    ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv") := by
  intro vi0
  obtain ⟨_, h_equiv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv
  obtain ⟨_, h_simp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_simplify
  obtain ⟨_, h_leq⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_leq
  obtain ⟨_, h_get⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_get
  obtain ⟨_, h_put⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_put
  have hs := ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets h_simp (hsucc vi0) (hmax vi0) (himax vi0)
    (lkeep_wTg vi0)
  exact ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.equiv_llq h_leq h_equiv
    (ConLecheX86.F2.Prove.Kept.LeqvGet.leqv_get_meets_f2 h_get)
    (ConLecheX86.F2.Prove.Kept.LeqvPut.leqv_put_meets_f2 h_put) hs
    (ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq h_leq hs (hsubst vi0) (hzero vi0) (hsucc vi0)
      (hmax vi0) (himax vi0))

/-- **`hnp` with the three level makers discharged** (`lsucc_wTg`, `lmax_wTg`, `limax_wTg`): relative to
`lvl_subst` at `wTg i0` and `st_mk_lzero` in `Leq.mkLZeroVC`'s form (its cache-word-2 fact; `Bridge.B11Zero` gives
`ResetIds.mkLZeroVC`, without it). -/
theorem lvl_equiv_wTg_f2c {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (hsubst : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "st_mk_lzero")) :
    ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv") :=
  lvl_equiv_wTg_f2 (ro := ro) hsubst hzero (lsucc_wTg (ro := ro)) (lmax_wTg (ro := ro)) (limax_wTg (ro := ro))

/-- **`hPV` at the reservation 288**: `pn_dump` at `d = 192`
(`176 + StrC16.D = 192`) gives `pnDumpC` at 240, `pn_variant` at `48 + 240`. -/
theorem pn_variant_288_f2 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (hPD : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.pn_dump k →
        ∀ {d : Nat}, 176 + ConLecheX86.Prove.Pins.StrC16.D ≤ d → d + 72 < 2 ^ 64 →
          ConLecheX86.F2.Prove.PinsC16.pnDumpC.Meets (48 + d) (Kraken.Labels.label! "pn_dump")) :
    ConLecheX86.F2.Prove.PinsC16.pnVariantEC.Meets 288 (Kraken.Labels.label! "pn_variant") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_pn_dump
  exact pn_variant_f2 (ro := ro) (dD := 48 + 192) (by decide) (hPD hk (d := 192) (by decide) (by decide))

/-- **`hnp` with every level maker discharged and `lvl_subst` from its routine statement**: relative to `hLS` and `hzero` (`st_mk_lzero` in `Leq.mkLZeroVC`'s form at `wTg i0`). -/
theorem lvl_equiv_wTg_f2r {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (hLS : ∀ {V : ConLecheX86.Prove.Store.Tables2} {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m k →
      (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
      (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
      (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax") →
      (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "st_mk_lzero")) :
    ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv") := by
  obtain ⟨_, hks⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
  exact lvl_equiv_wTg_f2c (ro := ro)
    (fun i0 => hLS hks (lsucc_wTg (ro := ro) i0) (lmax_wTg (ro := ro) i0) (limax_wTg (ro := ro) i0)) hzero

theorem lzero_wTg {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
      (Kraken.Labels.label! "st_mk_lzero") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_gen_fix
  exact ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native (genPartG i0)
    (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets_full_f2 hk hkf)

/-- **`hnp` relative to `hLS` alone**: `hzero` discharged by `lzero_wTg`. -/
theorem lvl_equiv_wTg_f2z {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (hLS : ∀ {V : ConLecheX86.Prove.Store.Tables2} {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m k →
      (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
      (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
      (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax") →
      (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m")) :
    ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv") :=
  lvl_equiv_wTg_f2r (ro := ro) hLS (lzero_wTg (ro := ro))

theorem lvl_equiv_wTg_f2_closed {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] :
    ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv") :=
  lvl_equiv_wTg_f2z (ro := ro) (fun hk hs hm hi => ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets hk _ hs hm hi)

end ConLecheX86.F2.Compose.Supply.RestIMcB
