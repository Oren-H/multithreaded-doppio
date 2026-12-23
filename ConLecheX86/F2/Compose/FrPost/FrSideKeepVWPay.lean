import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F10.BiInit.HbiFull
import ConLecheX86.F2.Compose.Supply.PartHrsGeo
import ConLecheX86.F2.Prove.F10.FrMainCC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay

theorem hbiV : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (m : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m).V.Img) (lr : BitVec 64),
    (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP m i0)) lr).Meets 48 (Kraken.Labels.label! "bi_init") := by
  intro _ _ m i0 lr
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_bi_init
  obtain ⟨_, hkf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hkv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  obtain ⟨_, hkvl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  obtain ⟨_, h1⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_intern_str
  obtain ⟨_, h2⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nanon
  obtain ⟨_, h3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nstr
  obtain ⟨_, h4⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, h5⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, h6⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, h7⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  obtain ⟨_, h8⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, h9⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, h10⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, h11⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, h12⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, h13⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, h14⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, h15⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, h16⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, h17⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  exact ConLecheX86.F2.Prove.F10.BiInit.Geo.hbi_full m hk hkf hkv hkvl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    i0 lr

theorem biMakersV [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (m : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m).V.Img) :
    ConLecheX86.F2.Prove.F10.BiInit.BiMakers0
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP m i0)) := by
  obtain ⟨_, hkf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, hkv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var
  obtain ⟨_, hkvl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  obtain ⟨_, h1⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_intern_str
  obtain ⟨_, h2⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nanon
  obtain ⟨_, h3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_nstr
  obtain ⟨_, h4⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, h5⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, h6⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, h7⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  obtain ⟨_, h8⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, h9⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, h10⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, h11⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, h12⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, h13⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, h14⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, h15⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, h16⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  exact ConLecheX86.F2.Prove.F10.BiInit.Geo.biMakers_geo m i0
    (ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_full_f2 h1 hkv)
    (ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets_full_f2 h2 hkf)
    (ConLecheX86.F2.Prove.Store.MkNStr.st_mk_nstr_meets_full h3 hkf)
    (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets_full_f2 h4 hkf)
    (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets_full h5 hkf)
    (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets_full h6 hkf)
    (ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets_full h7 hkf)
    (ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_full_f2 h8 hkvl)
    (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 h9 hkf)
    (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_d10 h10 hkf)
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 h11)
    (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 h12 hkf)
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h13)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h14)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h15)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h16)

theorem hrsV : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (m : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m).V.Img),
    (ConLecheX86.F2.Compose.Supply.ResetTwin.frResetTC
      (ConLecheX86.F2.Prove.F10.FrMainC16.frV
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT m)
          (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP m i0)))).Meets 272
      (Kraken.Labels.label! "fr_reset_ids") := by
  intro _ _ m i0
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_fr_reset_ids
  exact ConLecheX86.F2.Compose.Supply.HrsGeo.hrs_frV (biMakersV m i0) hk (dg := 256) (by decide)

end ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay
