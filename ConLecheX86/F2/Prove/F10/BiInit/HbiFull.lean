import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F10.BiInit.HbiGeo
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLListFull2
import ConLecheX86.F2.Prove.Store.GenChunkMkFull2
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F10.BiInit.Geo

variable [XHost]

theorem hbi_full [ConLecheX86.F2.Prove.Store.MkApp.FarOK] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {k kf kv k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.bi_init k)
    (hkf : XInfixAt ConLecheX86.Text.Version30.fn.st_gen_fix kf)
    (hkv : XInfixAt ConLecheX86.Text.Version30.fn.st_gen_var kv)
    (h1 : XInfixAt ConLecheX86.Text.Version30.fn.st_intern_str k1)
    (h2 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_nanon k2)
    (h3 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_nstr k3)
    (h4 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lzero k4)
    (h5 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lsucc k5)
    (h6 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lmax k6)
    (h7 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lparam k7)
    (h8 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_llist k8)
    (h9 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_sort k9)
    (h10 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_const k10)
    (h11 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_bvar k11)
    (h12 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_fvar k12)
    (h13 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_app k13)
    (h14 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lam k14)
    (h15 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_pi k15)
    (h16 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_proj k16)
    (h17 : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_natlit k17) :
    ∀ i0 lr, (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)) lr).Meets 48 (Kraken.Labels.label! "bi_init") :=
  hbi_closed M hk
    (ConLecheX86.F2.Prove.Store.GenChunkMk.st_intern_str_meets_full_f2 h1 hkv)
    (ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets_full_f2 h2 hkf)
    (ConLecheX86.F2.Prove.Store.MkNStr.st_mk_nstr_meets_full h3 hkf)
    (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets_full_f2 h4 hkf)
    (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets_full h5 hkf)
    (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets_full h6 hkf)
    (ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets_full h7 hkf)
    (ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_full_f2 h8)
    (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 h9 hkf)
    (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_d10 h10 hkf)
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 h11)
    (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 h12 hkf)
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h13)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h14)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h15)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h16)
    (ConLecheX86.F2.Prove.Store.GenMk.st_mk_natlit_meets_d10 h17 hkf)

end ConLecheX86.F2.Prove.F10.BiInit.Geo
