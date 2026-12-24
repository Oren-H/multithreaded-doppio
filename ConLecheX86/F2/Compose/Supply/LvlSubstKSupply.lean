import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.LvlSubstKStated

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.LvlSubstK

variable [XHost]

theorem lvlSubstC_dw_wTg {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lvl_subst k)
    (hs : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hm : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hi : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
      (Kraken.Labels.label! "lvl_subst") :=
  ConLecheX86.F2.Prove.Lvl.Subst.lvl_subst_meets hk
    (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))
    (ConLecheX86.F2.Compose.Bridge.mkVC_dw (by intro _ _ _ _ hmd; exact ⟨_, hmd, fun _ h => by cases h⟩)
      (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0) hs))
    (ConLecheX86.F2.Compose.Bridge.mkVC_dw (by intro _ _ _ _ hmd; exact ⟨_, hmd, fun _ h => by cases h⟩)
      (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0) hm))
    (ConLecheX86.F2.Compose.Bridge.mkVC_dw (by intro _ _ _ _ hmd; exact ⟨_, hmd, fun _ h => by cases h⟩)
      (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0) hi))

/-- **The same from the three maker fields**. -/
theorem lvlSubstC_dw_wTg_supplied {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (f_ls : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lsucc k →
      ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (f_lm : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lmax k →
      ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (f_li : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version29.fn.st_mk_limax k →
      ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    {k k_ls k_lm k_li : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.lvl_subst k)
    (h_ls : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lsucc k_ls)
    (h_lm : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lmax k_lm)
    (h_li : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_limax k_li) (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
      (Kraken.Labels.label! "lvl_subst") :=
  lvlSubstC_dw_wTg hk (f_ls h_ls) (f_lm h_lm) (f_li h_li) i0

end ConLecheX86.F2.Compose.Supply.LvlSubstK
