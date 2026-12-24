import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.FieldsF4b
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.LeqCode
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Prove.Lvl.EqvList
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.Lvl.EqvListText
import ConLecheX86.F2.Prove.Lvl.SubstMText

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.F4c

open ConLecheX86.Prove.Store (Tables2)

variable [XHost]

theorem equivListNC_of_fields {code ro : Program} {V : ConLecheX86.F2.Compose.Views}
    [ConLecheX86.Compose.HostOf code ro]
    (A : ConLecheX86.F2.Compose.AllF4b code ro V) (B : ConLecheX86.F2.Compose.AllF8 code ro V)
    (fld_st_mk_lzero : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lzero k →
      ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (fld_st_mk_lsucc : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lsucc k →
      ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (fld_st_mk_lmax : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lmax k →
      ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (fld_st_mk_limax : ∀ [XHost] [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version30.fn.st_mk_limax k →
      ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T)
    (hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep T)
    {k k_equiv k_leq k_simp k_subst k_lzero k_lsucc k_lmax k_limax k_get k_put : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k)
    (h_equiv : XInfixAt ConLecheX86.Text.Version30.fn.lvl_equiv k_equiv)
    (h_leq : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq)
    (hk_simp : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp)
    (h_subst : XInfixAt ConLecheX86.Text.Version30.fn.lvl_subst_m k_subst)
    (h_lzero : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lzero k_lzero)
    (h_lsucc : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lsucc k_lsucc)
    (h_lmax : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lmax k_lmax)
    (h_limax : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_limax k_limax)
    (h_get : XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get)
    (h_put : XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put) :
    (ConLecheX86.F2.Prove.Lvl.EquivN.equivListNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT T)).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") := by
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (d := 0) G (fld_st_mk_lsucc h_lsucc)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (d := 0) G (fld_st_mk_lmax h_lmax)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (d := 0) G (fld_st_mk_limax h_limax)
  have hzero : (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC T).Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
    ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native (d := 0) G (fld_st_mk_lzero h_lzero)
  have hsimp := A.lvl_simplify hk_simp hsucc hmax himax hkeep
  have hsubst := ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets h_subst T hsucc hmax himax
  have hcore := ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq h_leq hsimp hsubst hzero hsucc hmax himax
  exact ConLecheX86.F2.Prove.Lvl.EqvList.lvl_equiv_list_meets hk
    (A.lvl_equiv h_leq h_equiv (B.leqv_get h_get) (B.leqv_put h_put) (ConLecheX86.Hand.Prove.Lvl.LlqLift.simpC_llq hsimp) hcore)

end ConLecheX86.F2.Compose.F4c
