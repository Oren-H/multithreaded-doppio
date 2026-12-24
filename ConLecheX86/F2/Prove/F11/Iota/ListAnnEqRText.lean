import ConLecheX86.F2.Prove.F11.Iota.ListAnnEqR
import ConLecheX86.F2.Prove.F11.Iota.ListAnnEqText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11.Iota.ListLvlEq (flag flag_of_eq flag_of_eq' flag_of_ne flag_toNat min_of_ule min_of_ult rsp40_al sub40_add32 sub40_add24 sub40_add16 sub40_add8 meas_lt rsp_sub40 rsp_48 succ_toNat ult_true ult_false sub8_toNat sub_8_8 sub_16_8 sub_24_8 sub_32_8 add40_sub8 add40_sub16 add40_sub24 add40_sub32 add40_sub40 add48_eq sub40_add40 toNat_sub_k split8 split40)

namespace ConLecheX86.F2.Prove.F11.Iota.ListAnnEqR

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
variable [XHost] (T : TierI) (nd : Nat)

theorem ib_list_ann_eq_meetsR {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_rel k)
    (hae : (@annEqC _ T.V T.I nd fuelTop).Meets 0 (Kraken.Labels.label! "ib_ann_eq")) :
    (listAnnEqCR T (32 + nd)).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq") :=
  ll_meets_code T nd (XInfixAt.append_right (ConLecheX86.F2.Prove.F11.Iota.ListAnnEq.code_eq_text ▸ hk)) hae

end ConLecheX86.F2.Prove.F11.Iota.ListAnnEqR
