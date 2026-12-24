import ConLecheX86.F2.Prove.F11.Iota.ListLvlEq
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.ListLvlEq

open_if_ns ConLecheX86.Prove.F11.Iota.ListLvlEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
variable [XHost] (T : TierI)

omit [XHost] in
theorem code_eq_text : ConLecheX86.Prove.F11.Iota.IotaPartsRel.code ++ ConLecheX86.Prove.F11.Iota.ListLvlEq.code ++
    ConLecheX86.Prove.F11.Iota.ListAnnEq.code =
    ConLecheX86.Text.F2.fn.ib_iota_parts_rel := by rfl

theorem ib_list_lvl_eq_meetsA {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_rel k)
    (hlv : (@lvlEqC _ T.V T.I fuelTop).Meets 0 (Kraken.Labels.label! "ib_lvl_eq")) :
    (listLvlEqCA T 0).Meets 0 (Kraken.Labels.label! "ib_list_lvl_eq") :=
  ll_meets_code T (XInfixAt.append_right (XInfixAt.append_left (code_eq_text ▸ hk))) hlv

end ConLecheX86.F2.Prove.F11.Iota.ListLvlEq

namespace ConLecheX86.F2.Prove.F11.Iota

end ConLecheX86.F2.Prove.F11.Iota
