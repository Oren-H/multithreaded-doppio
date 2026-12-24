import ConLecheX86.Prove.F11.Iota.ListLvlEq
import ConLecheX86Text.F11IotaRead1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.ListLvlEq

variable [XHost] (T : TierI)

omit [XHost] in
theorem code_eq_text : IotaPartsRel.code ++ ListLvlEq.code ++ ListAnnEq.code =
    ConLecheX86.Text.F11IotaRead1.fn.ib_iota_parts_rel := by rfl

end ConLecheX86.Prove.F11.Iota.ListLvlEq
