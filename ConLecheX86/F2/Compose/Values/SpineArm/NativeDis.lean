import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Values.SpineArm.Native
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

open Kraken.X64

open X86WP (XHost)

namespace ConLecheX86.F2.Compose.Values.SpineArm

theorem allF8_of3_f2 (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Compose.AllF8 ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata V :=
  ConLecheX86.F2.Compose.F8.allF8_of3 (ro := ConLecheX86.Text.Version29.rodata) V

theorem native_equivList_c3_closed
    [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (V : ConLecheX86.F2.Compose.Views) :
    ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivListNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list") :=
  native_equivList_c3_of allF8_of3_f2 V

end ConLecheX86.F2.Compose.Values.SpineArm
