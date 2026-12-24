import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Prove.F9.PinListMain
import ConLecheX86.F2.Prove.F9.PinEqlX2
import ConLecheX86.F2.Prove.F9.PinEqll2
import ConLecheX86.F2.Prove.F9.PinEqe2
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.PinEqll2Text
import ConLecheX86.F2.Prove.F9.PinEqlX2Text

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.PinListX

theorem hP_closed :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
      (ConLecheX86.Prove.F9.Exh.exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0
        (Kraken.Labels.label! "pin_list_ok") := by
  intro _ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pin_list_ok
  obtain ⟨_, hN⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lps_nodup
  obtain ⟨_, hQ⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pin_eq
  obtain ⟨_, hS⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lps_eq
  have hl := ConLecheX86.F2.Prove.F9.PinEq.EqlX.pin_eql_meets_exh hQ
  have hll := ConLecheX86.F2.Prove.F9.PinEq.Eqll.pin_eqll_meetsX hQ hl
  exact ConLecheX86.F2.Prove.F9.PinList.pin_list_ok_meetsX hk hN
    (ConLecheX86.F2.Prove.F9.PinEq.Eqe.pin_eqe_meets_exh hQ hl hll)
    (ConLecheX86.F2.Prove.F9.LpsEq.lps_eq_meets_f2 hS)

end ConLecheX86.F2.Compose.Supply.PinListX
