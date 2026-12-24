import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F9.LpsNodup
import ConLecheX86.F2.Prove.F9.PinEqlX2
import ConLecheX86.F2.Prove.F9.PinEqll2
import ConLecheX86.F2.Prove.F9.PinEqe2
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinsB.QuotPinHit
import ConLecheX86.F2.Prove.F9.PinsB.QuotForm
import ConLecheX86.F2.Prove.F9.PinsB.QuotFormText
import ConLecheX86.F2.Prove.F9.PinsB.QuotPinHitText
import ConLecheX86.F2.Prove.F9.PinEqll2Text
import ConLecheX86.F2.Prove.F9.PinEqlX2Text
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.QaPinFormC16

variable {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]

include ro

theorem lps_nodup_c16 :
    ConLecheX86.Prove.F9.LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup") := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lps_nodup
  exact ConLecheX86.F2.Prove.F9.LpsNodup.lps_nodup_meets_f2 h

theorem pin_eqe_c16 : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe") := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_pin_eq
  have hl := ConLecheX86.F2.Prove.F9.PinEq.EqlX.pin_eql_meets_exh h
  exact ConLecheX86.F2.Prove.F9.PinEq.Eqe.pin_eqe_meets h hl
    (ConLecheX86.F2.Prove.F9.PinEq.Eqll.pin_eqll_meetsX h hl)

theorem env_find_c16 : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  exact ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets h

theorem quot_lifted_c16 :
    ConLecheX86.F2.Prove.F9.PinsB.QuotPin.liftedC.Meets 0 (Kraken.Labels.label! "quot_lifted") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_quot_pin_hit
  exact ConLecheX86.F2.Prove.F9.PinsB.QuotPin.quot_lifted_meets hk (lps_nodup_c16 (ro := ro))
    (pin_eqe_c16 (ro := ro))

/-! ## `hpin` and `hform` -/

theorem hpin_c16 :
    ConLecheX86.F2.Prove.F9.PinsB.QuotPin.pinHitC.Meets 0 (Kraken.Labels.label! "quot_pin_hit") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_quot_pin_hit
  exact ConLecheX86.F2.Prove.F9.PinsB.QuotPin.quot_pin_hit_meets hk (lps_nodup_c16 (ro := ro))
    (pin_eqe_c16 (ro := ro))

theorem hform_c16 :
    ConLecheX86.F2.Prove.F9.PinsB.QuotPin.formC.Meets 0 (Kraken.Labels.label! "quot_form_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_quot_form_ok
  exact ConLecheX86.F2.Prove.F9.PinsB.QuotPin.quot_form_ok_meets hk (env_find_c16 (ro := ro))
    (pin_eqe_c16 (ro := ro)) (quot_lifted_c16 (ro := ro))

end ConLecheX86.F2.Compose.Supply.QaPinFormC16
