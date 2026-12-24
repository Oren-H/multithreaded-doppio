import ConLecheX86Text.Version29
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.PassMeets
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstText
import ConLecheX86.Hand.Prove.Lpu.Meets
import ConLecheX86.Hand.Prove.Lpu2.Meets

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

set_option maxRecDepth 8192 in
/-- The blocks are the text of `names_pass.s`. -/
theorem passCode_eq_text : ConLecheX86.Text.Version29.fn.names_pass = passCode := by rfl

variable [XHost]

/-- **`names_replay` meets its contract** at every placement of the texts of `names_first.s`, `lpu.s` and `lpu2.s`. -/
theorem names_replay_at {kF kL k2 : Nat} (hkF : XInfixAt ConLecheX86.Text.Version29.fn.names_first kF) (hkL : XInfixAt ConLecheX86.Text.Version29.fn.lpu kL)
    (hk2 : XInfixAt ConLecheX86.Text.Version29.fn.lpu2 k2) : replayC.Meets 0 (Kraken.Labels.label! "names_replay") := by
  rw [code_eq_text] at hkF
  exact names_replay_meets hkF.append_right (ConLecheX86.Hand.Prove.Lpu.lpu_go_set_meets hkL) (ConLecheX86.Hand.Prove.Lpu2.lpu2_go_meets hk2)

/-- **`names_pass` meets its contract** at every placement of the four texts. -/
theorem names_pass_meets {kP kF kL k2 : Nat} (hkP : XInfixAt ConLecheX86.Text.Version29.fn.names_pass kP) (hkF : XInfixAt ConLecheX86.Text.Version29.fn.names_first kF)
    (hkL : XInfixAt ConLecheX86.Text.Version29.fn.lpu kL) (hk2 : XInfixAt ConLecheX86.Text.Version29.fn.lpu2 k2) : passLaterC.Meets 0 (Kraken.Labels.label! "names_pass") := by
  rw [passCode_eq_text] at hkP
  exact names_pass_meets_code hkP (names_replay_at hkF hkL hk2)

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
