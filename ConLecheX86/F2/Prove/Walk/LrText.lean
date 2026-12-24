import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.LrCode
import ConLecheX86.F2.Prove.Walk.LrBCode
import ConLecheX86.F2.Prove.Walk.LrTopCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.Lr

set_option maxRecDepth 8192

open X86WP

theorem lr_text : ConLecheX86.Text.Version37.fn.inst_lr =
    LrTopCode.code_inst_lr ++ (LrCode.code_inst_lr_lc ++ (LrCode.code_inst_lr_go ++ LrBCode.code_inst_lr_go_b)) := by
  rfl

variable [XHost]

/-- Where the four routines sit in a placement of `inst_lr.s`. -/
theorem lr_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_lr k) :
    ∃ kt kc kg kb, XInfixAt LrTopCode.code_inst_lr kt ∧ XInfixAt LrCode.code_inst_lr_lc kc ∧ XInfixAt LrCode.code_inst_lr_go kg ∧
      XInfixAt LrBCode.code_inst_lr_go_b kb := by
  rw [lr_text] at hk
  exact ⟨_, _, _, _, hk.append_left, hk.append_right.append_left, hk.append_right.append_right.append_left,
    hk.append_right.append_right.append_right⟩

end ConLecheX86.F2.Prove.Walk.Lr
