import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

open X86WP

/-- `inst_rev_m.s` ends with the blocks of the three walks. -/
theorem go_text_drop : ConLecheX86.Text.Version14.fn.inst_rev_m.drop 380 =
    GoCode.code_inst_rev_go_m ++ (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) := by
  rfl

variable [XHost]

/-- Where the walks sit in a placement of `inst_rev_m.s` (`inst_rev_go_e` directly behind `inst_rev_go_p`). -/
theorem go_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) :
    ∃ km kp, XInfixAt GoCode.code_inst_rev_go_m km ∧ XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp := by
  rw [← List.take_append_drop 380 ConLecheX86.Text.Version14.fn.inst_rev_m, go_text_drop] at hk
  have h := hk.append_right
  exact ⟨_, _, h.append_left, h.append_right⟩

end ConLecheX86.F2.Prove.Walk
