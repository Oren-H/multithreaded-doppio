import ConLecheX86.F2.Prove.F5.InstLiftCode
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5.InstLiftCode

set_option maxRecDepth 8192

/-- The blocks are `inst_lift.s` of the pinned text. -/
theorem code_eq_text : code_top ++ (code_go ++ code_go_e) = ConLecheX86.Text.Version26.fn.inst_lift := by rfl

variable [X86WP.XHost]

/-- Where the top level sits in a placement of the pinned `inst_lift.s`. -/
theorem top_infix {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version26.fn.inst_lift k) :
    X86WP.XInfixAt code_top k := by
  rw [← code_eq_text] at hk
  exact X86WP.XInfixAt.append_left hk

/-- Where the walk sits in a placement of the pinned `inst_lift.s`. -/
theorem go_infix {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version26.fn.inst_lift k) :
    X86WP.XInfixAt code_go (k + code_top.length) := by
  rw [← code_eq_text] at hk
  exact X86WP.XInfixAt.append_left (X86WP.XInfixAt.append_right hk)

/-- Where the walk at the depth 65,535 sits in a placement of the pinned `inst_lift.s`. -/
theorem go_e_infix {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version26.fn.inst_lift k) :
    X86WP.XInfixAt code_go_e (k + code_top.length + code_go.length) := by
  rw [← code_eq_text] at hk
  exact X86WP.XInfixAt.append_right (X86WP.XInfixAt.append_right hk)

end ConLecheX86.F2.Prove.F5.InstLiftCode
