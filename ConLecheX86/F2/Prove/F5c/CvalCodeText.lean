import ConLecheX86.F2.Prove.F5c.CvalCode
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5c.CvalCode

set_option maxRecDepth 8192

/-- The blocks are the pinned text's `const_val_at.s`. -/
theorem code_eq_text : code ++ codeI = ConLecheX86.Text.Version37.fn.const_val_at := by rfl

variable [X86WP.XHost]

/-- Where `const_val_at` sits in a placement of the pinned `const_val_at.s`. -/
theorem cval_infix {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version37.fn.const_val_at k) :
    X86WP.XInfixAt code k := by
  rw [← code_eq_text] at hk
  exact X86WP.XInfixAt.append_left hk

/-- Where `const_inst_at` sits in a placement of the pinned `const_val_at.s`. -/
theorem cinst_infix {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version37.fn.const_val_at k) :
    X86WP.XInfixAt codeI (k + code.length) := by
  rw [← code_eq_text] at hk
  exact X86WP.XInfixAt.append_right hk

end ConLecheX86.F2.Prove.F5c.CvalCode
