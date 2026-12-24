import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F11.Nest.PosFileCode

set_option maxRecDepth 1000000

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_nest_pos := by rfl

/-- `ib_nest_pos` is the 1. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_pos [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestPos k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_left.append_left.append_left.append_left.append_left⟩

/-- `ib_nest_cont_key` is the 3. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_cont_key [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestContKey k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_left.append_left.append_left.append_right⟩

/-- `ib_nest_cont_new` is the 4. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_cont_new [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestContNew k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_left.append_left.append_right⟩

/-- `ib_nest_frame` is the 5. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_frame [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestFrame k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_left.append_right⟩

/-- `ib_nest_ctors` is the 6. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_ctors [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestCtors k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_right⟩

/-- `ib_nest_fields` is the 7. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_fields [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestFields k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_right⟩

end ConLecheX86.F2.Prove.F11.Nest.PosFileCode
