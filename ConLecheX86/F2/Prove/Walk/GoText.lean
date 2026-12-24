import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.WnCode
import ConLecheX86.F2.Prove.Walk.WnBCode
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

open X86WP

/-- `inst_rev_m.s` ends with the blocks of the walks. -/
theorem go_text_drop : ConLecheX86.Text.Version29.fn.inst_rev_m.drop 464 =
    GoCode.code_inst_rev_go_m ++ (WnCode.code_inst_rev_go_n ++ (WnBCode.code_inst_rev_go_b ++ (WnCode.code_inst_rev_n_old ++ (WnCode.code_inst_rev_n_clear ++
      (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e))))) := by
  rfl

variable [XHost]

/-- Where the walks and the two helpers sit in a placement of `inst_rev_m.s` (`inst_rev_go_e` directly behind `inst_rev_go_p`). -/
structure Placed (km kn kb ko kz kp : Nat) : Prop where
  m : XInfixAt GoCode.code_inst_rev_go_m km
  n : XInfixAt WnCode.code_inst_rev_go_n kn
  b : XInfixAt WnBCode.code_inst_rev_go_b kb
  old : XInfixAt WnCode.code_inst_rev_n_old ko
  clear : XInfixAt WnCode.code_inst_rev_n_clear kz
  p : XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp

theorem walks_placed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.inst_rev_m k) : ∃ km kn kb ko kz kp, Placed km kn kb ko kz kp := by
  rw [← List.take_append_drop 464 ConLecheX86.Text.Version29.fn.inst_rev_m, go_text_drop] at hk
  have h := hk.append_right
  have h1 := h.append_right
  have h2 := h1.append_right
  have h3 := h2.append_right
  have h4 := h3.append_right
  exact ⟨_, _, _, _, _, _, h.append_left, h1.append_left, h2.append_left, h3.append_left, h4.append_left, h4.append_right⟩

/-- Where the older walks sit. -/
theorem go_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.inst_rev_m k) :
    ∃ km kp, XInfixAt GoCode.code_inst_rev_go_m km ∧ XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp :=
  let ⟨_, _, _, _, _, _, h⟩ := walks_placed hk
  ⟨_, _, h.m, h.p⟩

/-- Where the numbered walk and its two helpers sit. -/
theorem wn_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.inst_rev_m k) :
    ∃ kn ko kz, XInfixAt WnCode.code_inst_rev_go_n kn ∧ XInfixAt WnCode.code_inst_rev_n_old ko ∧ XInfixAt WnCode.code_inst_rev_n_clear kz :=
  let ⟨_, _, _, _, _, _, h⟩ := walks_placed hk
  ⟨_, _, _, h.n, h.old, h.clear⟩

end ConLecheX86.F2.Prove.Walk
