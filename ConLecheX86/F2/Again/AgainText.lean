import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Again.Exits
import ConLecheX86.F2.Again.Mark
import ConLecheX86.F2.Again.Head
import ConLecheX86.F2.Again.Restart.Meets
import ConLecheX86.F2.Again.Unresolve.Meets
import ConLecheX86.Prove.Cap16.ZeroSide.Seen
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Flush.TiersZ
import ConLecheX86.F2.Compose.SketchB2Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Again

/-- What stands behind the exit's last jump: no run reaches it. -/
def exhaustedGap : Program := ⸨prog|
  movabsq $0, %rax
  retq
  retq
  retq
  retq⸩

set_option maxRecDepth 8192 in
/-- `cl_exhausted.s`. -/
theorem exhausted_eq_text : ConLecheX86.Text.Version37.fn.cl_exhausted = exhaustedCode ++ exhaustedGap := by rfl

def restartGap : Program := ⸨prog|
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

set_option maxRecDepth 100000 in
/-- `cap_again.s`: `cl_leave`, `cl_mark`, `cl_again`, `cap_restart`, `cap_unresolve`, `cap_zero_seen`, `cap_tiers_2`. -/
theorem again_eq_text : ConLecheX86.Text.Version37.fn.cap_again =
    leaveCode ++ codeMark ++ codeAgain ++ (Restart.codeRestart ++ restartGap) ++ Unresolve.codeUnresolve ++ ConLecheX86.Prove.Cap16.ZeroSide.Seen.code ++ ConLecheX86.F2.Flush.Tiers.Z.code2 := by rfl

theorem more_eq_text : ConLecheX86.Text.Version37.fn.cl_again_more = codeMore := by rfl

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

/-- The seven routines of `cap_again.s`, placed. -/
theorem again_placed : ∃ k1 k2 k3 k4 k5 k6 k7, XInfixAt leaveCode k1 ∧ XInfixAt codeMark k2 ∧ XInfixAt codeAgain k3 ∧ XInfixAt Restart.codeRestart k4 ∧ XInfixAt Unresolve.codeUnresolve k5 ∧
    XInfixAt ConLecheX86.Prove.Cap16.ZeroSide.Seen.code k6 ∧ XInfixAt ConLecheX86.F2.Flush.Tiers.Z.code2 k7 := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_cap_again
  rw [again_eq_text] at h
  have h6 := h.append_left
  have h5 := h6.append_left
  have h4 := h5.append_left
  have h3 := h4.append_left
  have h2 := h3.append_left
  exact ⟨_, _, _, _, _, _, _, h2.append_left, h2.append_right, h3.append_right, h4.append_right.append_left, h5.append_right, h6.append_right, h.append_right⟩

theorem more_placed : ∃ k, XInfixAt codeMore k := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_cl_again_more
  rw [more_eq_text] at h
  exact ⟨_, h⟩

/-- `cl_exhausted`, placed. -/
theorem exhausted_placed : ∃ k, XInfixAt exhaustedCode k := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.B.f2_cl_exhausted_infix
  rw [exhausted_eq_text] at h
  exact ⟨_, h.append_left⟩

/-- `cl_reject`, placed. -/
theorem reject_placed : ∃ k, XInfixAt ConLecheX86.Prove.Exit.rejectCode k := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.B.f2_cl_reject_infix
  exact ⟨_, h⟩

/-- `cl_decline`, placed. -/
theorem decline_placed : ∃ k, XInfixAt ConLecheX86.Prove.Exit.declineCode k := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.B.f2_cl_decline_infix
  exact ⟨_, h⟩

/-- **`cap_zero_seen` meets its contract** in the composed code. -/
theorem zero_seen_at : ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen") := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, h, -⟩ := again_placed (ro := ro)
  exact ConLecheX86.Prove.Cap16.ZeroSide.Seen.zs_meets_code h

/-- **`cap_unresolve` meets its contract** in the composed code. -/
theorem unresolve_at : capUnresolveC.Meets 0 (Kraken.Labels.label! "cap_unresolve") := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, h, -, -⟩ := again_placed (ro := ro)
  exact Unresolve.unresolve_meets_code h

end ConLecheX86.F2.Again
