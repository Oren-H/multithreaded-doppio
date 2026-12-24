import ConLecheX86.F2.Again.Twice
import ConLecheX86.F2.Again.AgainText
import ConLecheX86.F2.Again.Restart.ZeroAgainText
import ConLecheX86.F2.Compose.SketchA
import ConLecheX86.F2.Flush.Rehash.Close2
import ConLecheX86.F2.Prove.Walk.WasText
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Again

set_option maxRecDepth 100000 in
/-- `cl_entry.s`: what stands in front of `cl_fold`, and its listing. -/
theorem fold_in_text : ConLecheX86.Text.Version37.fn.cl_entry =
    ConLecheX86.Text.Version37.fn.cl_entry.take (ConLecheX86.Text.Version37.fn.cl_entry.length - codeFold.length) ++ codeFold := by rfl

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

/-- `cl_fold`, placed. -/
theorem fold_placed : ∃ k, XInfixAt codeFold k := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.f2_cl_entry_infix
  rw [fold_in_text] at h
  exact ⟨_, h.append_right⟩

theorem first_placed : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.ClFirstCode.code_cl_first k := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_was
  rw [ConLecheX86.F2.Prove.Walk.was_text] at h
  obtain ⟨_, k, _, _, _, _, hP⟩ := ConLecheX86.F2.Prove.Walk.WasCode.placed h
  exact ⟨k, hP.first⟩

/-- **`cap_restart` meets its contract** in the composed code. -/
theorem restart_at : capRestartC.Meets 32 (Kraken.Labels.label! "cap_restart") := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, h, -, -, -⟩ := again_placed (ro := ro)
  exact Restart.restart_meets_code h (zero_seen_at (ro := ro)) (zero_again_at (ro := ro)) (unresolve_at (ro := ro)) (ConLecheX86.F2.Flush.Rehash.capRehash2_meets_f2 (ro := ro))

/-- **The routines and exits that `cl_fold` stands on**, in the host of a checked call of the text. -/
theorem around_at : Around := by
  obtain ⟨k1, k2, k3, _, _, _, _, h1, h2, h3, -, -, -, -⟩ := again_placed (ro := ro)
  exact ⟨fold_placed (ro := ro), ⟨k3, h3⟩, first_placed (ro := ro), more_placed (ro := ro), reject_placed (ro := ro), decline_placed (ro := ro), exhausted_placed (ro := ro), ⟨k1, h1⟩, ⟨k2, h2⟩, restart_at (ro := ro)⟩

end ConLecheX86.F2.Again
