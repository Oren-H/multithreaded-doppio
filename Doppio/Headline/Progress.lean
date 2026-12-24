module

public import Doppio.Headline.Process
public import Doppio.Start.OsFacts

open Kraken.X64

/-!
# Every step has an outcome

"Every run comes to the exit" would say nothing if there were no run. `step_has_outcome`: a step that is defined has at
least one state in which it may end. `eventually_reached`: so what every run comes to is true of at least one state.
-/

public section

namespace Doppio

open ConLecheX86.Start (Proc)

/-- What holds of every outcome of an instruction holds of at least one state. -/
theorem all_has_outcome {post : MachineState → Prop} : ∀ {e : Effects}, e.All post → ∃ m, post m
  | .done a, h => ⟨a, h⟩
  | .unimplemented _, h => h.elim
  | .gp_unaligned .., h => h.elim
  | .divide_error, h => h.elim
  | .unaligned_sp .., h => h.elim
  | .nonmem_load .., h => h.elim
  | .nonmem_store .., h => h.elim
  | .nonmem_rmw .., h => h.elim
  | @Kraken.Effects.undefined _ _ i _, h => all_has_outcome (h (i.from_hash 0))
  | .require_read_access _ cont, h => all_has_outcome (e := cont ()) h
  | .require_write_access _ cont, h => all_has_outcome (e := cont ()) h
  | .require_exec_access _ cont, h => all_has_outcome (e := cont ()) h

/-- **A step that is defined has at least one outcome.** -/
theorem step_has_outcome {f : File} {p : Proc} {post : Proc → Prop} (h : step f p post) : ∃ q, post q := by
  unfold step at h
  split at h
  · exact h.elim
  · obtain ⟨c, -, h⟩ := h
    obtain ⟨_, _, _, h⟩ := ConLecheX86.Start.kernel_answers h
    exact ⟨_, h 0 0 p.m.data.status p.m.data.zmms⟩
  · exact ⟨_, h⟩
  · obtain ⟨m, h⟩ := all_has_outcome h
    exact ⟨_, h⟩

/-- **What every run comes to is true of at least one state**: no statement about "every run" is about no run. -/
theorem eventually_reached {f : File} {p : Proc} {post : Proc → Prop} (h : Eventually (step f) post p) :
    ∃ q, post q := by
  induction h with
  | done q h => exact ⟨q, h⟩
  | step q mid hs _ ih =>
    obtain ⟨m, hm⟩ := step_has_outcome hs
    exact ih m hm

end Doppio
