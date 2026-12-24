-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M3k.Fresh
public import ConLecheX86.M3k.Triple

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV}

/-- **Level 0** (con-leche `ssimC_zero`): every slot stops, so every triple holds. -/
theorem knotSpec_zero (eager : Bool) : KnotSpec P env fe eager KnotH.exhausted where
  whnfCore := fun _ _ _ _ _ _ _ _ => triple_stop
  whnf := fun _ _ _ _ _ _ _ => triple_stop
  infer := fun _ _ _ _ _ _ _ => triple_stop
  inferIO := fun _ _ _ _ _ _ _ => triple_stop
  defeq := fun _ _ _ _ _ _ _ _ _ _ _ => triple_stop
  defeqE := fun _ _ _ _ _ _ _ _ _ _ _ => triple_stop

theorem L_RED (henv : EnvWF env) {B : Bodies} (hB : BodiesOK P env fe B) :
    ∀ (f : Nat) (eager : Bool), KnotSpec P env fe eager (knotH fe B f eager)
  | 0, eager => knotSpec_zero eager
  | f + 1, eager =>
    have ih := L_RED henv hB f eager
    have ihT := L_RED henv hB f true
    { whnfCore := fun c => hB.whnfCore eager _ ih c
      whnf := whnfSlot_step henv (hB.whnf eager _ ih)
      infer := memoU_step henv (sl := .infer) (hB.infer eager _ ih)
      inferIO := memoU_step henv (sl := .inferIO) (hB.inferIO eager _ ih)
      defeq := memoB_step henv (hB.defeq eager _ ih)
      defeqE := memoB_step henv (hB.defeq true _ ihT) }

theorem L_RED_entry (henv : EnvWF env) {B : Bodies} (hB : BodiesOK P env fe B) :
    KnotSpec P env fe false (knotH fe B knotFuel false) :=
  L_RED henv hB knotFuel false

end ConLecheX86.Link
