import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.MemoLaws2

open Kraken.X64

open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot

theorem store_putU (L : ConLecheX86.Model.Lim2) (s : ConLecheX86.Model.RState) (fe : ConLecheX86.Model.EnvV)
    (e : Bool) (sl : ConLecheX86.Model.Slot) (k v : ConLecheX86.Model.Handle) :
    (ConLecheX86.Model.RState.putUF2 L s fe e sl k v).store = s.store := by
  unfold RState.putUF2
  split
  · exact ConLecheX86.Link.RState.store_putURawF2 _ _ _ _ _ _
  · split <;> rfl

section F2Knot
open ConLecheX86.Prove.F11.EnvKeepRead ConLecheX86.Prove.F11.EnvKeepRead.Knot

theorem kDeclKeep_putUM (L : Lim2) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) :
    KDeclKeep (putUMF2 L fe e sl k v) := by
  unfold putUMF2
  refine kDeclKeep_bind (kDeclKeep_freshH fe k) (fun _ => ?_)
  exact kDeclKeep_modify (fun s => by rw [ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.store_putU])

/-- **A unary memo wrapper declares nothing when its body does**. -/
theorem kDeclKeep_memoU (L : Lim2) (fe : EnvV) (e : Bool) (sl : Slot) {body : Nat → Handle → RM Handle}
    (hb : ∀ d i, KDeclKeep (body d i)) (d : Nat) (i : Handle) :
    KDeclKeep (memoUF2 L fe e sl body d i) := by
  unfold memoUF2
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeU fe e sl i)) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (hb d i) (fun r => ?_)
      exact kDeclKeep_bind (kDeclKeep_putUM L fe e sl i r) (fun _ => kDeclKeep_pure _)
  · exact hb d i

theorem kDeclKeep_memoW (L : Lim2) (fe : EnvV) (e : Bool) {body : Nat → Handle → RM Handle} (hb : ∀ d i, KDeclKeep (body d i)) (d : Nat) (i : Handle) :
    KDeclKeep (memoWF2 L fe e body d i) := by
  unfold memoWF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeU fe e .whnf i)) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_bind (hb d i) (fun r => ?_))
    refine kDeclKeep_bind ?_ (fun _ => kDeclKeep_pure _)
    unfold putWMF2
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    split
    · exact kDeclKeep_putUM L fe e .whnf i r
    · exact kDeclKeep_modify (fun s => by rw [ConLecheX86.Link.RState.xPutW_store])

theorem knotH_keeps (L : Lim2) (fe : EnvV) {B : Bodies} (hB : BodiesKeep B) :
    ∀ (f : Nat) (e : Bool), KnotKeeps (knotHF2 L fe B f e)
  | 0, _ => knotKeeps_exhausted
  | f + 1, e => by
    refine ⟨fun c d i => hB.whnfCore e _ (knotH_keeps L fe hB f e) c d i, fun d i => ?_,
      fun d i => kDeclKeep_memoU L fe e .infer
        (fun d i => hB.infer e _ (knotH_keeps L fe hB f e) d i) d i,
      fun d i => kDeclKeep_memoU L fe e .inferIO
        (fun d i => hB.inferIO e _ (knotH_keeps L fe hB f e) d i) d i,
      fun d a b => kDeclKeep_memoB fe e
        (fun d a b => hB.defeq e _ (knotH_keeps L fe hB f e) d a b) d a b,
      fun d a b => kDeclKeep_memoB fe true
        (fun d a b => hB.defeq true _ (knotH_keeps L fe hB f true) d a b) d a b⟩
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_memoW L fe e (fun d i => hB.whnf e _ (knotH_keeps L fe hB f e) d i) d i

end F2Knot

end ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot
