import X86WP.Tactic
import X86WP.Heap.Extra
import X86WP.Loop.Tactic

open Kraken.X64

open Lean Meta Elab Tactic

open X86WP.Tac in
/-- `xentU2`: `xent` after the normaliser on the target and with `∗`-abbreviations unfolded on both sides; if
the cancellation fails, the two sides as the same factors in another order (`ac_rfl`), with the fallback lemma
named from the root so that a file which opens `SepProp` resolves it. `xentU`'s body otherwise. -/
elab "xentU2" : tactic => do
  let g ← getMainGoal
  let g ← match ← (try normTarget (← mkNormCtx) g catch _ => pure (some g)) with
    | some g' => pure g'
    | none => replaceMainGoal []; return
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let g ← if t.isAppOfArity ``X86WP.Heap.SepProp.Entails 2 then do
      let l ← unfoldFactors (t.getArg! 0)
      let r ← unfoldFactors (t.getArg! 1)
      g.replaceTargetDefEq (mkAppN t.getAppFn #[l, r])
    else pure g
  let st ← saveState
  if ← hentail g then replaceMainGoal []; return
  st.restore
  replaceMainGoal [g]
  evalTactic (← `(tactic| exact _root_.X86WP.Heap.Entails.of_eq (by ac_rfl)))

section Test

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

/-- A ghost record, as a region's cut carries it. -/
private structure PartG where
  one : SepProp
  two : SepProp

/-- A non-reducible wrapper: `unfoldFactors` leaves it an atom, so cancellation fails and the goal reaches
the fallback — the shape that breaks under this header with the engine's `xentU`. -/
private def w145Wrap (x : PartG) : SepProp := x.one ∗ x.two

example (P Q : SepProp) : w145Wrap (PartG.mk P Q) ⊢ Q ∗ P := by xentU2

example (P Q R : SepProp) : (P ∗ Q) ∗ R ⊢ R ∗ (Q ∗ P) := by xentU2

end Test
