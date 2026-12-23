import X86WP.Loop.Tactic

open Kraken.X64

/-- `xcutm j`: `exit_cut` at the cut `j` WITHOUT `xcut`'s definitional normalisation of the stepped state (which
sends the kernel into deep recursion on these states); the three goals are left as they are. -/
macro "xcutm " j:term : tactic =>
  `(tactic| refine X86WP.Loop.exit_cut $j rfl (fun $(Lean.mkIdent `m) $(Lean.mkIdent `hm) => ⟨?_, ?_, ?_⟩))

open Lean Elab Tactic Meta in
/-- `xexact h`: close the goal with `h` only when its type IS the goal (no definitional unfolding for the kernel to
redo on a stepped state). -/
elab "xexact " h:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← Term.elabTerm h none
  let ty ← instantiateMVars (← inferType e)
  let tgt ← instantiateMVars (← g.getType)
  if ty.consumeMData == tgt.consumeMData then
    g.assign e; replaceMainGoal []
  else throwError "xexact: the types differ:{indentExpr ty}\nand the goal{indentExpr tgt}"

macro "xn " h:term : tactic => `(tactic| (xnormt; xexact $h))
