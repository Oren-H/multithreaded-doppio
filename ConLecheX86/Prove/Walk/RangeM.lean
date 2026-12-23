import ConLecheX86.Prove.Walk.InstRevStable
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.MkApp
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Walk.Range

variable [XHost]

/-! ## The model's top level -/

/-! ## Opening a callee's post; ends -/

/-! ## Outcomes -/

/-! ## The cut table -/

/-- A goal printer (development only). -/
syntax "xshow" : tactic
macro_rules
  | `(tactic| xshow) => `(tactic| all_goals (run_tac do
      let g ← Lean.Elab.Tactic.getMainGoal
      g.withContext do
        let mut hs : Lean.MessageData := m!""
        for d in (← Lean.getLCtx) do
          if d.userName.hasMacroScopes && !d.isImplementationDetail then
            hs := hs ++ m!"\n  {d.userName} : {d.type}"
        Lean.logInfo m!"--- HYPS {hs}\n--- GOAL {← g.getType}"))

/-! ## The calls: helpers -/

/-! ## The contract is met -/

end ConLecheX86.Prove.Walk.Range
