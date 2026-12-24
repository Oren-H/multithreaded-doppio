import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.F2.Models.AliasInd
import ConLecheX86.F2.Models.AliasBlk

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun (StLaws)
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.Blk.ReadBlockDecl

namespace ConLecheX86.Prove.F11.Blk.ReadBlockDeclMk

/-- **The closure tactic for `DeclKeep`**. -/
local syntax "dkk" ("[" term,* "]")? : tactic
local macro_rules
  | `(tactic| dkk) => `(tactic| dkk [])
  | `(tactic| dkk [$ts,*]) => do
    let mut alt ← `(Lean.Parser.Tactic.tacticSeq| fail "dkk: no rule")
    for t in ts.getElems.reverse do
      alt ← `(Lean.Parser.Tactic.tacticSeq| first | exact $t | $alt)
    `(tactic| repeat' (first
      | with_reducible exact declKeep_pure _
      | with_reducible exact declKeep_fail _
      | with_reducible refine declKeep_bind ?_ (fun _ => ?_)
      | dsimp only
      | split
      | $alt))

theorem internMk_flags {st st' : Store} {v : Node} {h : Handle} (hi : st.internMk v = some (h, st')) :
    DeclFlags st st' :=
  intern_flags hi

section Gen

variable {σ : Type} [IndCtx σ]

end Gen

end ConLecheX86.Prove.F11.Blk.ReadBlockDeclMk
