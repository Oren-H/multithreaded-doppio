import ConLecheX86.Prove.F11.RappGoFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.Rapp.GoM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rapp

open Lean Elab Tactic Meta in
/-- (debug) print the last `n` hypotheses of the goal. -/
elab "xlast" n:num : tactic => withMainContext do
  let lctx ← getLCtx
  let decls := (lctx.decls.toList.filterMap id).reverse.take n.getNat
  for d in decls do logInfo m!"{d.userName} : {d.type}"

/-- Close a branch whose taken condition contradicts the tag fact `hal`. -/
macro "xtagno" hal:ident : tactic =>
  `(tactic| (rename_i hx; rw [$hal:ident] at hx; exact absurd hx (by decide)))

variable [XHost]

end ConLecheX86.Prove.F11.Rapp.GoM
