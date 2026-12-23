import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepNC

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepShared

variable (T : TierI)

/-! ## The two leaves that had no `DK` form -/

theorem dk_paramLevels (lps : List Handle) : DK (@paramLevels RState T.I lps) :=
  dk_of_declKeep T
    (@ConLecheX86.Prove.F11.Blk.ReadBlockDecl.dk_paramLevels RState T.I
      (ConLecheX86.Prove.F11.Blk.ReadBlockDecl.stLaws_T T) lps)

scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_paramLevels)

/-- **The block's walk context keeps them**: one `paramLevels` and a pure record. -/
theorem dk_nestCtx (p : BlockShape) (fvsP : List Handle) :
    DK (@BlockShape.nestCtx RState T.I p fvsP) := by
  letI : IndCtx RState := T.I
  unfold BlockShape.nestCtx
  dkA

scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestCtx)

/-- **The member-hole accumulator keeps them**, at every index and every accumulator. Induction on the name
list; the two `none` arms are `pure`, and the step is `instPisWith` then one `fvar` intern. -/
theorem dk_nestHoles_go (ctx : NestCtx) :
    ∀ (ns : List Handle) (mm : Nat) (out : List Handle),
      DK (@nestHoles.go RState T.I ctx mm ns out) := by
  letI : IndCtx RState := T.I
  intro ns
  induction ns with
  | nil =>
    intro mm out
    simp only [nestHoles.go]
    dkA
  | cons n ns ih =>
    intro mm out
    simp only [nestHoles.go]
    dkA

/-- **`nestHoles` keeps them**, with no hypothesis. -/
theorem dk_nestHoles (ctx : NestCtx) : DK (@nestHoles RState T.I ctx) := by
  letI : IndCtx RState := T.I
  unfold nestHoles
  exact dk_nestHoles_go T ctx ctx.names 0 []

scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestHoles)

/-! ## The stage -/

/-- **`blockNestCtx` declares nothing**, with no hypothesis at all. This is `h_nctx` of
`Drv.DeclKeep.dk_checkBlockPass`, in the shape it takes it. -/
theorem dk_blockNestCtx (p : BlockShape) : DK (@blockNestCtx RState T.I p) := by
  letI : IndCtx RState := T.I
  unfold blockNestCtx
  dkA

scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_blockNestCtx)

theorem block_nest_ctx_decl {p : BlockShape} {σ σ' : RState} {v : NestCtx × List Handle}
    (h : @blockNestCtx RState T.I p σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_blockNestCtx T p σ v σ' h

end ConLecheX86.Prove.F11.Drv.DeclKeepNC
