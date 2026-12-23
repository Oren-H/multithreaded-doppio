import ConLecheX86.Prove.F11.BelowKeep.NestWalk

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.BelowKeep.PosWalk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.Shared
open scoped ConLecheX86.Prove.F11.BelowKeep.Replace
open scoped ConLecheX86.Prove.F11.BelowKeep.NestWalk

variable (T : TierI)

/-- **`piDomsOcc` keeps the words**: by recursion on the binder count; the tag read, the binder view and the
occurrence walk. -/
theorem dkx_piDomsOcc (names : List Handle) (lo hi : Nat) :
    ∀ (n : Nat) (e : Handle), DKX (@piDomsOcc RState T.I names lo hi n e) := by
  intro n
  induction n with
  | zero => intro e; unfold piDomsOcc; dkY
  | succ n ih => intro e; unfold piDomsOcc; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_piDomsOcc)

/-- **`nestRootCanon` keeps the words**, given the same for `nestCanonCrest`. -/
theorem dkx_nestRootCanon
    (h_canon : ∀ names us n cty, DKX (@nestCanonCrest RState T.I names us n cty))
    (ctx : NestCtx) (cv : CValH) : DKX (@nestRootCanon RState T.I ctx cv) := by
  unfold nestRootCanon; dkY

/-- **`nestUniformOk` keeps the words**, given the same for `nestCanonCrest`. -/
theorem dkx_nestUniformOk
    (h_canon : ∀ names us n cty, DKX (@nestCanonCrest RState T.I names us n cty))
    (ctx : NestCtx) (cv : CValH) : DKX (@nestUniformOk RState T.I ctx cv) := by
  have hrc := dkx_nestRootCanon T h_canon
  unfold nestUniformOk; dkY

/-- **`List.allM` of a body that keeps the words keeps them** (the same proof as
`ClassRecsRulesDeclKeep.dkx_allM`, kept here so that this file does not import that one). -/
theorem dkx_allMPos {α : Type} {p : α → AM RState Bool} (hp : ∀ a, DKX (p a)) :
    ∀ l : List α, DKX (l.allM p) := by
  intro l
  induction l with
  | nil => unfold List.allM; exact DKX.pure _
  | cons a as ih =>
    unfold List.allM
    refine DKX.bind (hp a) fun b => ?_
    split
    · exact ih
    · exact DKX.pure _

/-- **`nestUniform` keeps the words**, given the same for `nestCanonCrest`: by recursion on the members. -/
theorem dkx_nestUniform
    (h_canon : ∀ names us n cty, DKX (@nestCanonCrest RState T.I names us n cty))
    (ctx : NestCtx) : ∀ css : List (List (CValH × Nat)), DKX (@nestUniform RState T.I ctx css) := by
  intro css
  induction css with
  | nil => unfold nestUniform; exact DKX.pure _
  | cons cs css ih =>
    unfold nestUniform
    refine DKX.bind (dkx_allMPos (fun c => dkx_nestUniformOk T h_canon ctx c.1) cs) fun b => ?_
    split
    · exact ih
    · exact DKX.fail _

/-- **`nestRoot` keeps the words**, given the same for `nestCtors`: by recursion on the members. -/
theorem dkx_nestRoot
    (h_ctors : ∀ mode fe ctx root fuel prog hi us ds names holes cs ns outs,
      DKX (@nestCtors RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs))
    (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle) :
    ∀ (css : List (List (CValH × Nat))) (ns : NestState)
      (outs : List (List (List NestFieldKind × Handle))),
      DKX (@nestRoot RState T.I mode fe ctx holes css ns outs) := by
  intro css
  induction css with
  | nil => intro ns outs; unfold nestRoot; exact DKX.pure _
  | cons cs css ih => intro ns outs; unfold nestRoot; dkY

/-- **`checkAbsCtorSorts` keeps the words**, with the tier's law: by recursion on the constructors. -/
theorem dkx_checkAbsCtorSorts (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV)
    (ctx : NestCtx) (isProp : Bool) :
    ∀ (cs : List (CValH × Nat)) (os : List (List NestFieldKind × Handle)),
      DKX (@checkAbsCtorSorts RState T.I mode fe ctx isProp cs os) := by
  intro cs
  induction cs with
  | nil => intro os; unfold checkAbsCtorSorts; exact DKX.pure _
  | cons c cs ih =>
    intro os
    cases os with
    | nil => unfold checkAbsCtorSorts; exact DKX.pure _
    | cons o os => unfold checkAbsCtorSorts; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkAbsCtorSorts)

/-- **`checkAbsCtorSortsAll` keeps the words**, with the tier's law: by recursion on the members. -/
theorem dkx_checkAbsCtorSortsAll (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV)
    (ctx : NestCtx) (isProp : Bool) :
    ∀ (css : List (List (CValH × Nat))) (oss : List (List (List NestFieldKind × Handle))),
      DKX (@checkAbsCtorSortsAll RState T.I mode fe ctx isProp css oss) := by
  intro css
  induction css with
  | nil => intro oss; unfold checkAbsCtorSortsAll; exact DKX.pure _
  | cons cs css ih =>
    intro oss
    cases oss with
    | nil => unfold checkAbsCtorSortsAll; exact DKX.pure _
    | cons os oss => unfold checkAbsCtorSortsAll; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkAbsCtorSortsAll)

end ConLecheX86.Prove.F11.BelowKeep.PosWalk
