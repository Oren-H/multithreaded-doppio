import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.BlockNestCtxDeclKeep
import ConLecheX86.Prove.F11.Drv.NestWalkDeclKeep
import ConLecheX86.M4b.BlockInstall
import ConLecheX86.M4b.Positivity

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.Drv.DeclKeepPos

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.DeclKeepA
open scoped ConLecheX86.Prove.F11.DeclKeepA
open scoped ConLecheX86.Prove.F11.Drv.DeclKeepShared
open scoped ConLecheX86.Prove.F11.Drv.DeclKeepNC

variable (T : TierI)

/-- **`piDomsOcc` keeps the words**: by recursion on the binder count; the tag read, the binder view and the
occurrence walk. -/
theorem dk_piDomsOcc (names : List Handle) (lo hi : Nat) :
    ∀ (n : Nat) (e : Handle), DK (@piDomsOcc RState T.I names lo hi n e) := by
  intro n
  induction n with
  | zero => intro e; unfold piDomsOcc; dkA
  | succ n ih => intro e; unfold piDomsOcc; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_piDomsOcc)

/-- **`nestRootCanon` keeps the words**, given the same for `nestCanonCrest`. -/
theorem dk_nestRootCanon
    (h_canon : ∀ names us n cty, DK (@nestCanonCrest RState T.I names us n cty))
    (ctx : NestCtx) (cv : CValH) : DK (@nestRootCanon RState T.I ctx cv) := by
  unfold nestRootCanon; dkA

/-- **`nestUniformOk` keeps the words**, given the same for `nestCanonCrest`. -/
theorem dk_nestUniformOk
    (h_canon : ∀ names us n cty, DK (@nestCanonCrest RState T.I names us n cty))
    (ctx : NestCtx) (cv : CValH) : DK (@nestUniformOk RState T.I ctx cv) := by
  have hrc := dk_nestRootCanon T h_canon
  unfold nestUniformOk; dkA

/-- **`List.allM` of a body that keeps the words keeps them** (the same proof as
`ClassRecsRulesDeclKeep.dk_allM`, kept here so that this file does not import that one). -/
theorem dk_allMPos {α : Type} {p : α → AM RState Bool} (hp : ∀ a, DK (p a)) :
    ∀ l : List α, DK (l.allM p) := by
  intro l
  induction l with
  | nil => unfold List.allM; exact DK.pure _
  | cons a as ih =>
    unfold List.allM
    refine DK.bind (hp a) fun b => ?_
    split
    · exact ih
    · exact DK.pure _

/-- **`nestUniform` keeps the words**, given the same for `nestCanonCrest`: by recursion on the members. -/
theorem dk_nestUniform
    (h_canon : ∀ names us n cty, DK (@nestCanonCrest RState T.I names us n cty))
    (ctx : NestCtx) : ∀ css : List (List (CValH × Nat)), DK (@nestUniform RState T.I ctx css) := by
  intro css
  induction css with
  | nil => unfold nestUniform; exact DK.pure _
  | cons cs css ih =>
    unfold nestUniform
    refine DK.bind (dk_allMPos (fun c => dk_nestUniformOk T h_canon ctx c.1) cs) fun b => ?_
    split
    · exact ih
    · exact DK.fail _

/-- **`nestRoot` keeps the words**, given the same for `nestCtors`: by recursion on the members. -/
theorem dk_nestRoot
    (h_ctors : ∀ mode fe ctx root fuel prog hi us ds names holes cs ns outs,
      DK (@nestCtors RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs))
    (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle) :
    ∀ (css : List (List (CValH × Nat))) (ns : NestState)
      (outs : List (List (List NestFieldKind × Handle))),
      DK (@nestRoot RState T.I mode fe ctx holes css ns outs) := by
  intro css
  induction css with
  | nil => intro ns outs; unfold nestRoot; exact DK.pure _
  | cons cs css ih => intro ns outs; unfold nestRoot; dkA

/-- **`checkAbsCtorSorts` keeps the words**, with the tier's law: by recursion on the constructors. -/
theorem dk_checkAbsCtorSorts (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV)
    (ctx : NestCtx) (isProp : Bool) :
    ∀ (cs : List (CValH × Nat)) (os : List (List NestFieldKind × Handle)),
      DK (@checkAbsCtorSorts RState T.I mode fe ctx isProp cs os) := by
  intro cs
  induction cs with
  | nil => intro os; unfold checkAbsCtorSorts; exact DK.pure _
  | cons c cs ih =>
    intro os
    cases os with
    | nil => unfold checkAbsCtorSorts; exact DK.pure _
    | cons o os => unfold checkAbsCtorSorts; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkAbsCtorSorts)

/-- **`checkAbsCtorSortsAll` keeps the words**, with the tier's law: by recursion on the members. -/
theorem dk_checkAbsCtorSortsAll (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV)
    (ctx : NestCtx) (isProp : Bool) :
    ∀ (css : List (List (CValH × Nat))) (oss : List (List (List NestFieldKind × Handle))),
      DK (@checkAbsCtorSortsAll RState T.I mode fe ctx isProp css oss) := by
  intro css
  induction css with
  | nil => intro oss; unfold checkAbsCtorSortsAll; exact DK.pure _
  | cons cs css ih =>
    intro oss
    cases oss with
    | nil => unfold checkAbsCtorSortsAll; exact DK.pure _
    | cons os oss => unfold checkAbsCtorSortsAll; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkAbsCtorSortsAll)

theorem dk_checkBlockPositivity (hT : KeepsFlags T)
    (h_canon : ∀ names us n cty, DK (@nestCanonCrest RState T.I names us n cty))
    (h_ctors : ∀ mode fe ctx root fuel prog hi us ds names holes cs ns outs,
      DK (@nestCtors RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs))
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) :
    DK (@checkBlockPositivity RState T.I mode fe p) := by
  have hu := dk_nestUniform T h_canon
  have hr := dk_nestRoot T h_ctors mode fe
  have hn := DeclKeepNC.dk_blockNestCtx T
  unfold checkBlockPositivity; dkA

theorem dk_checkBlockPositivity_closed (hT : KeepsFlags T)
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) :
    DK (@checkBlockPositivity RState T.I mode fe p) :=
  dk_checkBlockPositivity T hT (NestWalkDK.dk_nestCanonCrest T)
    (fun mode fe ctx root fuel prog hi us ds names holes cs ns outs =>
      NestWalkDK.dk_nestCtors T hT mode fe ctx root fuel cs prog hi us ds names holes ns outs)
    mode fe p

end ConLecheX86.Prove.F11.Drv.DeclKeepPos
