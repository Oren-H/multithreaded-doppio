import ConLecheX86.Prove.F11.ExtKeep.NestWalk

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.ExtKeep.PosWalk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk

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

end ConLecheX86.Prove.F11.ExtKeep.PosWalk
