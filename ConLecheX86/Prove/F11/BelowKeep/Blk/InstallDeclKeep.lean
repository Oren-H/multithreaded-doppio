import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.M4b.Positivity

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Prove.F11.BelowKeep.Blk.InstKeep

variable (T : TierI)

theorem dkx_mentionsAnyGo (names : List Handle) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DKX (@Ind.mentionsAnyGo RState T.I names memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; rw [@Ind.mentionsAnyGo.eq_def RState T.I]; dkY
  | succ fuel ih => intro memo h; rw [@Ind.mentionsAnyGo.eq_def RState T.I]; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_mentionsAnyGo)

theorem dkx_mentionsAnyConst (names : List Handle) (e : Handle) :
    DKX (@Ind.mentionsAnyConst RState T.I names e) := by
  unfold Ind.mentionsAnyConst
  exact DKX.bind (dkx_mentionsAnyGo T names _ _ _) (fun _ => DKX.pure _)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_mentionsAnyConst)

end ConLecheX86.Prove.F11.BelowKeep.Blk.InstKeep
