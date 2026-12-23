import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86Text.F11IotaRead1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F5.SpineC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.MinorsFrom

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-- What `isMinorAt` answers when the head of the binder's conclusion is the node `v` (`n` binders passed). -/
def minB (mot q n : Nat) : NodeE → Bool
  | .bvar m => if mot < q then m == n + (q - 1 - mot) else false
  | _ => false

section Runs

variable [I : IndCtx RState]

theorem viewBVar_def (h : Handle) : (viewBVar h : AM RState (Option Nat)) =
    (do match (← getStore).viewE? h with | some (.bvar i) => pure (some i) | _ => pure none) := rfl

variable (hI : ILaw I)
include hI

end Runs

section Steps

variable [I : IndCtx RState]

theorem minorsFrom_lt {pre : List Handle} {mot q : Nat} (hq : q < pre.length) :
    (minorsFrom pre mot q : AM RState (List Nat)) = (do
      let b ← isMinorAt pre mot q
      let rest ← minorsFrom pre mot (q + 1)
      if b then pure (q :: rest) else pure rest) := by
  rw [minorsFrom, if_pos hq]

theorem minorsFrom_ge {pre : List Handle} {mot q : Nat} (hq : ¬ q < pre.length) (σ : RState) :
    (minorsFrom pre mot q : AM RState (List Nat)) σ = .ok ([], σ) := by
  rw [minorsFrom, if_neg hq]; rfl

end Steps

end ConLecheX86.Prove.F11.Iota.MinorsFrom
