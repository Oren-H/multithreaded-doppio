import ConLecheX86.Prove.F11.ExtKeep.Base
import ConLecheX86.Prove.F11.KeepsFlagsTier

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot

namespace ConLecheX86.Prove.F11.ExtKeep.TierLaw

section Law

variable (T : TierI)

/-- **The tier law at `ExtTop`**: a successful `infer`, `defeq`, `whnf` or `inferIO` of the knot,
at every view, rank and tower, and a successful `checkConstantVal` of the tier's context, extend the store. -/
def KeepsExtTop : Prop :=
  (∀ fe n e,
    (∀ d h σ r σ', (T.K fe n e).infer d h σ = .ok (r, σ') → ExtTop σ.store σ'.store) ∧
    (∀ d a b σ r σ', (T.K fe n e).defeq d a b σ = .ok (r, σ') → ExtTop σ.store σ'.store) ∧
    (∀ d h σ r σ', (T.K fe n e).whnf d h σ = .ok (r, σ') → ExtTop σ.store σ'.store) ∧
    (∀ d h σ r σ', (T.K fe n e).inferIO d h σ = .ok (r, σ') → ExtTop σ.store σ'.store)) ∧
  (∀ fe cv a b c σ v σ', T.I.checkConstantVal fe cv a b c σ = .ok (v, σ') → ExtTop σ.store σ'.store)

end Law

/-- **`ensureSortK` extends the store**: one `whnf` of the knot, then a read of the answer's view. -/
theorem kExtKeep_ensureSortK {k : KnotH} (hk : KnotKeepsX k) (d : Nat) (i : Handle) :
    KExtKeep (ensureSortK k d i) := by
  refine kExtKeep_bind (hk.whnf d i) (fun w => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame Knot.kStateSame_get) (fun s => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_throw _
  · exact kExtKeep_throw _

end ConLecheX86.Prove.F11.ExtKeep.TierLaw
