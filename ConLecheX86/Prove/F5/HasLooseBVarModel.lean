import ConLecheX86.M3b.ProjGuard
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkBase

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F5.HLB

/-! ## The disjunction of two optional answers, in the models' order -/

/-! ## The children of a node that decodes -/

/-! ## The arms of `looseBVarInS` -/

section arms
variable {st : Store} {w : Nat} {h d : Nat}

end arms

/-! ## (1) Totality -/

/-! ## (2) `looseBVarBS` is `looseBVarInS` at the window 1 -/

/-! ## (3) The app arm in the text's order -/

/-! ## The bridge to M3b's monadic readers -/

/-- `hasLooseBVarInH d w e` (M3b) run on a state whose store answers `b`: returns `b`, the state unchanged. -/
theorem hasLooseBVarInH_run {σ : RState} {d w e : Nat} {b : Bool}
    (h : (if w = 0 then some false else looseBVarInS σ.store w e d) = some b) :
    (hasLooseBVarInH d w e).run σ = .ok (b, σ) := by
  by_cases hw : w = 0
  · simp only [hw, ite_true, Option.some.injEq] at h
    subst h
    simp only [hasLooseBVarInH, hw, ite_true]
    rfl
  · simp only [hw, ite_false] at h
    simp only [hasLooseBVarInH, hw, ite_false, Red.readS, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind]
    rw [h]
    rfl

end ConLecheX86.Prove.F5.HLB
