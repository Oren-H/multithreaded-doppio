import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.M3a.RedBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.F2.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.F2.Prove.F11.Iota

syntax "rm_simp_at" ("[" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| rm_simp_at $[[$ls,*]]? $[$loc]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| simp [$ls,*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, set, StateT.set,
      MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] $[$loc]?)

variable [I : IndCtx RState]

/-! ## The views and the small helpers -/

/-! ## `stripPis`: a successful strip answers exactly `k` domains -/

/-! ## The `mapM` of `exprDropVars`, prefix by prefix (the loop's invariant) -/

theorem mapM_take_step {xs : List Handle} {nIdx j : Nat} {σ σj σj' : RState} {ps : List Handle} {p : Handle}
    (hj : j < xs.length)
    (hpre : ((xs.take j).mapM (exprDropVarsF2 nIdx) : AM RState (List Handle)) σ = .ok (ps, σj))
    (hstep : (exprDropVarsF2 nIdx xs[j] : AM RState Handle) σj = .ok (p, σj')) :
    ((xs.take (j + 1)).mapM (exprDropVarsF2 nIdx) : AM RState (List Handle)) σ = .ok (ps ++ [p], σj') := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some]
  rw [List.mapM_append]
  rm_simp [hpre, hstep]

end ConLecheX86.F2.Prove.F11.Iota.RecOfM
