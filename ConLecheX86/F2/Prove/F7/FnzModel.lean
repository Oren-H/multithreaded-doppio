import ConLecheX86.M3a.Iota
import ConLecheX86.M3a.Shared
import ConLecheX86.M3a.IotaRead
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.F7.KZero
import ConLecheX86.Prove.F7.FormerSortLoop
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.FnzModel
import ConLecheX86.Hand.Lx.UlsCode

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.FnzModel
open_if_ns ConLecheX86.Prove.F7.FnzModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The pure walk `Red.piResultS` -/

/-! ## The reader `formerResSortH` -/

/-! ## `formerNeverZeroH`, one arm at a time -/

/-- **The stored-sort arm**: the stored type already ends in a sort, so the model substitutes the comparand
levels into it and answers its zero-ness. -/
theorem m_sort_arm {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {cvT : CValH} {caps : IndCapsH}
    {us : List Handle} {σ σ1 : RState} {s s' : Handle} {l : Level}
    (h1 : formerResSortH cvT.type σ = .ok (some s, σ))
    (h2 : Red.substLHF2 cvT.lps us s σ = .ok (s', σ1))
    (h3 : σ1.store.decodeL s' = some l) :
    formerNeverZeroHF2 fe eager k d cvT caps us σ = .ok ((Level.zeronessOf l).isNever, σ1) := by
  rw [formerNeverZeroHF2]
  rm_simp [h1, h2, zeronessNeverD_ok h3]

/-- **The walk arm, answered**: the stored type does not end in a sort, so the model instantiates its level
parameters and runs `formerSortLoopH` over the family's parameters and indices; a `some` is the level whose
zero-ness is the answer. -/
theorem m_walk_arm_some {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {cvT : CValH} {caps : IndCapsH}
    {us : List Handle} {σ σ1 σ2 : RState} {ty s : Handle} {l : Level}
    (h1 : formerResSortH cvT.type σ = .ok (none, σ))
    (h2 : Red.instLPHF2 cvT.lps us cvT.type σ = .ok (ty, σ1))
    (h3 : formerSortLoopHF2 k d (caps.nparams + caps.nIdx) ty σ1 = .ok (some s, σ2))
    (h4 : σ2.store.decodeL s = some l) :
    formerNeverZeroHF2 fe eager k d cvT caps us σ = .ok ((Level.zeronessOf l).isNever, σ2) := by
  rw [formerNeverZeroHF2]
  rm_simp [h1, h2, h3, zeronessNeverD_ok h4]

/-- **The walk arm, unanswered**: `formerSortLoopH` gives up, and the model answers `false`. -/
theorem m_walk_arm_none {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {cvT : CValH} {caps : IndCapsH}
    {us : List Handle} {σ σ1 σ2 : RState} {ty : Handle}
    (h1 : formerResSortH cvT.type σ = .ok (none, σ))
    (h2 : Red.instLPHF2 cvT.lps us cvT.type σ = .ok (ty, σ1))
    (h3 : formerSortLoopHF2 k d (caps.nparams + caps.nIdx) ty σ1 = .ok (none, σ2)) :
    formerNeverZeroHF2 fe eager k d cvT caps us σ = .ok (false, σ2) := by
  rw [formerNeverZeroHF2]
  rm_simp [h1, h2, h3]

/-! ## The walk ends somewhere, from `Store.WF` alone -/

end ConLecheX86.F2.Prove.F7.FnzModel

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

export ConLecheX86.F2.Prove.F7.FnzModel (m_sort_arm m_walk_arm_some m_walk_arm_none)

end ConLecheX86.F2.Prove.F7
