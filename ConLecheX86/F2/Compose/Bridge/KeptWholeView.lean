import ConLecheX86.F2.Compose.Bridge.KeptWhole
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.View.LitView
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.LinkF8.Ct
import ConLecheX86.Compose.LinkF8.CtCross
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Compose.Bridge.KeptLbv
import ConLecheX86.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

variable [XHost]

/-- **A kept-table view of `V` is one of `KView.withEnv V`** (`withEnv` changes only the environment part). -/
def KeptKRel.withEnv {L2 : Lim2} {V : ConLecheX86.F2.Prove.F7.KView}
    (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) :
    ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv V) where
  xi := K.xi
  pi := K.pi
  hi := K.hi
  li := K.li
  t1m := K.t1m
  t2m := K.t2m
  rest := K.rest
  cells := K.cells
  lenW := K.lenW
  lenRest := K.lenRest
  lenCells := K.lenCells
  lenOK := K.lenOK
  krel := K.krel
  lrel := K.lrel
  lbound := K.lbound
  hbound := K.hbound
  live := K.live
  llive := K.llive
  acc := K.acc
  rbase := K.rbase
  back := K.back
  bump := K.bump
  bumpPop := K.bumpPop

/-- **LBV's view of `V` is one of `KView.withEnv V`** (`withEnv` changes only the environment part). -/
def KeptLbv.withEnv {L2 : Lim2} {V : ConLecheX86.F2.Prove.F7.KView}
    {K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V}
    (L : ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv L2 V K) :
    ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv V) K.withEnv where
  lbvI := L.lbvI
  krest := L.krest
  cells := L.cells
  ok := L.ok
  acc := L.acc
  back := L.back

end ConLecheX86.F2.Compose.Bridge.Kept
