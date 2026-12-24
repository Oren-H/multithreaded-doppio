import ConLecheX86.F2.Prove.Walk.AbsGrow
import ConLecheX86.Compose.Bridge.AbsKnot
import X86WP.Mech.Conseq
import X86WP.Heap.Extra
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.Prove.Walk.AbsC
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.M3a.AbstractLink
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Walk.AbsC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept

namespace ConLecheX86.F2.Compose.Bridge.AbsKnot
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The model and handles -/

/-! ## The kept image -/

/-- The new kept image: the walk's generation and area replaced. -/
def keptOfA (k : ConLecheX86.F2.Prove.View.KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    ConLecheX86.F2.Prove.View.KeptW := { k with gen := gen', walk := ws' }

variable [XHost]

/-- The abbreviation of the entry view. -/
abbrev viewA (vi0 : StoreTImg) (st0 : Store) : Tables2 :=
  ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0

/-! ## `abs_range` -/

/-! ## `abs1` -/

end ConLecheX86.F2.Compose.Bridge.AbsKnot
