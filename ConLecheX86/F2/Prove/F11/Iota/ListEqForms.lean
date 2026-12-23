import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.ListEqForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

section Forms

variable [XHost]

variable (T : TierI)

/-- **`ib_list_lvl_eq`** (proposed form): M4b `listLvlEq as bs`. -/
def listLvlEqCA (nd : Nat) : Contract (IArgs T LL) :=
  ibKW T (sigLLA LiveE nd) (fun x _ => @listLvlEq RState T.I x.as x.bs) (fun _ => True)

/-- **`ib_list_ann_eq`** (proposed form): M4b `listAnnEq fe as bs`. -/
def listAnnEqCA (nd : Nat) : Contract (IArgs T LL) :=
  ibKW T (sigLLA LiveE nd) (fun x fe => @listAnnEqF2 RState T.I fe x.as x.bs) (fun _ => True)

end Forms

/-! ## The u32 read inside a word list -/

end ConLecheX86.F2.Prove.F11.Iota
