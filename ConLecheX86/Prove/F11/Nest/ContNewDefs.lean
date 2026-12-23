import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Freeze
import ConLecheX86.Prove.F11.Nest.PosFileCode
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F7.EnvKView
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F11.Nest.ContNew

open ConLecheX86.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (dsClosedC DCArgs walkStackC WSArgs acceptC AGArgs closedM
  resB01 walkStackSig dsClosedSig acceptSig)

/-! ## The code: the five blocks of `ib_nest_cont_new` inside the file -/

variable (T : TierI)

/-! ## The cuts -/

/-- What the model computed before the frame is opened: the walk stack, the mates, the group, the states and
the image, fuel and room top at the allocation, the GRP's address, the allocation's base and the old active
head. -/
structure Mid [XHost] where
  wp : List NestHole
  mates : List Handle
  grp : List (Handle × Handle)
  σa : RState
  σb : RState
  σ1 : RState
  x1 : KImg T.V
  φ1 : Nat
  rt1 : BitVec 64
  G : BitVec 64
  L : BitVec 64
  A : BitVec 64
  ah : BitVec 64

variable [XHost]

inductive Cut
  | entry
  | cell (M : Mid T) (j : Nat)
  | frame (M : Mid T)
  | done (M : Mid T) (v : NestFieldKind × NestState) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
      (rt' : BitVec 64)

end ConLecheX86.Prove.F11.Nest.ContNew
