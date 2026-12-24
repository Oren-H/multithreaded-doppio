import ConLecheX86.Prove.F7.LeafModel
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Mech.Contract
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F7.IotaB.Leaf

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The cells -/

def WalkCells (S lim : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + 56#64) ↦₆₄ lim) ∗ ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)

def BlkCells (sb : BitVec 64) : Bool → Blk → SepProp
  | false, b => ConLecheX86.Prove.Store.pointsToWords32 sb b.F ∗ ((sb + 4096#64) ↦₆₄ BitVec.ofNat 64 b.c) ∗ memRegion (sb + 4104#64) 16
  | true, b => ConLecheX86.Prove.Store.pointsToWords32 sb b.F ∗ memRegion (sb + 4096#64) 24

/-! ## `leaf_go` -/

variable [XHost]

/-! ## `leaf_guard` -/

end ConLecheX86.Prove.F7.IotaB.Leaf
