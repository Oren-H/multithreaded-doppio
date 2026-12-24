import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.Prove.Kept

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The view's read -/

/-- The low half of word 3 of the node of `k`: the constant-type memo's slot (`0` = miss). -/
def ctyRead (ws : List (BitVec 64)) (k : Nat) : Nat := (ws.getD (k + 3) 0#64).toNat % 2 ^ 32

/-- The high half of word 3 of the node of `k`: the constant-value memo's slot (`0` = miss). -/
def cvalRead (ws : List (BitVec 64)) (k : Nat) : Nat := (ws.getD (k + 3) 0#64).toNat / 2 ^ 32

variable [XHost]

end ConLecheX86.Prove.Kept
