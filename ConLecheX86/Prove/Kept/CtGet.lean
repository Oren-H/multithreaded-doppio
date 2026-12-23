import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86Text.F8BMemo1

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

/-- The ghost values of a call: the arena words and the key handle. -/
structure HArgs where
  ws : List (BitVec 64)
  k : Nat

variable [XHost]

/-- The contract of a half-word probe (`hi = false`: `kr_ctty_get`, `true`: `kr_ctval_get`): `rdi = k` (a handle,
zero-extended) with the node's word 3 inside the arena; returns the half in `rax`; the arena unchanged. -/
def halfGetC (hi : Bool) : Contract HArgs where
  pre x t := t.regs.r15.toBitVec ↦₆₄* x.ws
  args x t := t.regs.rdi.toBitVec.toNat = x.k ∧ x.k + 3 < x.ws.length ∧ x.ws.length ≤ 2 ^ 32
  post x t _ := t.regs.r15.toBitVec ↦₆₄* x.ws
  res x _ s := s.regs.rax.toBitVec.toNat = if hi then cvalRead x.ws x.k else ctyRead x.ws x.k
  acc x t := RdOK t.regs.r15.toBitVec (8 * x.ws.length)

end ConLecheX86.Prove.Kept
