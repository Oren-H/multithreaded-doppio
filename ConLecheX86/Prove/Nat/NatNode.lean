-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.Nat.LimbHelp
import ConLecheX86.Prove.Store.GenMakers
import ConLeche.Cached.StateC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Nat.Node

/-- con-leche's default maximum numeral size in bytes. -/
abbrev maxNat : Nat := ConLeche.Cached.maxNatSizeDefault

/-- `NatBinOp`'s constructor index. -/
def opIdx : ConLeche.Cached.NatBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .pow => 3 | .beq => 4 | .ble => 5 | .div => 6 | .mod => 7
  | .gcd => 8 | .land => 9 | .lor => 10 | .xor => 11 | .shiftLeft => 12 | .shiftRight => 13

/-- The value of `NatBinOp.result op a b`: a number, or a boolean for `beq` / `ble`. The same
definition as M3c's `natBinOpValue`. -/
def opValue : ConLeche.Cached.NatBinOp → Nat → Nat → Sum Nat Bool
  | .add, a, b => .inl (a + b)
  | .sub, a, b => .inl (a - b)
  | .mul, a, b => .inl (a * b)
  | .pow, a, b => .inl (a ^ b)
  | .beq, a, b => .inr (decide (a = b))
  | .ble, a, b => .inr (decide (a ≤ b))
  | .div, a, b => .inl (a / b)
  | .mod, a, b => .inl (a % b)
  | .gcd, a, b => .inl (Nat.gcd a b)
  | .land, a, b => .inl (Nat.land a b)
  | .lor, a, b => .inl (Nat.lor a b)
  | .xor, a, b => .inl (Nat.xor a b)
  | .shiftLeft, a, b => .inl (Nat.shiftLeft a b)
  | .shiftRight, a, b => .inl (Nat.shiftRight a b)

/-- The limb space: its base and size words in the state block, and its words. -/
def LimbCells (S L : BitVec 64) (lsp : List (BitVec 64)) : SepProp :=
  ((S + 712#64) ↦₆₄ L) ∗ ((S + 720#64) ↦₆₄ BitVec.ofNat 64 lsp.length) ∗ (L ↦₆₄* lsp)

/-- The words `S_BOOL_TRUE`, `S_BOOL_FALSE` of the state block. -/
def BoolCells (S bt bf : BitVec 64) : SepProp := ((S + 728#64) ↦₆₄ bt) ∗ ((S + 736#64) ↦₆₄ bf)

variable [XHost]

/-! ## The refusals on small numbers (pure) -/

theorem natSizeBytes_small {v : Nat} (h : v < 2 ^ 64) : ConLeche.Cached.natSizeBytes v = 8 := by
  unfold ConLeche.Cached.natSizeBytes
  by_cases h0 : v = 0
  · subst h0; rfl
  · have := (Nat.log2_lt h0).2 h
    rw [Nat.div_eq_of_lt this]

theorem resultRefused_small (op : ConLeche.Cached.NatBinOp) {v : Nat} (h : v < 2 ^ 64) :
    ConLeche.Cached.natResultRefused maxNat op (.lit (.natVal v)) = false := by
  cases op <;> simp [ConLeche.Cached.natResultRefused, natSizeBytes_small h, maxNat,
    ConLeche.Cached.maxNatSizeDefault]

theorem opRefusal_other (m : Nat) (op : ConLeche.Cached.NatBinOp) (a b : Nat) (hp : op ≠ .pow)
    (hs : op ≠ .shiftLeft) : ConLeche.Cached.natOpRefusal m op a b = none := by
  cases op <;> first | rfl | exact absurd rfl hp | exact absurd rfl hs

end ConLecheX86.Prove.Nat.Node
