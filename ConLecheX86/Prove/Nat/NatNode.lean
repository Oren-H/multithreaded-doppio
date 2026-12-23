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

/-- The two words are the handles of `const Bool.true []` and `const Bool.false []`. -/
def BoolsOK (st : Store) (nT nF : Handle) (bt bf : BitVec 64) : Prop :=
  ∃ nil : Handle, st.internLs [] = some (nil, st) ∧ st.internE (.const nT nil) = some (bt.toNat, st) ∧
    st.internE (.const nF nil) = some (bf.toNat, st)

structure Args where
  st : Store
  img : StoreImg
  g : GenImg
  lr : BitVec 64
  L : BitVec 64
  lsp : List (BitVec 64)
  nT : Handle
  nF : Handle
  bt : BitVec 64
  bf : BitVec 64
  op : ConLeche.Cached.NatBinOp
  h1 : Handle
  h2 : Handle
  n1 : Nat
  n2 : Nat

variable [XHost]

/-- The cells of a nat node entry (registers of the call: `r15` = the arena `B`, `r14` = the state block `S`). -/
def NodeCells (B S : BitVec 64) (x : Args) : SepProp :=
  ((StoreCells B S x.img ∗ GenCells S x.g) ∗ LitCell S x.lr) ∗ LimbCells S x.L x.lsp ∗ BoolCells S x.bt x.bf

/-- What a return gives: the refusal before computing is `none`; a number is made (M1's `mkNatLit` on the
store at the call, the images after it) and not refused after computing; a boolean is the state block's word. The
limb space's words are any (same length); the literal word, the limb space's two words and the bool words are
kept. -/
def NodePost (x : Args) (t s : MachineData) : SepProp :=
  ⌜ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none⌝ ∗
  match opValue x.op x.n1 x.n2 with
  | .inl v => ⌜ConLeche.Cached.natResultRefused maxNat x.op (.lit (.natVal v)) = false⌝ ∗
      ((GenMadePost (x.st.mkNatLit v) x.img x.g [2] t s ∗ LitCell t.regs.r14.toBitVec x.lr) ∗
        (∃∗ lsp' : List (BitVec 64), ⌜lsp'.length = x.lsp.length⌝ ∗ LimbCells t.regs.r14.toBitVec x.L lsp') ∗
        BoolCells t.regs.r14.toBitVec x.bt x.bf)
  | .inr b => ⌜s.regs.rax.toBitVec = (if b then x.bt else x.bf)⌝ ∗
      (((StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
          LitCell t.regs.r14.toBitVec x.lr) ∗
        (∃∗ lsp' : List (BitVec 64), ⌜lsp'.length = x.lsp.length⌝ ∗ LimbCells t.regs.r14.toBitVec x.L lsp') ∗
        BoolCells t.regs.r14.toBitVec x.bt x.bf)

/-- **The contract of `nat_binop` and of `nat_big`**. -/
def binopC : Contract Args where
  pre x t := NodeCells t.regs.r15.toBitVec t.regs.r14.toBitVec x
  args x t := GenImgsOK x.st x.img x.g ∧ LitResOK x.st x.lr ∧ BoolsOK x.st x.nT x.nF x.bt x.bf ∧
    t.regs.rdi.toBitVec.toNat = opIdx x.op ∧ t.regs.rsi.toBitVec.toNat = x.h1 ∧
    t.regs.rdx.toBitVec.toNat = x.h2 ∧
    x.st.node? x.h1 = some (.e (.natLit x.n1)) ∧ x.st.node? x.h2 = some (.e (.natLit x.n2)) ∧
    x.lsp.length < 2 ^ 53
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    WrOK x.L (8 * x.lsp.length)
  post x t s := NodePost x t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s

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
