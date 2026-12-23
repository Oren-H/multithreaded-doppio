import ConLecheX86.Prove.Nat.NatNode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Nat.Node

/-- The ghosts of `nat_succ` / `nat_pred`: the store's images, the literal word, the limb space, the node. -/
structure SuccArgs where
  st : Store
  img : StoreImg
  g : GenImg
  lr : BitVec 64
  L : BitVec 64
  lsp : List (BitVec 64)
  h : Handle
  n : Nat

variable [XHost]

/-- The cells of `nat_succ` / `nat_pred` / `nat_from_dec`: the store, T_GEN, the literal word, the limb space. -/
def EntryCells (B S : BitVec 64) (img : StoreImg) (g : GenImg) (lr L : BitVec 64) (lsp : List (BitVec 64)) :
    SepProp :=
  ((StoreCells B S img ∗ GenCells S g) ∗ LitCell S lr) ∗ LimbCells S L lsp

/-- The answer `mkNatLit v` made on the store at the call; the limb space's words any (same length). -/
def MadePost (st : Store) (img : StoreImg) (g : GenImg) (lr L : BitVec 64) (lsp : List (BitVec 64)) (v : Nat)
    (t s : MachineData) : SepProp :=
  (GenMadePost (st.mkNatLit v) img g [2] t s ∗ LitCell t.regs.r14.toBitVec lr) ∗
    (∃∗ lsp' : List (BitVec 64), ⌜lsp'.length = lsp.length⌝ ∗ LimbCells t.regs.r14.toBitVec L lsp')

/-- The arguments of `nat_succ` / `nat_pred` (`pos`: `n ≥ 1` for `nat_pred`). -/
def SuccArgsOK (x : SuccArgs) (t : MachineData) : Prop :=
  GenImgsOK x.st x.img x.g ∧ LitResOK x.st x.lr ∧ t.regs.rdi.toBitVec.toNat = x.h ∧
    x.st.node? x.h = some (.e (.natLit x.n)) ∧ x.lsp.length < 2 ^ 53

/-- **The contract of `nat_succ`.** -/
def succC : Contract SuccArgs where
  pre x t := EntryCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.g x.lr x.L x.lsp
  args x t := SuccArgsOK x t
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧ WrOK x.L (8 * x.lsp.length)
  post x t s := ⌜ConLeche.Cached.natSizeBytes (x.n + 1) ≤ maxNat⌝ ∗
    MadePost x.st x.img x.g x.lr x.L x.lsp (x.n + 1) t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s

/-- Non-empty ASCII digits (bytes 48..57). -/
def Digits (ds : List UInt8) : Prop := ds ≠ [] ∧ ∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57

end ConLecheX86.Prove.Nat.Node
