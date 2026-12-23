import ConLecheX86.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.Nat.NatNode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Node

open ConLecheX86.Prove.Nat.Node (maxNat LimbCells Digits)

structure SuccArgs where
  st : Store
  img : StoreImg2
  g : GenImg
  lr : BitVec 64
  L : BitVec 64
  lsp : List (BitVec 64)
  h : Handle
  n : Nat

variable [XHost]

/-- The cells of `nat_succ` / `nat_pred` / `nat_from_dec`: the store, T_GEN, the literal word, the limb space. -/
def EntryCells (B S : BitVec 64) (img : StoreImg2) (g : GenImg) (lr L : BitVec 64) (lsp : List (BitVec 64)) :
    SepProp :=
  ((StoreCells2 B S img ∗ GenCells S g) ∗ LitCell S lr) ∗ LimbCells S L lsp

/-- The answer `mkNatLitC2 v` made on the store at the call, the pad at `litPad`; the limb space's words any (same
length). -/
def MadePost (st : Store) (img : StoreImg2) (g : GenImg) (lr L : BitVec 64) (lsp : List (BitVec 64)) (v : Nat)
    (t s : MachineData) : SepProp :=
  (GenMadePost2 (st.mkNatLitC2 v) img g [2] (litPad img v s) t s ∗ LitCell t.regs.r14.toBitVec lr) ∗
    (∃∗ lsp' : List (BitVec 64), ⌜lsp'.length = lsp.length⌝ ∗ LimbCells t.regs.r14.toBitVec L lsp')

/-- The arguments of `nat_succ` / `nat_pred`. -/
def SuccArgsOK (x : SuccArgs) (t : MachineData) : Prop :=
  GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ t.regs.rdi.toBitVec.toNat = x.h ∧
    x.st.node? x.h = some (.e (.natLit x.n)) ∧ x.lsp.length < 2 ^ 53

/-- **The contract of `nat_succ`, second form.** -/
def succC : Contract SuccArgs where
  pre x t := EntryCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.g x.lr x.L x.lsp
  args x t := SuccArgsOK x t
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧ WrOK x.L (8 * x.lsp.length)
  post x t s := ⌜ConLeche.Cached.natSizeBytes (x.n + 1) ≤ maxNat⌝ ∗
    MadePost x.st x.img x.g x.lr x.L x.lsp (x.n + 1) t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s

/-- **The contract of `nat_pred`, second form** (`n ≥ 1`). -/
def predC : Contract SuccArgs where
  pre x t := EntryCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.g x.lr x.L x.lsp
  args x t := SuccArgsOK x t ∧ 1 ≤ x.n
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧ WrOK x.L (8 * x.lsp.length)
  post x t s := MadePost x.st x.img x.g x.lr x.L x.lsp (x.n - 1) t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s

structure DecArgs where
  st : Store
  img : StoreImg2
  g : GenImg
  lr : BitVec 64
  L : BitVec 64
  lsp : List (BitVec 64)
  ds : List UInt8

/-- **The contract of `nat_from_dec`, second form.** -/
def fromDecC : Contract DecArgs where
  pre x t := EntryCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.g x.lr x.L x.lsp ∗
    (t.regs.rdi.toBitVec ↦ᵣ x.ds.map UInt8.toBitVec)
  args x t := GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ Digits x.ds ∧
    t.regs.rsi.toBitVec.toNat = x.ds.length ∧ x.lsp.length < 2 ^ 53
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧ WrOK x.L (8 * x.lsp.length) ∧
    RdOK t.regs.rdi.toBitVec x.ds.length
  post x t s := MadePost x.st x.img x.g x.lr x.L x.lsp (ConLeche.Json.digitsValue x.ds) t s ∗
    (t.regs.rdi.toBitVec ↦ᵣ x.ds.map UInt8.toBitVec)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s

end ConLecheX86.F2.Prove.Nat.Node
