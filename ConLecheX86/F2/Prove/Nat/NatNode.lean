import ConLecheX86.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.GenMakers2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Node

open ConLecheX86.Prove.Nat.Node (maxNat opIdx opValue LimbCells BoolCells)

def BoolsOK (st : Store) (nT nF : Handle) (bt bf : BitVec 64) : Prop :=
  ∃ nil : Handle, st.internLs2 [] = some (nil, st) ∧ st.internE2 (.const nT nil) = some (bt.toNat, st) ∧
    st.internE2 (.const nF nil) = some (bf.toNat, st)

/-- Under `WF2`, a handle whose node is `v` is what `intern2 v` returns, with the store unchanged (the second form
of M6's `Link.intern_of_node`). -/
theorem intern2_of_node {st : Store} (hwf : st.WF2) {v : Node} {h : Handle} (hn : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  unfold Store.intern2
  rw [(hwf.index v h).mpr hn]

structure Args where
  st : Store
  img : StoreImg2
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

/-- **The pad argument of a made literal** (`GenMadePost2`'s `p`): a value below `2^64` is a fixed node, made by
`st_mk_natlit` -> `st_gen_fix`, which pads on a miss only, at the unit below the handle it returns (`p` = the
returned handle `rax`, as `MkNatLit.mkNatLitC`'s post); a larger value is a chunk, made by `st_mk_bignat`, which
writes the pad and moves the top before the lookup, on a hit too (`p` = the placement, as `MkBigNat.mkBigNatC`'s
post). -/
def litPad (img : StoreImg2) (v : Nat) (s : MachineData) : Nat :=
  if v < 2 ^ 64 then s.regs.rax.toBitVec.toNat else placeU img.top (.e (.natLit v))

def modZero : ConLeche.Cached.NatBinOp → Nat → Bool
  | .mod, 0 => true
  | _, _ => false

/-- The literal a number result names: the find-first `mkNatLit2` (the node of `h1`, the store unchanged) at
`x % 0`; the maker's `mkNatLitC2` (pad-first for a chunk) at every other result. -/
def litMade (x : Args) (v : Nat) : Option (Handle × Store) :=
  if modZero x.op x.n2 then x.st.mkNatLit2 v else x.st.mkNatLitC2 v

/-- The pad argument of a number result: the returned handle at `x % 0` (nothing is made, `Pad02` asks nothing
below the top), `litPad` at every other result. -/
def litPadAt (x : Args) (v : Nat) (s : MachineData) : Nat :=
  if modZero x.op x.n2 then s.regs.rax.toBitVec.toNat else litPad x.img v s

/-- Below `2^64` the two literals agree (a fixed node: `mkNatLitC2` is `mkNatLit2`, store's `mkNatLitC2_small`). -/
theorem litMade_small {x : Args} {v : Nat} (hv : v < 2 ^ 64) : litMade x v = x.st.mkNatLitC2 v := by
  unfold litMade; split
  · exact (Store.mkNatLitC2_small hv).symm
  · rfl

/-- Below `2^64` the two pads agree (`litPad` of a small value is the returned handle). -/
theorem litPadAt_small {x : Args} {v : Nat} {s : MachineData} (hv : v < 2 ^ 64) :
    litPadAt x v s = litPad x.img v s := by
  unfold litPadAt litPad; split <;> simp only [hv, ↓reduceIte]

/-- At a result that is not `x % 0`, the literal is the maker's. -/
theorem litMade_of_ne {x : Args} {v : Nat} (h : modZero x.op x.n2 = false) : litMade x v = x.st.mkNatLitC2 v := by
  unfold litMade; rw [h]; rfl

theorem litPadAt_of_ne {x : Args} {v : Nat} {s : MachineData} (h : modZero x.op x.n2 = false) :
    litPadAt x v s = litPad x.img v s := by
  unfold litPadAt; rw [h]; rfl

/-- At `x % 0`, the literal is the find-first one and the pad is the returned handle. -/
theorem litMade_of_mod0 {x : Args} {v : Nat} (h : modZero x.op x.n2 = true) : litMade x v = x.st.mkNatLit2 v := by
  unfold litMade; rw [h]; rfl

theorem litPadAt_of_mod0 {x : Args} {v : Nat} {s : MachineData} (h : modZero x.op x.n2 = true) :
    litPadAt x v s = s.regs.rax.toBitVec.toNat := by
  unfold litPadAt; rw [h]; rfl

variable [XHost]

/-- The cells of a nat node entry (registers of the call: `r15` = the arena `B`, `r14` = the state block `S`). -/
def NodeCells (B S : BitVec 64) (x : Args) : SepProp :=
  ((StoreCells2 B S x.img ∗ GenCells S x.g) ∗ LitCell S x.lr) ∗ LimbCells S x.L x.lsp ∗ BoolCells S x.bt x.bf

/-- What a return gives: the refusal before computing is `none`; a number is made (`litMade`: `mkNatLitC2` on the
store at the call, or at `x % 0` the find-first `mkNatLit2`, which finds `h1`; the images after it, the pad at
`litPadAt`) and not refused after computing; a boolean is the state block's word.
The limb space's words are any (same length); the literal word, the limb space's two words and the bool words are
kept. -/
def NodePost (x : Args) (t s : MachineData) : SepProp :=
  ⌜ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none⌝ ∗
  match opValue x.op x.n1 x.n2 with
  | .inl v => ⌜ConLeche.Cached.natResultRefused maxNat x.op (.lit (.natVal v)) = false⌝ ∗
      ((GenMadePost2 (litMade x v) x.img x.g [2] (litPadAt x v s) t s ∗ LitCell t.regs.r14.toBitVec x.lr) ∗
        (∃∗ lsp' : List (BitVec 64), ⌜lsp'.length = x.lsp.length⌝ ∗ LimbCells t.regs.r14.toBitVec x.L lsp') ∗
        BoolCells t.regs.r14.toBitVec x.bt x.bf)
  | .inr b => ⌜s.regs.rax.toBitVec = (if b then x.bt else x.bf)⌝ ∗
      (((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
          LitCell t.regs.r14.toBitVec x.lr) ∗
        (∃∗ lsp' : List (BitVec 64), ⌜lsp'.length = x.lsp.length⌝ ∗ LimbCells t.regs.r14.toBitVec x.L lsp') ∗
        BoolCells t.regs.r14.toBitVec x.bt x.bf)

/-- **The contract of `nat_binop` and of `nat_big`, second form**. -/
def binopC : Contract Args where
  pre x t := NodeCells t.regs.r15.toBitVec t.regs.r14.toBitVec x
  args x t := GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ BoolsOK x.st x.nT x.nF x.bt x.bf ∧
    t.regs.rdi.toBitVec.toNat = opIdx x.op ∧ t.regs.rsi.toBitVec.toNat = x.h1 ∧
    t.regs.rdx.toBitVec.toNat = x.h2 ∧
    x.st.node? x.h1 = some (.e (.natLit x.n1)) ∧ x.st.node? x.h2 = some (.e (.natLit x.n2)) ∧
    x.lsp.length < 2 ^ 53
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    WrOK x.L (8 * x.lsp.length)
  post x t s := NodePost x t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s

end ConLecheX86.F2.Prove.Nat.Node
