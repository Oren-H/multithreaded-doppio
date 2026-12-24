import ConLecheX86.Hand.Prove.Lpu.TopSpec
import ConLecheX86.Hand.Prove.Lpu2.Spec
import ConLecheX86.Hand.Kept.FrLater

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (names lpKind)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN)
open ConLecheX86.Hand.Lp (usedN DictOK LpInv2)
open ConLecheX86.Hand.Prove.Lpu (tOff tWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Kept (FrLater.Img FrLater.cells FrLater.Holds FrLater.Acc)

namespace ConLecheX86.Hand.Prove.Lpu2.Top

/-- The ghost values of a call: `allLPN`'s, the first dictionary `D` (words `dw`) with its table `ws`, the second dictionary `D2` (words `dw2`) with the side table `ws2`, and the list `q`
of the questions asked later. -/
structure TArgs2 where
  n : NArgs
  D : List Handle
  dw : List (BitVec 32)
  ws : List (BitVec 64)
  D2 : List Handle
  dw2 : List (BitVec 32)
  ws2 : List (BitVec 64)
  q : FrLater.Img

/-- The facts of the second dictionary and the side table: the words hold `D2`, the side table has its words, the
side table's invariant over the first dictionary `D` and `D2`. -/
def RInv2 (st : Store) (D D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) : Prop :=
  DictOK D2 dw2 ∧ ws2.length = sWords ∧ LpInv2 st (usedN st) D D2 ws2

def TCells2 (x : NArgs) (S B L : BitVec 64) (gen : BitVec 32) (aws : List (BitVec 64)) (D : List Handle)
    (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) (q : FrLater.Img) (rsp : BitVec 64) : SepProp :=
  TCells x S B L gen aws D dw ws rsp ∗ (R2Cells (S + rOff) D2 dw2 ws2 ∗ FrLater.cells S q)

variable [XHost]

/-- The arguments' facts over the cells that `allLPN` does not have. -/
def TArgsOK2 (x : TArgs2) (S : BitVec 64) : Prop :=
  RInv x.n.st x.D x.dw x.ws ∧ (S + rOff).toNat + tOff.toNat + 8 * tWords ≤ 2 ^ 64 ∧ RInv2 x.n.st x.D x.D2 x.dw2 x.ws2 ∧ (S + rOff).toNat + sOff.toNat + 8 * sWords ≤ 2 ^ 64 ∧
    x.n.lo.toNat + 48 ≤ x.n.lim.toNat ∧ FrLater.Holds x.n.st x.q

/-- What a call leaves in the cells. -/
def TPost2 (x : TArgs2) (S B L rsp : BitVec 64) : SepProp :=
  ∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64), ∃∗ D' : List Handle, ∃∗ dw' : List (BitVec 32), ∃∗ ws' : List (BitVec 64), ∃∗ D2' : List Handle, ∃∗ dw2' : List (BitVec 32),
    ∃∗ ws2' : List (BitVec 64), ∃∗ q' : FrLater.Img,
    ⌜(aws'.length = aWords ∧ StampsLe gen' aws' ∧ ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws gen' aws') ∧
      x.D <+: D' ∧ x.D2 <+: D2' ∧ RInv x.n.st D' dw' ws' ∧ RInv2 x.n.st D' D2' dw2' ws2' ∧ FrLater.Holds x.n.st q'⌝ ∗
    TCells2 x.n S B L gen' aws' D' dw' ws' D2' dw2' ws2' q' rsp

/-- The access facts: `allLPN`'s, the dictionaries and their tables, the list's room. -/
def TAcc2 (x : TArgs2) (t : MachineData) : Prop :=
  allLPN.acc x.n t ∧ WrOK (t.regs.r14.toBitVec + rOff) 260 ∧ WrOK (t.regs.r14.toBitVec + rOff + tOff) (8 * tWords) ∧ WrOK (t.regs.r14.toBitVec + rOff + d2Off) 260 ∧
    WrOK (t.regs.r14.toBitVec + rOff + sOff) (8 * sWords) ∧ FrLater.Acc t.regs.r14.toBitVec x.q

/-- **The contract of `all_lparams_defined`**, System V, reservation 0. The stack limit stands 48 bytes above the area's lowest byte (`lpu2_go`'s list frame), the call's return cell 96
bytes above it (three words here, `names_first`'s three, `names_replay`'s three, and three returns). -/
def allLPU2 : Contract TArgs2 where
  pre x t := TCells2 x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec x.n.gen x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 x.q t.regs.rsp.toBitVec
  args x t := allLPN.args x.n t ∧ TArgsOK2 x t.regs.r14.toBitVec ∧ x.n.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := TPost2 x t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec t.regs.rsp.toBitVec
  res x t s := allLPN.res x.n t s
  ends x t a s := allLPN.ends x.n t a s
  acc x t := TAcc2 x t

/-! ## `names_first` -/

/-- The word of an answer: 1, 0, or 2 where nothing is said. -/
def firstW : Option Bool → Nat
  | some true => 1
  | some false => 0
  | none => 2

/-- **What the answer `r` says** of the term `h` in the store `st`: a yes or a no is the walk's. -/
def FirstSays (st : Store) (P : List Handle) (h : Handle) (r : Option Bool) : Prop := ∀ b, r = some b → allLPDefinedH st P h = some b

/-- **The contract of `names_first`** (`rdi` the names, `rsi` the term), over `all_lparams_defined`'s cells: `rax` is the word of an answer that says no more than the walk. -/
def firstC : Contract TArgs2 where
  pre := allLPU2.pre
  args x t := allLPN.args x.n t ∧ TArgsOK2 x t.regs.r14.toBitVec ∧ x.n.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat
  post := allLPU2.post
  res x t s := ∃ r, FirstSays x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat r ∧ s.regs.rax.toBitVec.toNat = firstW r
  ends := allLPU2.ends
  acc := allLPU2.acc

end ConLecheX86.Hand.Prove.Lpu2.Top
