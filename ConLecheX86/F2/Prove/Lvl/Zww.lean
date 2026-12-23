import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.Prove.Lvl.Zww

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Zww

open ConLecheX86.Prove.Lvl.Zww (hasW allW)

/-- The ghost values of a walk: the state block, the arena base and its units, the store, the stack area's bottom
and the limit word, the walked handle `u` with its level `l`, and the second argument `v` with its level `m`. -/
structure Args where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  lo : BitVec 64
  lim : BitVec 64
  u : Nat
  l : Level
  v : Nat
  m : Level

/-- The memory of a call: the arena units (read only), the limit word, and the stack area from `lo` up to `rsp`. -/
def Cells (x : Args) (rsp : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- The static facts of a call (no register). The slack under the limit word holds the largest frame behind a stack
guard: `lvl_zww_all`'s list (262,144 bytes), the saved `r12` and the return cell of its call. -/
def Stat (x : Args) : Prop :=
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ x.st.decodeL x.u = some x.l ∧ x.st.decodeL x.v = some x.m ∧
    x.lo.toNat + 262160 ≤ x.lim.toNat

variable [XHost]

/-- The contract of a walk (System V, reservation 0): `edi = u`, `esi = v` (high halves ignored), `r14 = S`,
`r15 = B`, the fact `P` on the ghost values; the call returns `rax = r x` with the memory as it was, or gives up
at `cl_exhausted`. -/
def walkC (P : Args → Prop) (r : Args → Nat) : Contract Args where
  pre x t := Cells x t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.u ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v ∧ Stat x ∧ P x
  post x t _ := Cells x t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = BitVec.ofNat 64 (r x)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := RdOK x.B (4 * x.us.length) ∧ RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec

def walkBelow (P : Args → Prop) (r : Args → Nat) (n : Nat) : Contract Args :=
  { walkC P r with args := fun x t => (walkC P r).args x t ∧ x.u < n }

/-- `lvl_zww_has`'s fact: the second argument is a parameter node, the walked level not `never`. -/
def HasP (x : Args) : Prop := (∃ n, x.m = .param n) ∧ Level.zeronessOf x.l ≠ .never

def hasR (x : Args) : Nat := (hasW x.m x.l).toNat

def hasC : Contract Args := walkC HasP hasR

/-- `lvl_zww_all`'s fact: the second argument's level is not `never`. -/
def AllP (x : Args) : Prop := Level.zeronessOf x.m ≠ .never

def allR (x : Args) : Nat := (allW x.m x.l).toNat

def allC : Contract Args := walkC AllP allR

/-! ### The walk with the list of the parameters found -/

/-- The list `ks` of 65,536 words: word 0 is the count `c`, and every level that one of the words `1 .. c` decodes to
has the answer `true` against `m` (each is a parameter that `lvl_zww_has` found in the second argument). -/
def KList (st : Store) (m : Level) (ks : List (BitVec 32)) : Prop :=
  ks.length = 65536 ∧ (ks.getD 0 0#32).toNat < 65536 ∧
    ∀ i, 1 ≤ i → i ≤ (ks.getD 0 0#32).toNat → ∀ l, st.decodeL (ks.getD i 0#32).toNat = some l → allW m l = true

/-- The list's memory at `L`. -/
def LCells (x : Args) (L : BitVec 64) : SepProp :=
  ∃∗ ks : List (BitVec 32), ⌜KList x.st x.m ks⌝ ∗ X86WP.Heap.pointsToWords32 L ks

def goC : Contract Args where
  pre x t := LCells x t.regs.r12.toBitVec ∗ Cells x t.regs.rsp.toBitVec
  args x t := (walkC AllP allR).args x t
  post x t _ := LCells x t.regs.r12.toBitVec ∗ Cells x t.regs.rsp.toBitVec
  res x t s := (walkC AllP allR).res x t s
  ends x t a s := (walkC AllP allR).ends x t a s
  acc x t := (walkC AllP allR).acc x t ∧ RdOK t.regs.r12.toBitVec 262144 ∧ WrOK t.regs.r12.toBitVec 262144

def goBelow (n : Nat) : Contract Args :=
  { goC with args := fun x t => goC.args x t ∧ x.u < n }

def zwwR (x : Args) : Nat := (Level.zeroWhereZero x.l x.m).toNat

def zwwC : Contract Args where
  pre x t := Cells x t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.u ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v ∧ Stat x ∧
    x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := Cells x t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = BitVec.ofNat 64 (zwwR x)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := RdOK x.B (4 * x.us.length) ∧ RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.Lvl.Zww
