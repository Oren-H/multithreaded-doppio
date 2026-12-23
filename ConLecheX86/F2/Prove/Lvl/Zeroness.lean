import ConLecheX86Text.F2
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M1.LinkBase
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Lvl.Zeroness

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Zeroness
open_if_ns ConLecheX86.Prove.Lvl.Zeroness
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

/-- `lvl_zeroness:` (7 instructions). -/
def b0 : Program := ⸨prog|
lvl_zeroness:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl $1, %ebp⸩

/-- `lvl_zeroness__loop:` (13 instructions). -/
def b1 : Program := ⸨prog|
lvl_zeroness__loop:
  movzbl 0(%r15,%rbx,4), %eax
  cmpl $18, %eax
  je lvl_zeroness__max
  cmpl $19, %eax
  je lvl_zeroness__imax
  cmpl $17, %eax
  je lvl_zeroness__never
  cmpl $16, %eax
  je lvl_zeroness__zero
  cmpl $20, %eax
  jne cl_exhausted
  movl $2, %eax
  jmp lvl_zeroness__out⸩

/-- `lvl_zeroness__zero:` (2 instructions). -/
def b2 : Program := ⸨prog|
lvl_zeroness__zero:
  movl %ebp, %eax
  jmp lvl_zeroness__out⸩

/-- `lvl_zeroness__never:` (2 instructions). -/
def b3 : Program := ⸨prog|
lvl_zeroness__never:
  xorl %eax, %eax
  jmp lvl_zeroness__out⸩

/-- `lvl_zeroness__imax:` (2 instructions). -/
def b4 : Program := ⸨prog|
lvl_zeroness__imax:
  movl 12(%r15,%rbx,4), %ebx
  jmp lvl_zeroness__loop⸩

/-- `lvl_zeroness__max:` (8 instructions). -/
def b5 : Program := ⸨prog|
lvl_zeroness__max:
  movl 8(%r15,%rbx,4), %edi
  callq lvl_zeroness
  testl %eax, %eax
  je lvl_zeroness__out
  cmpl %eax, %ebp
  cmovbl %eax, %ebp
  movl 12(%r15,%rbx,4), %ebx
  jmp lvl_zeroness__loop⸩

/-- `lvl_zeroness__out:` (4 instructions). -/
def b6 : Program := ⸨prog|
lvl_zeroness__out:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

/-- The text's blocks, in order. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.lvl_zeroness := by rfl

/-! ## The value: the zero-ness class -/

/-! ## Reading a level node in the arena -/

/-- A level node `h` of the store (second form): its header unit's low byte is its tag, its units from `h + 1` hold its
fields, and its six units lie inside the arena units. -/
theorem lnode {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat} {v : NodeL}
    (hv : st.viewL? h = some v) :
    h + 6 ≤ us.length ∧ fld (hdrAt us h) 0 8 = tagOf (.l v) ∧ FieldsOK2 us h (.l v) := by
  delta Store.viewL? Store.node? at hv
  rcases he : st.nodes[h]? with _ | ent
  · rw [he] at hv; simp at hv
  · rw [he] at hv
    have hn : ent.node = .l v := by
      simp only [Option.map_some] at hv
      split at hv <;> simp_all
    have hsp := (hwf.span h ent he).2
    obtain ⟨hhd, hfo⟩ := har.node h ent he
    have hw : 6 ≤ ent.node.units := by
      rw [hn]; cases v <;> simp [Node.units, Node.small, Node.words]
    rw [hn] at hhd hfo
    refine ⟨?_, hhd.tag, hfo⟩
    have htl := hwf.top_le
    rw [har.len]
    calc h + 6 ≤ h + ent.node.units := Nat.add_le_add_left hw h
      _ ≤ st.top := hsp
      _ ≤ st.cap := htl

/-! ## The contract -/

/-- The arguments of a call (second form: the arena as 32-bit units). -/
structure Args where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  lo : BitVec 64
  lim : BitVec 64
  u : Nat
  l : Level

/-- The memory of a call: the arena units (read only), the limit word, and the stack area from `lo` up to `rsp`. -/
def Cells (x : Args) (rsp : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)
/-- The static facts of a call (no register). -/
def Stat (x : Args) : Prop :=
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ x.st.decodeL x.u = some x.l ∧ x.lo.toNat + 32 ≤ x.lim.toNat

variable [XHost]

def zC : Contract Args where
  pre x t := Cells x t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.u ∧ Stat x
  post x t _ := Cells x t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Lvl.Zeroness.zclass x.l)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := RdOK x.B (4 * x.us.length) ∧ RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for handles below `n` (the induction: every call goes to a smaller handle). -/
def zBelow (n : Nat) : Contract Args :=
  { zC with args := fun x t => zC.args x t ∧ x.u < n }

end ConLecheX86.F2.Prove.Lvl.Zeroness
