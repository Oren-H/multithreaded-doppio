import ConLecheX86.F2.Prove.F1.Gap.Obj.Pure
import ConLecheX86.F2.Prove.F1.Gap.IdListC
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.PiDesc
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Heap.Narrow
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc ConLecheX86.Prove.F1.PiObj
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

def b0 : Program := ⸨prog|
pi_obj:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rdx, %rbp
  movl %esi, %edi
  callq pi_desc
  movq %rax, %r12
  xorl %r13d, %r13d
  cmpb $123, (%rbx)
  jne cl_reject
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  cmpb $125, (%rbx)
  je pi_obj__close⸩

def b1 : Program := ⸨prog|
pi_obj__member:
  movq %rbx, %rdi
  leaq 32(%r12), %rsi
  movl (%r12), %edx
  callq pi_key
  movq %rdx, %rbx
  shlq $5, %rax
  leaq 32(%r12,%rax), %rax
  movq %rax, (%rsp)
  movl 16(%rax), %ecx
  testq %rcx, %r13
  jne cl_reject
  orq %rcx, %r13
  movq %rbx, %rdi
  callq ps_skip_ws
  cmpb $58, (%rdx)
  jne cl_reject
  leaq 1(%rdx), %rdi
  callq ps_skip_ws
  movq %rdx, %rdi
  movq (%rsp), %rax
  movzbl 21(%rax), %esi
  leaq (%rbp,%rsi,8), %rsi
  movzbl 20(%rax), %ecx
  cmpl $1, %ecx
  je pi_obj__nat
  cmpl $2, %ecx
  je pi_obj__bool
  cmpl $3, %ecx
  je pi_obj__natlist
  movzbl 22(%rax), %edx
  callq pi_objlist
  jmp pi_obj__after⸩

def b2 : Program := ⸨prog|
pi_obj__natlist:
  movzbl 23(%rax), %edx
  callq pi_natlist
  jmp pi_obj__after⸩

def b3 : Program := ⸨prog|
pi_obj__nat:
  movzbl 23(%rax), %esi
  testl %esi, %esi
  je pi_obj__num
  callq ps_id
  jmp pi_obj__store⸩

def b3n : Program := ⸨prog|
pi_obj__num:
  callq ps_nat
  jmp pi_obj__store⸩

def b4 : Program := ⸨prog|
pi_obj__bool:
  callq pi_bool⸩

def b5 : Program := ⸨prog|
pi_obj__store:
  movq (%rsp), %rcx
  movzbl 21(%rcx), %ecx
  movq %rax, (%rbp,%rcx,8)⸩

def b6 : Program := ⸨prog|
pi_obj__after:
  movq %rdx, %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  cmpb $44, (%rbx)
  jne pi_obj__end
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  subq $1, 64(%r14)
  jb cl_exhausted
  jmp pi_obj__member⸩

def b7 : Program := ⸨prog|
pi_obj__end:
  cmpb $125, (%rbx)
  jne cl_reject⸩

def b8 : Program := ⸨prog|
pi_obj__close:
  movq 8(%r12), %rcx
  movq %r13, %rax
  andq %rcx, %rax
  cmpq %rcx, %rax
  jne cl_reject
  movq %r13, (%rbp)
  movq %r13, %rax
  leaq 1(%rbx), %rdx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b3n ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

/-- The grant of a callee below the frame: `pi_natlist`'s 88 and `pi_objlist`'s at rank `r - 1`, `dList (r - 1)`. -/
def dIn (r : Nat) : Nat := 88 + 96 * r

variable [XHost]

def rowAddr (k j : Nat) : BitVec 64 := descAddr k + BitVec.ofNat 64 (32 + 32 * j)

/-- The entry's facts that the loop keeps. -/
structure Fix (r : Nat) (x : OArgs) (Q : Rd) (t : MachineData) : Prop where
  li : LineInv x.L
  k1 : 1 ≤ x.k
  k5 : x.k ≤ 5
  rk : rank x.k ≤ r
  ok : x.c.OK
  ob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n
  rdL : X86WP.RdOK x.p x.L.length
  acc : ObjAcc x.S x.c
  stk : StackAt (dObj r) t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  S : t.regs.r14.toBitVec = x.S
  qok : Q.ok
  spans : Spans Q.cs x.p x.L
  qacc : Q.acc x.S

/-- The registers inside the frame: `rsp` 40 bytes below the entry's, `rbp` the block, `r12` the descriptor,
`r13` the seen bits `sn`, `r14`, `r15`, DF and the machine constants as at the call. -/
def ERegs (x : OArgs) (t s : MachineData) (sn : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
  s.regs.rbp.toBitVec = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * x.ob) ∧
  s.regs.r12.toBitVec = descAddr x.k ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 sn ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The memory inside the frame (`q` its `rsp`): the return cell, the four saved registers, the slot `slot`, a
callee's return cell and its grant, the line, the descriptors and the cells `cc`, the caller's frame `R`. -/
def FMem (r : Nat) (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : BitVec 64) (slot : SepProp)
    (cc : Cells) : SepProp :=
  ((q + 40#64) ↦₆₄ ra.toBitVec) ∗ ((q + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((q + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((q + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((q + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ slot ∗ memRegion (q - 8#64) 8 ∗
    memRegion (q - 8#64 - BitVec.ofNat 64 (dIn r)) (dIn r) ∗
    (((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S cc) ∗ R)

inductive Cut
  | entry
  /-- before a member: cursor `c`, the members `kvs`, the seen bits `sn`, the cells `cc` -/
  | member (c : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells)
  | nat (c3 j : Nat) (key : String) (kvs : List (String × Json)) (sn : Nat) (cc : Cells)
  /-- a BOOL member's value -/
  | bool (c3 j : Nat) (key : String) (kvs : List (String × Json)) (sn : Nat) (cc : Cells)
  /-- a NATLIST member's value -/
  | natlist (c3 j : Nat) (key : String) (kvs : List (String × Json)) (sn : Nat) (cc : Cells)
  | store (c4 j : Nat) (kws : List (String × Json)) (sn : Nat) (cc : Cells) (v : BitVec 64)
  /-- after a member's value: cursor `c4` -/
  | after (c4 : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells)
  /-- the closing brace at `c` -/
  | close (c : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells)

def VRegs (x : OArgs) (t s : MachineData) (c3 j sn : Nat) : Prop :=
  ERegs x t s (sn ||| 2 ^ j) ∧ s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 c3 ∧
  s.regs.rsi.toBitVec = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * (x.ob + (rowOf x.k j).off)) ∧ s.regs.rax.toBitVec = rowAddr x.k j

/-- At `pi_obj__store`: the member read and its value's word in `rax`, still to be stored at the row's word. -/
structure SInv (Q : Rd) (x : OArgs) (c4 j : Nat) (kws : List (String × Json)) (sn : Nat) (cc : Cells) (v : BitVec 64) : Prop where
  c_le : c4 ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take c4
  cont : ContA Q x.k x.L kws c4
  j_lt : j < (tabOf x.k).m
  tr : Tr x.k x.ob x.c cc
  st : OSt x kws sn (setW x.k cc (x.ob + (rowOf x.k j).off) v)

def cuts (r : Nat) (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pi_obj"
    | .member .. => "pi_obj__member"
    | .nat .. => "pi_obj__nat"
    | .bool .. => "pi_obj__bool"
    | .natlist .. => "pi_obj__natlist"
    | .store .. => "pi_obj__store"
    | .after .. => "pi_obj__after"
    | .close .. => "pi_obj__close"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (objC r).args (x, Q) s ∧ (objC r).acc (x, Q) s ∧
        StackAt (dObj r) s.regs.rsp.toBitVec
    | .member c kvs sn cc => fun s =>
        ERegs x t s sn ∧ s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ Fix r x Q t ∧ MInv Q x c kvs sn cc
    | .nat c3 j key kvs sn cc => fun s =>
        VRegs x t s c3 j sn ∧ (rowOf x.k j).vk = 1 ∧ Fix r x Q t ∧ VInv Q x c3 j key kvs sn cc
    | .bool c3 j key kvs sn cc => fun s =>
        VRegs x t s c3 j sn ∧ (rowOf x.k j).vk = 2 ∧ Fix r x Q t ∧ VInv Q x c3 j key kvs sn cc
    | .natlist c3 j key kvs sn cc => fun s =>
        VRegs x t s c3 j sn ∧ (rowOf x.k j).vk = 3 ∧ Fix r x Q t ∧ VInv Q x c3 j key kvs sn cc
    | .store c4 j kws sn cc v => fun s =>
        ERegs x t s sn ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 c4 ∧ s.regs.rax.toBitVec = v ∧ Fix r x Q t ∧ SInv Q x c4 j kws sn cc v
    | .after c4 kvs sn cc => fun s =>
        ERegs x t s sn ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 c4 ∧ Fix r x Q t ∧ AInv Q x c4 kvs sn cc
    | .close c kvs sn cc => fun s =>
        ERegs x t s sn ∧ s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ Fix r x Q t ∧ CInv Q x c kvs sn cc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dObj r)) (dObj r) ∗ ((objC r).pre (x, Q) t.noMem ∗ R))
    | .member _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (memRegion s.regs.rsp.toBitVec 8) cc)
    | .nat _ j _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec ↦₆₄ rowAddr x.k j) cc)
    | .bool _ j _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec ↦₆₄ rowAddr x.k j) cc)
    | .natlist _ _ _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (memRegion s.regs.rsp.toBitVec 8) cc)
    | .store _ j _ _ cc _ => fun s =>
        SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec ↦₆₄ rowAddr x.k j) cc)
    | .after _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (memRegion s.regs.rsp.toBitVec 8) cc)
    | .close _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (memRegion s.regs.rsp.toBitVec 8) cc)
  meas
    | .entry => fun _ => 8 * x.L.length + 15
    | .member c _ _ _ => fun _ => 8 * (x.L.length + 1 - c) + 6
    | .nat c3 _ _ _ _ _ => fun _ => 8 * (x.L.length + 1 - c3) + 5
    | .bool c3 _ _ _ _ _ => fun _ => 8 * (x.L.length + 1 - c3) + 5
    | .natlist c3 _ _ _ _ _ => fun _ => 8 * (x.L.length + 1 - c3) + 5
    | .store c4 _ _ _ _ _ => fun _ => 8 * (x.L.length + 1 - c4) + 3
    | .after c4 _ _ _ => fun _ => 8 * (x.L.length + 1 - c4) + 1
    | .close _ _ _ _ => fun _ => 0

theorem pre_eq (r : Nat) (x : OArgs) (Q : Rd) (t : MachineData) :
    (objC r).pre (x, Q) t = ((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S x.c) ∗ Q.cells x.S := rfl

end ConLecheX86.Prove.F1.PlacedObj
