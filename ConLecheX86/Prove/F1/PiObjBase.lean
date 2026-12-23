import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.ObjKindAll
import ConLecheX86.Prove.F1.ObjFrame
import ConLecheX86.Prove.F1.ObjListLemmas
import ConLecheX86.Prove.F1.ObjC
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.PiDesc
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.KeyLemmas
import ConLecheX86.Prove.F1.NatListLemmas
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

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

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
  callq pi_natlist
  jmp pi_obj__after⸩

def b3 : Program := ⸨prog|
pi_obj__nat:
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

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pi_obj := by rfl

/-! ## con-leche's object reader, one member at a time -/

def ContO (L : List (BitVec 8)) (kvs : List (String × Json)) (c : Nat) : Prop :=
  ∀ ws rest, parseMembers (line (L.drop c)) = some (ws, rest) →
    parseValue (line L) = some (.obj (kvs ++ ws), rest)

/-- What the loop has read after a member's value: the line's value is an object of the members `kvs` (the last
one included) followed by whatever con-leche reads after a member from the cursor `c` on (`,` and more members,
or `}`). -/
def ContA (L : List (BitVec 8)) (kvs : List (String × Json)) (c : Nat) : Prop :=
  ∀ ws rest, parseAfterMember (line (L.drop c)) = some (ws, rest) →
    parseValue (line L) = some (.obj (kvs ++ ws), rest)

/-- The cells after word `i` of kind `k`'s area (RULEBUF for a RULE, INDBUF else) is written with `v`. -/
def setW (k : Nat) (c : Cells) (i : Nat) (v : BitVec 64) : Cells :=
  if k = 4 then { c with RA := { c.RA with W := c.RA.W.set i v } }
  else { c with IA := { c.IA with W := c.IA.W.set i v } }

/-- The cells after `pi_natlist` wrote the NATs `xs` at LISTBUF's top, the list's pointer and count at words `i`,
`i + 1` of kind `k`'s area, and left the fuel word `f`. -/
def nlCells (k : Nat) (c : Cells) (i : Nat) (xs : List Nat) (f : BitVec 64) : Cells :=
  let c1 := setW k (setW k c i (c.LA.b + BitVec.ofNat 64 (8 * c.LA.n))) (i + 1) (BitVec.ofNat 64 xs.length)
  { c1 with LA := { c.LA with W := NatList.put c.LA.W c.LA.n xs, n := c.LA.n + xs.length }, fuel := f }

/-! ## The windows of the object's lists (`ObjRes`'s `Fresh`) -/

structure FSt (x : OArgs) (sn : Nat) (cc : Cells) : Prop where
  nl : ∀ j, j < (tabOf x.k).m → (rowOf x.k j).vk = 3 → sn.testBit j = true →
    WinIn (wOff cc.IA.W cc.LA.b (x.ob + (rowOf x.k j).off)) (wn cc.IA.W (x.ob + (rowOf x.k j).off + 1))
      x.c.LA.n cc.LA.n
  nl2 : ∀ j j', j < (tabOf x.k).m → j' < (tabOf x.k).m → (rowOf x.k j).vk = 3 → (rowOf x.k j').vk = 3 → j ≠ j' →
    sn.testBit j = true → sn.testBit j' = true →
    WinApart (wOff cc.IA.W cc.LA.b (x.ob + (rowOf x.k j).off)) (wn cc.IA.W (x.ob + (rowOf x.k j).off + 1))
      (wOff cc.IA.W cc.LA.b (x.ob + (rowOf x.k j').off)) (wn cc.IA.W (x.ob + (rowOf x.k j').off + 1))
  rl : x.k = 3 → ∀ j, j < (tabOf x.k).m → (rowOf x.k j).vk = 4 → sn.testBit j = true →
    WinIn (wOff cc.IA.W cc.RA.b (x.ob + (rowOf x.k j).off)) (4 * wn cc.IA.W (x.ob + (rowOf x.k j).off + 1))
      x.c.RA.n cc.RA.n
  ind : x.k = 5 → ∃ T : Nat → Tops × Tops,
    (∀ j, j < (tabOf x.k).m → (rowOf x.k j).vk = 4 → sn.testBit j = true →
      ListFresh (rowOf x.k j).sub cc.IA.W cc.LA.b cc.RA.b (wOff cc.IA.W cc.IA.b (x.ob + (rowOf x.k j).off))
        (wn cc.IA.W (x.ob + (rowOf x.k j).off + 1)) (T j).1 (T j).2 ∧
      (T j).1.i ≤ wOff cc.IA.W cc.IA.b (x.ob + (rowOf x.k j).off) ∧
      wOff cc.IA.W cc.IA.b (x.ob + (rowOf x.k j).off) +
        blockWords (rowOf x.k j).sub * wn cc.IA.W (x.ob + (rowOf x.k j).off + 1) ≤ (T j).2.i ∧
      x.c.IA.n ≤ (T j).1.i ∧ (T j).2.i ≤ cc.IA.n ∧ (T j).2.l ≤ cc.LA.n) ∧
    (∀ j j', j < (tabOf x.k).m → j' < (tabOf x.k).m → (rowOf x.k j).vk = 4 → (rowOf x.k j').vk = 4 → j ≠ j' →
      sn.testBit j = true → sn.testBit j' = true →
      ((T j).2.l ≤ (T j').1.l ∨ (T j').2.l ≤ (T j).1.l) ∧ ((T j).2.i ≤ (T j').1.i ∨ (T j').2.i ≤ (T j).1.i))

/-! ## The loop's facts -/

structure OSt (x : OArgs) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) : Prop where
  dec : ∃ (seen : UInt32) (st : (kindOf x.k).σ),
    decodeMembers (kindOf x.k).fields kvs 0 (kindOf x.k).init = .ok (seen, st) ∧ seen.toNat = sn
  mem : Members x.k cc x.ob sn kvs
  tr : Tr x.k x.ob x.c cc
  ok : cc.OK
  top1 : x.k ≠ 5 → (areaOf x.k cc).n = (areaOf x.k x.c).n
  top2 : x.k = 4 → cc.IA.n = x.c.IA.n
  fr : FSt x sn cc

/-- At `pi_obj__member`: the cursor `c` at a key's opening quote (after `{` or `,` and whitespace). -/
structure MInv (x : OArgs) (c : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) : Prop where
  c_le : c ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take c
  cont : ContO x.L kvs c
  st : OSt x kvs sn cc

structure VInv (x : OArgs) (c3 j : Nat) (key : String) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) :
    Prop where
  c_le : c3 ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take c3
  cont : ∀ v c4, parseValue (line (x.L.drop c3)) = some (v, line (x.L.drop c4)) → c3 ≤ c4 →
    ContA x.L (kvs ++ [(key, v)]) c4
  j_lt : j < (tabOf x.k).m
  key : Key.ofString key = keyOf x.k j
  free : sn.testBit j = false
  st : OSt x kvs sn cc

/-- At `pi_obj__after`: the cursor `c4` after a member's value. -/
structure AInv (x : OArgs) (c4 : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) : Prop where
  c_le : c4 ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take c4
  cont : ContA x.L kvs c4
  st : OSt x kvs sn cc

/-- At `pi_obj__close`: the cursor `c` at the closing `}`, the object of the members `kvs` read up to it. -/
structure CInv (x : OArgs) (c : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) : Prop where
  c_lt : c < x.L.length
  nolf : 0x0A#8 ∉ x.L.take (c + 1)
  val : parseValue (line x.L) = some (.obj kvs, line (x.L.drop (c + 1)))
  st : OSt x kvs sn cc

/-- The grant of a callee below the frame: `pi_natlist`'s 32 and `pi_objlist`'s at rank `r - 1`, `dList (r - 1)`. -/
def dIn (r : Nat) : Nat := 32 + 96 * r

variable [XHost]

def rowAddr (k j : Nat) : BitVec 64 := descAddr k + BitVec.ofNat 64 (32 + 32 * j)

/-- The entry's facts that the loop keeps. -/
structure Fix (r : Nat) (x : OArgs) (t : MachineData) : Prop where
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
  /-- after a member's value: cursor `c4` -/
  | after (c4 : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells)
  /-- the closing brace at `c` -/
  | close (c : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells)

def VRegs (x : OArgs) (t s : MachineData) (c3 j sn : Nat) : Prop :=
  ERegs x t s (sn ||| 2 ^ j) ∧ s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 c3 ∧
  s.regs.rsi.toBitVec = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * (x.ob + (rowOf x.k j).off))

def cuts (r : Nat) (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pi_obj"
    | .member .. => "pi_obj__member"
    | .nat .. => "pi_obj__nat"
    | .bool .. => "pi_obj__bool"
    | .natlist .. => "pi_obj__natlist"
    | .after .. => "pi_obj__after"
    | .close .. => "pi_obj__close"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (objC r).args x s ∧ (objC r).acc x s ∧
        StackAt (dObj r) s.regs.rsp.toBitVec
    | .member c kvs sn cc => fun s =>
        ERegs x t s sn ∧ s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ Fix r x t ∧ MInv x c kvs sn cc
    | .nat c3 j key kvs sn cc => fun s =>
        VRegs x t s c3 j sn ∧ (rowOf x.k j).vk = 1 ∧ Fix r x t ∧ VInv x c3 j key kvs sn cc
    | .bool c3 j key kvs sn cc => fun s =>
        VRegs x t s c3 j sn ∧ (rowOf x.k j).vk = 2 ∧ Fix r x t ∧ VInv x c3 j key kvs sn cc
    | .natlist c3 j key kvs sn cc => fun s =>
        VRegs x t s c3 j sn ∧ (rowOf x.k j).vk = 3 ∧ Fix r x t ∧ VInv x c3 j key kvs sn cc
    | .after c4 kvs sn cc => fun s =>
        ERegs x t s sn ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 c4 ∧ Fix r x t ∧ AInv x c4 kvs sn cc
    | .close c kvs sn cc => fun s =>
        ERegs x t s sn ∧ s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ Fix r x t ∧ CInv x c kvs sn cc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dObj r)) (dObj r) ∗ ((objC r).pre x t.noMem ∗ R))
    | .member _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec (memRegion s.regs.rsp.toBitVec 8) cc)
    | .nat _ j _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec ↦₆₄ rowAddr x.k j) cc)
    | .bool _ j _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec ↦₆₄ rowAddr x.k j) cc)
    | .natlist _ _ _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec (memRegion s.regs.rsp.toBitVec 8) cc)
    | .after _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec (memRegion s.regs.rsp.toBitVec 8) cc)
    | .close _ _ _ cc => fun s =>
        SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec (memRegion s.regs.rsp.toBitVec 8) cc)
  meas
    | .entry => fun _ => 4 * x.L.length + 8
    | .member c _ _ _ => fun _ => 4 * (x.L.length + 1 - c) + 3
    | .nat c3 _ _ _ _ _ => fun _ => 4 * (x.L.length + 1 - c3) + 2
    | .bool c3 _ _ _ _ _ => fun _ => 4 * (x.L.length + 1 - c3) + 2
    | .natlist c3 _ _ _ _ _ => fun _ => 4 * (x.L.length + 1 - c3) + 2
    | .after c4 _ _ _ => fun _ => 4 * (x.L.length + 1 - c4) + 1
    | .close _ _ _ _ => fun _ => 0

theorem pre_eq (r : Nat) (x : OArgs) (t : MachineData) :
    (objC r).pre x t = (x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S x.c := rfl

end ConLecheX86.Prove.F1.PiObj
