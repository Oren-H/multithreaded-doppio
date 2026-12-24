import ConLecheX86.F2.Prove.Kept.PairHomeC
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import X86WP.Heap.Store
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Kept.Keep ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Kept.PairFar

open ConLecheX86.F2.Prove.Kept.PairHome

def w0 : Program := ⸨prog|
pm_way:
  pushq %rdi
  pushq %rsi
  movq 3864(%r14), %rsi
  xorl %edi, %edi
  movl %r8d, %eax
  movq %r8, %r11
  shrq $32, %r11
  leaq (%rax,%r11,4), %rax
  shlq $2, %rax
  andq $268435440, %rax
  movl $8, %r11d
  jmp pm_way__look⸩

def w1 : Program := ⸨prog|
pm_way__home:
  leaq (%r8,%rdi), %rax
  imulq $-1640531535, %rax, %rax
  movq %rax, %r11
  shrq $32, %r11
  xorq %r11, %rax
  movabsq $11400714819323198485, %r11
  imulq %r11, %rax
  shrq $36, %rax
  andq $-16, %rax
  movl $8, %r11d⸩

def w2 : Program := ⸨prog|
pm_way__look:
  cmpl %r9d, 12(%rsi,%rax)
  jne pm_way__ret
  cmpq %r8, (%rsi,%rax)
  jne pm_way__next
  cmpb %cl, 9(%rsi,%rax)
  je pm_way__ret⸩

def w3 : Program := ⸨prog|
pm_way__next:
  addq $16, %rax
  andq $268435440, %rax
  subl $1, %r11d
  jne pm_way__look
  addl $1, %edi
  cmpl $66, %edi
  jb pm_way__home
  movl $-1, %r11d
  jmp pm_way__look⸩

def w4 : Program := ⸨prog|
pm_way__ret:
  addq %rsi, %rax
  popq %rsi
  popq %rdi
  retq⸩

def f0 : Program := ⸨prog|
pm_far:
  pushq %rax
  movl 3860(%r14), %r9d
  callq pm_way
  xorl %ecx, %ecx
  cmpl %r9d, 12(%rax)
  jne pm_far__ret
  movzbl 8(%rax), %ecx
  addl $1, %ecx⸩

def f1 : Program := ⸨prog|
pm_far__ret:
  popq %rax
  retq⸩

def i0 : Program := ⸨prog|
pm_in:
  movl 3860(%r14), %r9d
  movl %edx, %ecx
  shrl $8, %ecx
  subq $8, %rsp
  callq pm_way
  addq $8, %rsp
  cmpl %r9d, 12(%rax)
  je pm_in__set
  subl $1, 3856(%r14)⸩

def i1 : Program := ⸨prog|
pm_in__set:
  movq %r8, (%rax)
  movl %edx, 8(%rax)
  movl %r9d, 12(%rax)
  retq⸩

def o0 : Program := ⸨prog|
pm_over:
  cmpl $2, 3856(%r14)
  jb pm_over__tight
  pushq %rax
  pushq %r8
  pushq %rdx
  movq 16(%r10), %r8
  cmpq $-1, %r8
  je pm_over__new
  movl 24(%r10), %edx
  movq $-1, 16(%r10)
  callq pm_in⸩

def o1 : Program := ⸨prog|
pm_over__new:
  popq %rdx
  popq %r8
  callq pm_in
  movl %r9d, 28(%r10)
  popq %rax
  retq⸩

def o2 : Program := ⸨prog|
pm_over__tight:
  cmpq $-1, 16(%r10)
  jne pm_over__shift
  movl $0, 28(%r10)
  jmp pm_over__first⸩

def o3 : Program := ⸨prog|
pm_over__shift:
  movq 0(%r10), %r9
  movq %r9, 16(%r10)
  movq 8(%r10), %r9
  movq %r9, 24(%r10)⸩

def o4 : Program := ⸨prog|
pm_over__first:
  movl 3860(%r14), %r9d
  movq %r8, 0(%r10)
  movl %edx, 8(%r10)
  movl %r9d, 12(%r10)
  retq⸩

def codeW : Program := w0 ++ w1 ++ w2 ++ w3 ++ w4
def codeF : Program := f0 ++ f1
def codeI : Program := i0 ++ i1
def codeO : Program := o0 ++ o1 ++ o2 ++ o3 ++ o4

variable [XHost]

/-! ## `pm_way` -/

/-- The walk's ghost values: the second home, the map it holds, the pair and its tag. -/
structure WayArgs where
  h : HImg
  m : Std.HashMap Key Bool
  k : Key

/-- What the look and the walk ask of a pair and its tag. -/
def KeyOK (k : Key) : Prop := k.1.1 < 2 ^ 32 ∧ k.1.2 < 2 ^ 32 ∧ k.2 < 256

/-- The access facts of all four: the state's words, the area. -/
def FarAcc (h : HImg) (S : BitVec 64) : Prop := WrOK S 4096 ∧ WrOK h.base (8 * h.ws.length)

/-- The walk's end: the first place of the pair's path that is empty at the running number or holds the pair. -/
def WayEnd (h : HImg) (k : Key) (d : Nat) : Prop :=
  At h.tab (way hLg) k d ∧ (stamp (h.word1 k d) = h.num → h.word0 k d = keyW k.1.1 k.1.2 ∧ (h.word1 k d).toNat / 2 ^ 8 % 2 ^ 8 = k.2)

/-- `pm_way(r8 = the pair's word, r9d = the number, cl = the tag)`: `rax` the address of the walk's end; `rax` and `r11` are written, nothing else. -/
def wayC : Contract WayArgs where
  pre x t := HCells t.regs.r14.toBitVec x.h
  args x t := HRel x.h x.m ∧ KeyOK x.k ∧ t.regs.r8.toBitVec = keyW x.k.1.1 x.k.1.2 ∧ t.regs.r9.toBitVec = BitVec.ofNat 64 x.h.num ∧ t.regs.rcx.toBitVec.toNat % 2 ^ 8 = x.k.2
  post x t _ := HCells t.regs.r14.toBitVec x.h
  res x t s := (∃ d, WayEnd x.h x.k d ∧ s.regs.rax.toBitVec = x.h.base + BitVec.ofNat 64 (16 * way hLg x.k d)) ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10
  acc x t := FarAcc x.h t.regs.r14.toBitVec

/-! ## `pm_far` -/

/-- The look's answer: 0, or the pair's answer and one. -/
def farW (o : Option Bool) : Nat := match o with | none => 0 | some r => r.toNat + 1

/-- `pm_far(r8 = the pair's word, cl = the tag)`: `rcx` is 0 where the pair is not in the second home, else its answer and one; `rcx`, `r9`, `r11` are written, nothing else. -/
def farC : Contract WayArgs where
  pre x t := HCells t.regs.r14.toBitVec x.h
  args x t := HRel x.h x.m ∧ KeyOK x.k ∧ t.regs.r8.toBitVec = keyW x.k.1.1 x.k.1.2 ∧ t.regs.rcx.toBitVec.toNat % 2 ^ 8 = x.k.2
  post x t _ := HCells t.regs.r14.toBitVec x.h
  res x t s := s.regs.rcx.toBitVec = BitVec.ofNat 64 (farW x.m[x.k]?) ∧ s.regs.rax = t.regs.rax ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r10 = t.regs.r10
  acc x t := FarAcc x.h t.regs.r14.toBitVec

/-! ## `pm_in` -/

/-- The put's ghost values: the look's, and the pair's answer. -/
structure InArgs where
  h : HImg
  m : Std.HashMap Key Bool
  k : Key
  r : Bool

/-- The low half of the value's word that `edx` holds: the answer, the tag. -/
def lowW (k : Key) (r : Bool) : Nat := r.toNat + 2 ^ 8 * k.2

/-- **How far the number may rise** behind an operation of the table: it is the one before, or at most `2 ^ 31`. -/
def NumCap (n n' : Nat) : Prop := n' = n ∨ n' ≤ 2 ^ 31

/-- The second home behind a put. -/
def InPost (h : HImg) (m : Std.HashMap Key Bool) (k : Key) (r : Bool) (h' : HImg) : Prop := HRel h' (put hBound m k r) ∧ h'.num = h.num ∧ h'.base = h.base

/-- `pm_in(r8 = the pair's word, edx = its answer and 256 times its tag)`: the put into the second home, where there is room; `r9d` is the running number. -/
def inC : Contract InArgs where
  pre x t := HCells t.regs.r14.toBitVec x.h
  args x t := HRel x.h x.m ∧ KeyOK x.k ∧ t.regs.r8.toBitVec = keyW x.k.1.1 x.k.1.2 ∧ t.regs.rdx.toBitVec.toNat % 2 ^ 32 = lowW x.k x.r ∧ 0 < x.h.room
  post x t s := ∃∗ h', ⌜InPost x.h x.m x.k x.r h' ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 h'.num⌝ ∗ HCells t.regs.r14.toBitVec h'
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r10 = t.regs.r10
  acc x t := FarAcc x.h t.regs.r14.toBitVec

/-! ## `pm_over` -/

/-- The mark in the place of a pair's word. -/
def markW : BitVec 64 := BitVec.allOnes 64

/-- The ghost values: the second home, the new pair, the first table's words from `pb`, the set's first word `j`, what stands in the set's second way (`none`: the mark). -/
structure OverArgs where
  h : HImg
  m : Std.HashMap Key Bool
  k : Key
  r : Bool
  pb : BitVec 64
  ws : List (BitVec 64)
  j : Nat
  old : Option (Key × Bool)

/-- What the set's second way says of `old`. -/
def OldOK (ws : List (BitVec 64)) (j : Nat) : Option (Key × Bool) → Prop
  | none => ws.getD (j + 2) 0#64 = markW
  | some (k, r) => KeyOK k ∧ keyW k.1.1 k.1.2 ≠ markW ∧ ws.getD (j + 2) 0#64 = keyW k.1.1 k.1.2 ∧ (ws.getD (j + 3) 0#64).toNat % 2 ^ 32 = lowW k r

/-- The map once the second way is put aside. -/
def putOld (m : Std.HashMap Key Bool) : Option (Key × Bool) → Std.HashMap Key Bool
  | none => m
  | some (k, r) => put hBound m k r

/-- The set behind both puts: the mark in its second way, under the running number. -/
def overWs (ws : List (BitVec 64)) (j num : Nat) : List (BitVec 64) :=
  (ws.set (j + 2) markW).set (j + 3) (putW (ws.getD (j + 3) 0#64) 4 .W32 (BitVec.ofNat 32 num))

/-- **The set behind a put without room**, for the new pair's words `K`, `v`. Where the second way is the mark, the pairs put last stand in the second home: the new pair takes the first way, the mark
stays, under the number 0, which no running number is: the next put into the set takes the other branch. Else the first way takes the second's place, the new pair takes the first way. -/
def tightWs (ws : List (BitVec 64)) (j : Nat) (K v : BitVec 64) : List (BitVec 64) :=
  if ws.getD (j + 2) 0#64 = markW then ((ws.set (j + 3) (putW (ws.getD (j + 3) 0#64) 4 .W32 0#32)).set j K).set (j + 1) v
  else (((ws.set (j + 2) (ws.getD j 0#64)).set (j + 3) (ws.getD (j + 1) 0#64)).set j K).set (j + 1) v

/-- **The second home and the set behind the call.** -/
def OverPost (x : OverArgs) (h' : HImg) (ws' : List (BitVec 64)) : Prop :=
  if x.h.room < 2 then h' = x.h ∧ ws' = tightWs x.ws x.j (keyW x.k.1.1 x.k.1.2) (valW x.r x.k.2 x.h.num)
  else HRel h' (put hBound (putOld x.m x.old) x.k x.r) ∧ h'.num = x.h.num ∧ h'.base = x.h.base ∧ ws' = overWs x.ws x.j x.h.num

/-- `pm_over(r8 = the new pair's word, edx = its answer and 256 times its tag, r10 = the set)`. With room for two pairs the set's second way, if it is not the mark, goes to the second home, then the
new pair; the second way is the mark then, under the running number. Else the second home stays as it is and the new pair stands in the set. `rax` is kept: a caller holds its answer there. -/
def overC : Contract OverArgs where
  pre x t := HCells t.regs.r14.toBitVec x.h ∗ (x.pb ↦₆₄* x.ws)
  args x t := HRel x.h x.m ∧ KeyOK x.k ∧ t.regs.r8.toBitVec = keyW x.k.1.1 x.k.1.2 ∧ t.regs.rdx.toBitVec.toNat % 2 ^ 32 = lowW x.k x.r ∧
    t.regs.r10.toBitVec = x.pb + BitVec.ofNat 64 (8 * x.j) ∧ x.j + 3 < x.ws.length ∧ x.pb.toNat + 8 * x.ws.length < 2 ^ 64 ∧ OldOK x.ws x.j x.old
  post x t _ := ∃∗ y : HImg × List (BitVec 64), ⌜OverPost x y.1 y.2⌝ ∗ (HCells t.regs.r14.toBitVec y.1 ∗ (x.pb ↦₆₄* y.2))
  res _ t s := s.regs.rax = t.regs.rax ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r10 = t.regs.r10
  acc x t := FarAcc x.h t.regs.r14.toBitVec ∧ WrOK x.pb (8 * x.ws.length)

end ConLecheX86.F2.Prove.Kept.PairFar
