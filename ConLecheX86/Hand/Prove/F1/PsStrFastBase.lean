import ConLecheX86.Prove.F1.PsStrC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Hand.Prove.F1.PsStrFast

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStr
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes clsAddr psStrC)

def b0 : Program := ⸨prog|
ps_str:
  leaq ps_str__cls(%rip), %r8
  movq %rdi, %rdx
  xorl %r11d, %r11d
  jmp ps_str__fast⸩

def b1 : Program := ⸨prog|
ps_str__fnext:
  addq $1, %rdx⸩

def b2 : Program := ⸨prog|
ps_str__fast:
  movzbl (%rdx), %eax
  cmpb $0, (%r8,%rax)
  je ps_str__fnext
  movzbl (%r8,%rax), %ecx
  cmpl $1, %ecx
  jne ps_str__fother
  movq %rdx, %rax
  subq %rdi, %rax
  movq %rdi, (%rsi)
  movq %rax, 8(%rsi)
  addq $1, %rdx
  retq⸩

def b3 : Program := ⸨prog|
ps_str__fother:
  cmpl $4, %ecx
  je ps_str__utf8
  cmpl $2, %ecx
  jne cl_reject
  movq 1616(%r14), %r10
  xorl %r9d, %r9d
  movl $1, %r11d
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq 2176(%r14), %rcx
  ja cl_exhausted
  movq %rdi, %rcx
  jmp ps_str__ctest⸩

def b4 : Program := ⸨prog|
ps_str__cloop:
  movzbl (%rcx), %eax
  movb %al, (%r10,%r9)
  addq $1, %rcx
  addq $1, %r9⸩

def b5 : Program := ⸨prog|
ps_str__ctest:
  cmpq %rdx, %rcx
  jne ps_str__cloop
  jmp ps_str__esc⸩

def b6 : Program := ⸨prog|
ps_str__copy:
  movzbl (%rdx), %eax
  movzbl (%r8,%rax), %ecx
  testl %ecx, %ecx
  jne ps_str__cother
  cmpq 2176(%r14), %r9
  jae cl_exhausted
  movb %al, (%r10,%r9)
  addq $1, %r9
  addq $1, %rdx
  jmp ps_str__copy⸩

def b7 : Program := ⸨prog|
ps_str__cother:
  cmpl $1, %ecx
  jne ps_str__cother2
  movq %r10, (%rsi)
  movq %r9, 8(%rsi)
  movq %r9, %rax
  addq $1, %rdx
  retq⸩

def b8 : Program := ⸨prog|
ps_str__cother2:
  cmpl $4, %ecx
  je ps_str__utf8
  cmpl $2, %ecx
  jne cl_reject⸩

def b9 : Program := ⸨prog|
ps_str__esc:
  movzbl 1(%rdx), %eax
  cmpl $117, %eax
  je ps_str__u
  movl $34, %ecx
  cmpl $34, %eax
  je ps_str__estore
  movl $92, %ecx
  cmpl $92, %eax
  je ps_str__estore
  movl $47, %ecx
  cmpl $47, %eax
  je ps_str__estore
  movl $8, %ecx
  cmpl $98, %eax
  je ps_str__estore
  movl $12, %ecx
  cmpl $102, %eax
  je ps_str__estore
  movl $10, %ecx
  cmpl $110, %eax
  je ps_str__estore
  movl $13, %ecx
  cmpl $114, %eax
  je ps_str__estore
  movl $9, %ecx
  cmpl $116, %eax
  jne cl_reject⸩

def b10 : Program := ⸨prog|
ps_str__estore:
  cmpq 2176(%r14), %r9
  jae cl_exhausted
  movb %cl, (%r10,%r9)
  addq $1, %r9
  addq $2, %rdx
  jmp ps_str__copy⸩

def b11 : Program := ⸨prog|
ps_str__u:
  movzbl 2(%rdx), %eax
  movzbl 256(%r8,%rax), %eax
  cmpl $15, %eax
  ja cl_reject
  movzbl 3(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_reject
  shll $4, %eax
  orl %ecx, %eax
  movzbl 4(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_reject
  shll $4, %eax
  orl %ecx, %eax
  movzbl 5(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_reject
  shll $4, %eax
  orl %ecx, %eax
  cmpl $55296, %eax
  jb ps_str__ubmp
  cmpl $57344, %eax
  jae ps_str__ubmp
  cmpl $56320, %eax
  jae ps_str__bad
  cmpb $92, 6(%rdx)
  jne ps_str__bad
  cmpb $117, 7(%rdx)
  jne ps_str__bad
  movzbl 8(%rdx), %edi
  movzbl 256(%r8,%rdi), %edi
  cmpl $15, %edi
  ja cl_reject
  movzbl 9(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_reject
  shll $4, %edi
  orl %ecx, %edi
  movzbl 10(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_reject
  shll $4, %edi
  orl %ecx, %edi
  movzbl 11(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_reject
  shll $4, %edi
  orl %ecx, %edi
  subl $56320, %edi
  cmpl $1023, %edi
  ja ps_str__bad
  subl $55296, %eax
  shll $10, %eax
  addl %edi, %eax
  addl $65536, %eax
  leaq 4(%r9), %rcx
  cmpq 2176(%r14), %rcx
  ja cl_exhausted
  movl %eax, %ecx
  shrl $18, %ecx
  orl $240, %ecx
  movb %cl, (%r10,%r9)
  movl %eax, %ecx
  shrl $12, %ecx
  andl $63, %ecx
  orl $128, %ecx
  movb %cl, 1(%r10,%r9)
  movl %eax, %ecx
  shrl $6, %ecx
  andl $63, %ecx
  orl $128, %ecx
  movb %cl, 2(%r10,%r9)
  andl $63, %eax
  orl $128, %eax
  movb %al, 3(%r10,%r9)
  addq $4, %r9
  addq $12, %rdx
  jmp ps_str__copy⸩

def b12 : Program := ⸨prog|
ps_str__ubmp:
  addq $6, %rdx
  cmpl $128, %eax
  jae ps_str__ub2
  cmpq 2176(%r14), %r9
  jae cl_exhausted
  movb %al, (%r10,%r9)
  addq $1, %r9
  jmp ps_str__copy⸩

def b13 : Program := ⸨prog|
ps_str__ub2:
  cmpl $2048, %eax
  jae ps_str__ub3
  leaq 2(%r9), %rcx
  cmpq 2176(%r14), %rcx
  ja cl_exhausted
  movl %eax, %ecx
  shrl $6, %ecx
  orl $192, %ecx
  movb %cl, (%r10,%r9)
  andl $63, %eax
  orl $128, %eax
  movb %al, 1(%r10,%r9)
  addq $2, %r9
  jmp ps_str__copy⸩

def b14 : Program := ⸨prog|
ps_str__ub3:
  leaq 3(%r9), %rcx
  cmpq 2176(%r14), %rcx
  ja cl_exhausted
  movl %eax, %ecx
  shrl $12, %ecx
  orl $224, %ecx
  movb %cl, (%r10,%r9)
  movl %eax, %ecx
  shrl $6, %ecx
  andl $63, %ecx
  orl $128, %ecx
  movb %cl, 1(%r10,%r9)
  andl $63, %eax
  orl $128, %eax
  movb %al, 2(%r10,%r9)
  addq $3, %r9
  jmp ps_str__copy⸩

def b15 : Program := ⸨prog|
ps_str__utf8:
  movzbl 1(%rdx), %ecx
  cmpl $224, %eax
  jae ps_str__u3
  cmpl $194, %eax
  jb ps_str__bad
  subl $128, %ecx
  cmpl $63, %ecx
  ja ps_str__bad
  movl $2, %eax
  jmp ps_str__uok⸩

def b16 : Program := ⸨prog|
ps_str__u3:
  cmpl $240, %eax
  jae ps_str__u4
  cmpl $224, %eax
  je ps_str__ue0
  cmpl $237, %eax
  je ps_str__ued
  subl $128, %ecx
  cmpl $63, %ecx
  ja ps_str__bad
  jmp ps_str__u3c⸩

def b17 : Program := ⸨prog|
ps_str__ue0:
  subl $160, %ecx
  cmpl $31, %ecx
  ja ps_str__bad
  jmp ps_str__u3c⸩

def b18 : Program := ⸨prog|
ps_str__ued:
  subl $128, %ecx
  cmpl $31, %ecx
  ja ps_str__bad⸩

def b19 : Program := ⸨prog|
ps_str__u3c:
  movzbl 2(%rdx), %ecx
  subl $128, %ecx
  cmpl $63, %ecx
  ja ps_str__bad
  movl $3, %eax
  jmp ps_str__uok⸩

def b20 : Program := ⸨prog|
ps_str__u4:
  cmpl $244, %eax
  ja ps_str__bad
  je ps_str__uf4
  cmpl $240, %eax
  je ps_str__uf0
  subl $128, %ecx
  cmpl $63, %ecx
  ja ps_str__bad
  jmp ps_str__u4c⸩

def b21 : Program := ⸨prog|
ps_str__uf0:
  subl $144, %ecx
  cmpl $47, %ecx
  ja ps_str__bad
  jmp ps_str__u4c⸩

def b22 : Program := ⸨prog|
ps_str__uf4:
  subl $128, %ecx
  cmpl $15, %ecx
  ja ps_str__bad⸩

def b23 : Program := ⸨prog|
ps_str__u4c:
  movzbl 2(%rdx), %ecx
  subl $128, %ecx
  cmpl $63, %ecx
  ja ps_str__bad
  movzbl 3(%rdx), %ecx
  subl $128, %ecx
  cmpl $63, %ecx
  ja ps_str__bad
  movl $4, %eax⸩

def b24 : Program := ⸨prog|
ps_str__uok:
  testl %r11d, %r11d
  jne ps_str__ucopy
  addq %rax, %rdx
  jmp ps_str__fast⸩

def b25 : Program := ⸨prog|
ps_str__ucopy:
  leaq (%r9,%rax), %rcx
  cmpq 2176(%r14), %rcx
  ja cl_exhausted⸩

def b26 : Program := ⸨prog|
ps_str__ucl:
  movzbl (%rdx), %ecx
  movb %cl, (%r10,%r9)
  addq $1, %rdx
  addq $1, %r9
  subl $1, %eax
  jne ps_str__ucl
  jmp ps_str__copy⸩

def b27 : Program := ⸨prog|
ps_str__bad:
  movzbl (%rdx), %eax
  movzbl (%r8,%rax), %ecx
  cmpl $1, %ecx
  je cl_reject
  cmpl $3, %ecx
  je cl_reject
  cmpl $2, %ecx
  jne ps_str__bnext
  cmpb $32, 1(%rdx)
  jb cl_reject
  addq $1, %rdx⸩

def b28 : Program := ⸨prog|
ps_str__bnext:
  addq $1, %rdx
  jmp ps_str__bad⸩

def code : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++
    b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++
    b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28

variable [XHost]

/-! ## The proof: a table of cuts -/

omit [XHost] in
/-- `x.sl ↦₆₄* [u, v]` as its two cells. -/
theorem slot_eq (a u v : BitVec 64) : (a ↦₆₄* [u, v]) = ((a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ v)) := by
  simp only [pointsToWords64, SepProp.sepConj_emp]

inductive Cut
  | entry
  /-- FAST mode at `ps_str__fast`: `k` bytes read, plain characters -/
  | fast (k : Nat)
  /-- FAST mode at `ps_str__utf8`: a byte from `0x80` on at `k` -/
  | utf8F (k : Nat)
  | ctest (k j : Nat)
  /-- COPY mode at `ps_str__esc`: a backslash at `k`, `A` written -/
  | esc (k : Nat) (A : List (BitVec 8))
  /-- COPY mode at `ps_str__estore`: the short escape at `k` writes the byte `w` -/
  | estore (k : Nat) (A : List (BitVec 8)) (w : Nat)
  /-- COPY mode at `ps_str__u`: `\\u` at `k` -/
  | u (k : Nat) (A : List (BitVec 8))
  /-- COPY mode at `ps_str__ubmp`: `\\uXXXX` at `k` reads the character `u` of the basic plane -/
  | ubmp (k : Nat) (A : List (BitVec 8)) (u : Nat)
  /-- COPY mode at `ps_str__copy`: `k` bytes read, `A` written -/
  | copy (k : Nat) (A : List (BitVec 8))
  /-- COPY mode at `ps_str__utf8` -/
  | utf8C (k : Nat) (A : List (BitVec 8))
  | ucl (k n i : Nat) (A : List (BitVec 8))
  /-- `ps_str__bad` at `k` (con-leche's `strClose` finished from there), the rest of the heap `Fr` -/
  | bad (k : Nat) (Fr : SepProp)

/-- What holds at every cut. -/
def Common (x : StrArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  LineInv x.L ∧ x.buf.length = x.cap ∧ s.regs.r8.toBitVec = clsAddr ∧ s.regs.rsi.toBitVec = x.sl ∧
  s.regs.r14.toBitVec = x.S ∧ X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK clsAddr 512 ∧
  X86WP.RdOK (s.regs.r14.toBitVec + 1616#64) 8 ∧ X86WP.WrOK s.regs.rsi.toBitVec 16 ∧
  X86WP.WrOK x.base x.cap ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ X86WP.RdOK (s.regs.r14.toBitVec + 2176#64) 8 ∧
  x.cap ≤ 2 ^ 28

/-- The width of the measure's second place. -/
abbrev W : Nat := 2 ^ 64 + 16

def cuts (x : StrArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ps_str" | .fast _ => "ps_str__fast" | .utf8F _ => "ps_str__utf8"
    | .ctest _ _ => "ps_str__ctest" | .esc _ _ => "ps_str__esc" | .estore _ _ _ => "ps_str__estore"
    | .u _ _ => "ps_str__u" | .ubmp _ _ _ => "ps_str__ubmp" | .copy _ _ => "ps_str__copy"
    | .utf8C _ _ => "ps_str__utf8" | .ucl _ _ _ _ => "ps_str__ucl" | .bad _ _ => "ps_str__bad"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        psStrC.args x s ∧ psStrC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .fast k => fun s => Common x t s ∧ s.regs.rdi.toBitVec = x.p ∧
        s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧ s.regs.r11.toBitVec = 0#64 ∧ 0x0A#8 ∉ x.L.take k ∧
        0x5C#8 ∉ x.L.take k ∧ FastOk x.L k
    | .utf8F k => fun s => Common x t s ∧ s.regs.rdi.toBitVec = x.p ∧
        s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧ s.regs.r11.toBitVec = 0#64 ∧
        0x0A#8 ∉ x.L.take (k + 1) ∧ 0x5C#8 ∉ x.L.take k ∧ FastOk x.L k ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (x.L.getD k 0#8).toNat
    | .ctest k j => fun s => Common x t s ∧ s.regs.rdi.toBitVec = x.p ∧
        s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧ s.regs.rcx.toBitVec = x.p + BitVec.ofNat 64 j ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 j ∧ s.regs.r10.toBitVec = x.base ∧ s.regs.r11.toBitVec = 1#64 ∧
        j ≤ k ∧ k ≤ x.cap ∧ x.L.getD k 0#8 = 0x5C#8 ∧ 0x0A#8 ∉ x.L.take (k + 1) ∧ FastOk x.L k ∧
        X86WP.WrOK s.regs.r10.toBitVec (x.cap)
    | .esc k A => fun s => Common x t s ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 A.length ∧ s.regs.r10.toBitVec = x.base ∧
        s.regs.r11.toBitVec = 1#64 ∧ A.length ≤ x.cap ∧ x.L.getD k 0#8 = 0x5C#8 ∧
        0x0A#8 ∉ x.L.take (k + 1) ∧ CopyOk x.L k A ∧ X86WP.WrOK s.regs.r10.toBitVec (x.cap)
    | .estore k A w => fun s => Common x t s ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 A.length ∧ s.regs.r10.toBitVec = x.base ∧
        s.regs.r11.toBitVec = 1#64 ∧ A.length ≤ x.cap ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 w ∧
        ShortEsc (x.L.getD (k + 1) 0#8).toNat w ∧ x.L.getD k 0#8 = 0x5C#8 ∧
        0x0A#8 ∉ x.L.take (k + 1) ∧ CopyOk x.L k A ∧ X86WP.WrOK s.regs.r10.toBitVec (x.cap)
    | .u k A => fun s => Common x t s ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 A.length ∧ s.regs.r10.toBitVec = x.base ∧
        s.regs.r11.toBitVec = 1#64 ∧ A.length ≤ x.cap ∧ x.L.getD k 0#8 = 0x5C#8 ∧ x.L.getD (k + 1) 0#8 = 0x75#8 ∧
        0x0A#8 ∉ x.L.take (k + 2) ∧ CopyOk x.L k A ∧ X86WP.WrOK s.regs.r10.toBitVec (x.cap)
    | .ubmp k A u => fun s => Common x t s ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 A.length ∧ s.regs.r10.toBitVec = x.base ∧
        s.regs.r11.toBitVec = 1#64 ∧ A.length ≤ x.cap ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 u ∧
        u < 0x10000 ∧ (u < 0xD800 ∨ 0xE000 ≤ u) ∧ ConLeche.Json.StrChar (bytesU ((x.L.drop k).take 6)) (Char.ofNat u) ∧
        0x0A#8 ∉ x.L.take (k + 6) ∧ CopyOk x.L k A ∧ X86WP.WrOK s.regs.r10.toBitVec (x.cap)
    | .copy k A => fun s => Common x t s ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 A.length ∧ s.regs.r10.toBitVec = x.base ∧
        s.regs.r11.toBitVec = 1#64 ∧ A.length ≤ x.cap ∧ 0x0A#8 ∉ x.L.take k ∧ CopyOk x.L k A ∧
        X86WP.WrOK s.regs.r10.toBitVec (x.cap)
    | .utf8C k A => fun s => Common x t s ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 A.length ∧ s.regs.r10.toBitVec = x.base ∧
        s.regs.r11.toBitVec = 1#64 ∧ A.length ≤ x.cap ∧ 0x0A#8 ∉ x.L.take (k + 1) ∧ CopyOk x.L k A ∧
        X86WP.WrOK s.regs.r10.toBitVec (x.cap) ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (x.L.getD k 0#8).toNat
    | .ucl k n i A => fun s => Common x t s ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (k + i) ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 (A.length + i) ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (n - i) ∧
        s.regs.r10.toBitVec = x.base ∧ s.regs.r11.toBitVec = 1#64 ∧ i < n ∧ n ≤ 4 ∧ A.length + n ≤ x.cap ∧
        0x0A#8 ∉ x.L.take (k + n) ∧ CopyOk x.L k A ∧
        (∃ c, ConLeche.Json.PlainChar c ∧ bytesU ((x.L.drop k).take n) = String.utf8EncodeChar c) ∧
        X86WP.WrOK s.regs.r10.toBitVec (x.cap)
    | .bad k _ => fun s => Common x t s ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧ 0x0A#8 ∉ x.L.take k
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (psStrC.pre x t.noMem ∗ R))
    | .fast _ | .utf8F _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (x.base ↦ₛ x.buf)) ∗ R))
    | .ctest _ j => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (x.L.take j ++ x.buf.drop j))) ∗ R))
    | .esc _ A | .estore _ A _ | .u _ A | .ubmp _ A _ | .copy _ A | .utf8C _ A => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R))
    | .ucl k _ i A => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ (x.L.drop k).take i ++ x.buf.drop (A.length + i)))) ∗ R))
    | .bad _ Fr => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ Fr) ∗ R))
  meas
    | .entry => fun _ => lex W (x.L.length + 1) 0
    | .fast k => fun _ => lex W (x.L.length - k) (2 ^ 64 + 10)
    | .utf8F k => fun _ => lex W (x.L.length - k) 4
    | .ctest k j => fun _ => lex W (x.L.length - k) (6 + (k - j))
    | .esc k _ => fun _ => lex W (x.L.length - k) 5
    | .estore k _ _ => fun _ => lex W (x.L.length - k) 4
    | .u k _ => fun _ => lex W (x.L.length - k) 4
    | .ubmp k _ _ => fun _ => lex W (x.L.length - k) 3
    | .copy k _ => fun _ => lex W (x.L.length - k) (2 ^ 64 + 10)
    | .utf8C k _ => fun _ => lex W (x.L.length - k) 4
    | .ucl k _ i _ => fun _ => lex W (x.L.length - (k + i)) 3
    | .bad k _ => fun _ => lex W (x.L.length - k) 1

/-- A give-up: the contract's end, the caller's frame unchanged. -/
theorem ps_end {x : StrArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {A B : SepProp}
    (ha : GiveUp a) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ A ∗ B ∗ R) :
    psStrC.Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩

theorem exh : GiveUp (Kraken.Labels.label! "cl_exhausted") := Or.inr (Or.inr rfl)

theorem rej : GiveUp (Kraken.Labels.label! "cl_reject") := Or.inr (Or.inl rfl)

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem ps_ret {x : StrArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {ptr : BitVec 64}
    {buf' : List (BitVec 8)}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : StrRes x st.regs.rax.toBitVec st.regs.rdx.toBitVec ptr buf')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗ ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.sl ↦₆₄ ptr) ∗
        ((x.sl + 8#64) ↦₆₄ st.regs.rax.toBitVec) ∗ (x.base ↦ₛ buf')) ∗ R)) :
    psStrC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨n, str, hout, hwhere⟩ := hres
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨n, str, hout⟩⟩
  apply sysv_ret_mem (by omega)
  apply ret_mem0
  simp only [psStrC]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_)) hm
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro ptr)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro buf')
  refine SepProp.entails_trans ?_ (SepProp.pure_intro ⟨n, str, hout, hwhere⟩)
  rw [slot_eq, SepProp.sepConj_assoc]
  exact SepProp.entails_refl _

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, h14, hinv, hbuf, hcap⟩, ⟨hrL, hrC, hrS, hwS, hwB, hrK⟩, hrsp⟩ := hpre
  simp only [psStrC] at hmem
  xrun hk
  xcut (.fast 0)
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, rfl, hsi, h14, hrL, hrC, by rw [h14]; exact hrS,
      by rw [hsi]; exact hwS, hwB, hrsp, by rw [h14]; exact hrK, hcap⟩, hdi, hdi, trivial, by simp, by simp, fastOk_zero _⟩
  · simp only [psStrC] at hm
    rw [slot_eq, ← h14, ← hsi] at hm
    xsep hm
  · exact lex_lt_of_lt (by decide) (by omega)

omit [XHost] in
/-- No LF among the first `i` bytes, a LF at `e`, 7 bytes after it: 8 bytes from `i` on are there. -/
theorem lf_bound {L : List (BitVec 8)} {i : Nat} (hinv : LineInv L) (hno : 0x0A#8 ∉ L.take i) :
    i + 8 ≤ L.length := by
  obtain ⟨⟨e, he, hlen⟩, _⟩ := hinv
  rcases Nat.lt_or_ge e i with h | h
  · exfalso; apply hno
    rw [List.mem_iff_getElem?]
    exact ⟨e, by rw [List.getElem?_take]; simp [h, he]⟩
  · omega

/-! ## Bytes (as in `ConLecheX86.Prove.F1.KeyLemmas`, which this file does not import) -/

omit [XHost] in
theorem wob8_eq (a : BitVec 8) : wordOfBytes .W8 [a] = a :=
  BitVec.eq_of_toNat_eq (ConLecheX86.Prove.F1.wob8_toNat a)

omit [XHost] in
/-- The 1-byte load at `j` of a byte list is its byte `j`. -/
theorem load8 (L : List (BitVec 8)) (j : Nat) (hj : j < L.length) :
    wordOfBytes .W8 ((L.drop j).take 1) = L.getD j 0#8 := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  exact wob8_eq _

omit [XHost] in
theorem take_succ_drop (L : List (BitVec 8)) (j n : Nat) (hj : j < L.length) :
    (L.drop j).take (n + 1) = L.getD j 0#8 :: (L.drop (j + 1)).take n := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [List.take_succ_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

omit [XHost] in
theorem sw64_sw32 (b : BitVec 8) : BitVec.setWidth 64 (BitVec.setWidth 32 b) = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] <;> omega

omit [XHost] in
theorem byte_lt {L : List (BitVec 8)} {i : Nat} : (L.getD i 0#8).toNat < 256 := (L.getD i 0#8).isLt

omit [XHost] in
/-- The loaded byte, zero-extended twice, as a number. -/
theorem ld_byte {L : List (BitVec 8)} {i : Nat} (h : i < L.length) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop i).take 1))) =
      BitVec.ofNat 64 (L.getD i 0#8).toNat := by
  rw [load8 L i h, sw64_sw32]

/-- The class table's entry for a byte `b`, as `movzbl (%r8,%rax)` reads it. -/
theorem cls_rd {Q F : SepProp} (h : Q ⊢ (clsAddr ↦ᵣ clsBytes) ∗ F) {b : Nat} (hb : b < 256) {addr : BitVec 64}
    (haddr : addr = clsAddr + BitVec.ofNat 64 b) :
    X86WP.MemRd (SepProp.Satisfies Q) addr .W8 (BitVec.ofNat 8 (clsOfN b)) := by
  have r := rd_at b .W8 h (by simp only [Width.bytes, clsBytes_length]; omega) haddr
  rwa [show Width.W8.bytes = 1 from rfl, cls_at hb, wob8_eq] at r

omit [XHost] in
theorem psub (p : BitVec 64) (i : Nat) : p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

omit [XHost] in
theorem padd (p : BitVec 64) (i c : Nat) : p + BitVec.ofNat 64 i + BitVec.ofNat 64 c = p + BitVec.ofNat 64 (i + c) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

omit [XHost] in
theorem ult_false {c i : Nat} (hc : c < 2 ^ 64) (h : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 i) = false) :
    i % 2 ^ 64 ≤ c := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h
  omega

omit [XHost] in
theorem nmem_succ {L : List (BitVec 8)} {i : Nat} {a : BitVec 8} (hi : i < L.length) (h1 : a ∉ L.take i)
    (h2 : L.getD i 0#8 ≠ a) : a ∉ L.take (i + 1) := by
  intro h
  rw [List.take_add_one, List.mem_append] at h
  rcases h with h | h
  · exact h1 h
  · rw [List.getElem?_eq_getElem hi] at h
    simp only [Option.toList_some, List.mem_singleton] at h
    apply h2; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp [h]

omit [XHost] in
theorem byte_ne {b : BitVec 8} {n : Nat} (hn : n < 256) (h : b.toNat ≠ n) : b ≠ BitVec.ofNat 8 n := by
  intro e; apply h; rw [e, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem byte_eq {b : BitVec 8} {n : Nat} (hn : n < 256) (h : b.toNat = n) : b = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem bytesU_one {L : List (BitVec 8)} {i : Nat} (hi : i < L.length) :
    bytesU ((L.drop i).take 1) = [UInt8.ofNat (L.getD i 0#8).toNat] := by
  rw [take_succ_drop L i 0 hi, List.take_zero]
  simp only [bytesU, List.map_cons, List.map_nil]
  congr 1
  apply UInt8.toBitVec_inj.mp; simp

omit [XHost] in
/-- FAST mode's return: the closing quote at `i`, no backslash before it. -/
theorem fast_res {x : StrArgs} {i : Nat} (hiL : i < x.L.length)
    (hnolf : 0x0A#8 ∉ x.L.take i) (hnobs : 0x5C#8 ∉ x.L.take i) (hfast : FastOk x.L i)
    (hq : x.L.getD i 0#8 = 0x22#8) :
    StrRes x (x.p + BitVec.ofNat 64 i - x.p) (x.p + BitVec.ofNat 64 i + 1#64) x.p x.buf := by
  obtain ⟨cs, hp, hb⟩ := hfast
  have hsize : (String.ofList cs).utf8ByteSize = i := by
    rw [ofList_size, hb, bytesU_length, List.length_take]; omega
  have hq' : x.L[i] = 0x22#8 := by
    rw [← hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]; rfl
  refine ⟨i + 1, String.ofList cs, ⟨str_end hiL hnolf hq' (hb ▸ ConLeche.Json.strChars_flatMap cs hp), by omega,
    nmem_succ hiL hnolf (by rw [hq]; decide), ?_, ?_⟩,
    Or.inl ⟨rfl, rfl, by omega, nmem_succ hiL hnobs (by rw [hq]; decide), ?_⟩⟩
  · exact padd x.p i 1
  · rw [hsize, psub]
  · rw [hsize, ofList_toUTF8, hb]

/-! ## UTF-8 sequences -/

omit [XHost] in
theorem u8_eq (b : BitVec 8) : UInt8.ofBitVec b = UInt8.ofNat b.toNat := by
  apply UInt8.toBitVec_inj.mp; simp

omit [XHost] in
theorem nmem_le {L : List (BitVec 8)} {a : BitVec 8} {i j : Nat} (h : a ∉ L.take j) (hij : i ≤ j) :
    a ∉ L.take i :=
  fun hm => h ((List.take_prefix_take_left hij).subset hm)

omit [XHost] in
theorem win2 {L : List (BitVec 8)} {k : Nat} (hk : k + 2 ≤ L.length) :
    bytesU ((L.drop k).take 2) = [UInt8.ofNat (L.getD k 0#8).toNat, UInt8.ofNat (L.getD (k + 1) 0#8).toNat] := by
  rw [take_succ_drop L k 1 (by omega), take_succ_drop L (k + 1) 0 (by omega), List.take_zero]
  simp only [bytesU, List.map_cons, List.map_nil, u8_eq]

omit [XHost] in
theorem win3 {L : List (BitVec 8)} {k : Nat} (hk : k + 3 ≤ L.length) :
    bytesU ((L.drop k).take 3) = [UInt8.ofNat (L.getD k 0#8).toNat, UInt8.ofNat (L.getD (k + 1) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 2) 0#8).toNat] := by
  rw [take_succ_drop L k 2 (by omega), take_succ_drop L (k + 1) 1 (by omega),
    take_succ_drop L (k + 1 + 1) 0 (by omega), List.take_zero]
  simp only [bytesU, List.map_cons, List.map_nil, u8_eq]

omit [XHost] in
theorem win4 {L : List (BitVec 8)} {k : Nat} (hk : k + 4 ≤ L.length) :
    bytesU ((L.drop k).take 4) = [UInt8.ofNat (L.getD k 0#8).toNat, UInt8.ofNat (L.getD (k + 1) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 2) 0#8).toNat, UInt8.ofNat (L.getD (k + 3) 0#8).toNat] := by
  rw [take_succ_drop L k 3 (by omega), take_succ_drop L (k + 1) 2 (by omega),
    take_succ_drop L (k + 1 + 1) 1 (by omega), take_succ_drop L (k + 1 + 1 + 1) 0 (by omega), List.take_zero]
  simp only [bytesU, List.map_cons, List.map_nil, u8_eq]

/-- `n` bytes from `k` on: the UTF-8 of one plain character, every byte from `0x80` on. -/
def Seq (L : List (BitVec 8)) (k n : Nat) : Prop :=
  k + n ≤ L.length ∧ (∃ c, ConLeche.Json.PlainChar c ∧ bytesU ((L.drop k).take n) = String.utf8EncodeChar c) ∧
    ∀ j, j < n → 0x80 ≤ (L.getD (k + j) 0#8).toNat

omit [XHost] in
theorem seq2 {L : List (BitVec 8)} {k : Nat} {b1 : BitVec 8} (hk : k + 2 ≤ L.length)
    (hb1 : L.getD (k + 1) 0#8 = b1) (h0 : 0xC2 ≤ (L.getD k 0#8).toNat) (h0' : (L.getD k 0#8).toNat ≤ 0xDF)
    (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF) : Seq L k 2 := by
  subst hb1
  obtain ⟨c, hc, he⟩ := utf8_2 h0 h0' h1 h1'
  refine ⟨hk, ⟨c, hc, by rw [win2 hk, he]⟩, fun j hj => ?_⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [Nat.add_zero]; omega
  · omega

omit [XHost] in
theorem seq3 {L : List (BitVec 8)} {k : Nat} {b1 b2 : BitVec 8} (hk : k + 3 ≤ L.length)
    (hb1 : L.getD (k + 1) 0#8 = b1) (hb2 : L.getD (k + 2) 0#8 = b2) (h0 : 0xE0 ≤ (L.getD k 0#8).toNat)
    (h0' : (L.getD k 0#8).toNat ≤ 0xEF) (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF)
    (he0 : (L.getD k 0#8).toNat = 0xE0 → 0xA0 ≤ b1.toNat) (hed : (L.getD k 0#8).toNat = 0xED → b1.toNat ≤ 0x9F)
    (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF) : Seq L k 3 := by
  subst hb1 hb2
  obtain ⟨c, hc, he⟩ := utf8_3 h0 h0' h1 h1' he0 hed h2 h2'
  refine ⟨hk, ⟨c, hc, by rw [win3 hk, he]⟩, fun j hj => ?_⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp only [Nat.add_zero]; omega
  · omega
  · omega

omit [XHost] in
theorem seq4 {L : List (BitVec 8)} {k : Nat} {b1 b2 b3 : BitVec 8} (hk : k + 4 ≤ L.length)
    (hb1 : L.getD (k + 1) 0#8 = b1) (hb2 : L.getD (k + 2) 0#8 = b2) (hb3 : L.getD (k + 3) 0#8 = b3)
    (h0 : 0xF0 ≤ (L.getD k 0#8).toNat) (h0' : (L.getD k 0#8).toNat ≤ 0xF4) (h1 : 0x80 ≤ b1.toNat)
    (h1' : b1.toNat ≤ 0xBF) (hf0 : (L.getD k 0#8).toNat = 0xF0 → 0x90 ≤ b1.toNat)
    (hf4 : (L.getD k 0#8).toNat = 0xF4 → b1.toNat ≤ 0x8F) (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF)
    (h3 : 0x80 ≤ b3.toNat) (h3' : b3.toNat ≤ 0xBF) : Seq L k 4 := by
  subst hb1 hb2 hb3
  obtain ⟨c, hc, he⟩ := utf8_4 h0 h0' h1 h1' hf0 hf4 h2 h2' h3 h3'
  refine ⟨hk, ⟨c, hc, by rw [win4 hk, he]⟩, fun j hj => ?_⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · simp only [Nat.add_zero]; omega
  · omega
  · omega
  · omega

omit [XHost] in
theorem nmem_seq {L : List (BitVec 8)} {k n : Nat} {a : BitVec 8} (ha : a.toNat < 0x80) (h : a ∉ L.take k)
    (hs : Seq L k n) : a ∉ L.take (k + n) := by
  obtain ⟨hk, -, hge⟩ := hs
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [← Nat.add_assoc]
    refine nmem_succ (by omega) (ih (by omega) (fun j hj => hge j (by omega))) (fun e => ?_)
    have := hge n (by omega)
    rw [e] at this; omega

omit [XHost] in
theorem fastOk_seq {L : List (BitVec 8)} {k n : Nat} (h : FastOk L k) (hs : Seq L k n) : FastOk L (k + n) := by
  obtain ⟨_, ⟨c, hc, he⟩, _⟩ := hs
  exact h.step hc he

omit [XHost] in
theorem r11z {w : BitVec 64} (h0 : w = 0#64) (h : (BitVec.setWidth 32 w == 0#32) = false) : False := by
  subst h0; exact absurd h (by decide)

omit [XHost] in
theorem r11o {w : BitVec 64} (h1 : w = 1#64) (h : BitVec.setWidth 32 w = 0#32) : False := by
  subst h1; exact absurd h (by decide)

omit [XHost] in
/-- The room test `cmpq $C_STRBUF, %rcx; ja cl_exhausted` (`rcx = r9 + n`) passed. -/
theorem room_ok {a n c : Nat} (hc : c ≤ 2 ^ 28) (ha : a ≤ c) (hn : n ≤ 16)
    (h : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 a + BitVec.ofNat 64 n) = false) : a + n ≤ c := by
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h
  omega

end ConLecheX86.Hand.Prove.F1.PsStrFast
