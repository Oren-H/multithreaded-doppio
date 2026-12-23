import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.PsStrSpec
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.F1Leaf2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F1.PsStr

open ConLecheX86.Prove.F1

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
  movzbl (%r8,%rax), %ecx
  testl %ecx, %ecx
  je ps_str__fnext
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
  jne cl_exhausted
  movq 1616(%r14), %r10
  xorl %r9d, %r9d
  movl $1, %r11d
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $268435456, %rcx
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
  cmpq $268435456, %r9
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
  jne cl_exhausted⸩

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
  jne cl_exhausted⸩

def b10 : Program := ⸨prog|
ps_str__estore:
  cmpq $268435456, %r9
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
  ja cl_exhausted
  movzbl 3(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_exhausted
  shll $4, %eax
  orl %ecx, %eax
  movzbl 4(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_exhausted
  shll $4, %eax
  orl %ecx, %eax
  movzbl 5(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_exhausted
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
  ja cl_exhausted
  movzbl 9(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_exhausted
  shll $4, %edi
  orl %ecx, %edi
  movzbl 10(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_exhausted
  shll $4, %edi
  orl %ecx, %edi
  movzbl 11(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_exhausted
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
  cmpq $268435456, %rcx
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
  cmpq $268435456, %r9
  jae cl_exhausted
  movb %al, (%r10,%r9)
  addq $1, %r9
  jmp ps_str__copy⸩

def b13 : Program := ⸨prog|
ps_str__ub2:
  cmpl $2048, %eax
  jae ps_str__ub3
  leaq 2(%r9), %rcx
  cmpq $268435456, %rcx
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
  cmpq $268435456, %rcx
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
  cmpq $268435456, %rcx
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
  je cl_exhausted
  cmpl $2, %ecx
  jne ps_str__bnext
  cmpb $32, 1(%rdx)
  jb cl_exhausted
  addq $1, %rdx⸩

def b28 : Program := ⸨prog|
ps_str__bnext:
  addq $1, %rdx
  jmp ps_str__bad⸩

def code : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++
    b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++
    b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28

set_option maxRecDepth 8192 in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F1Leaf2.fn.ps_str := by rfl

/-- The ghost values of a call: the cursor and the bytes from it on, the slot and its two old words, `S`, the
base of STRBUF and its bytes. -/
structure StrArgs where
  p : BitVec 64
  L : List (BitVec 8)
  sl : BitVec 64
  w0 : BitVec 64
  w1 : BitVec 64
  S : BitVec 64
  base : BitVec 64
  buf : List (BitVec 8)

/-- What a return gives in the registers: con-leche's `parseStringRest` of the line reads the string `str` and
leaves the line after `n` bytes (no LF among them), `rdx = p + n`, `rax` the UTF-8 size of `str`. -/
def StrOut (x : StrArgs) (rax rdx : BitVec 64) (n : Nat) (str : String) : Prop :=
  ConLeche.Json.parseStringRest (line x.L) = some (str, (line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 str.utf8ByteSize

def StrWhere (x : StrArgs) (n : Nat) (str : String) (ptr : BitVec 64) (buf' : List (BitVec 8)) : Prop :=
  (ptr = x.p ∧ buf' = x.buf ∧ n = str.utf8ByteSize + 1 ∧ 0x5C#8 ∉ x.L.take n ∧
    bytesU (x.L.take str.utf8ByteSize) = str.toUTF8.toList) ∨
  (ptr = x.base ∧ buf'.length = 2 ^ 28 ∧ bytesU (buf'.take str.utf8ByteSize) = str.toUTF8.toList ∧
    buf'.drop str.utf8ByteSize = x.buf.drop str.utf8ByteSize)

/-- The pure fact of a return: the string read and where its bytes are. -/
def StrRes (x : StrArgs) (rax rdx ptr : BitVec 64) (buf' : List (BitVec 8)) : Prop :=
  ∃ n str, StrOut x rax rdx n str ∧ StrWhere x n str ptr buf'

variable [XHost]

/-- The address of the table `ps_str__cls` (a label of the text's `.rodata`), as `leaq ps_str__cls(%rip)`
computes it. -/
abbrev clsAddr : BitVec 64 := (Kraken.Labels.label! "ps_str__cls").toBitVec

def psStrC : Contract StrArgs where
  pre x _ := (x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
    (x.sl ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec = x.sl ∧ t.regs.r14.toBitVec = x.S ∧
    LineInv x.L ∧ x.buf.length = 2 ^ 28
  post x _ s := ∃∗ ptr : BitVec 64, ∃∗ buf' : List (BitVec 8),
    ⌜StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      (x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))
  res x _ s := ∃ n str, StrOut x s.regs.rax.toBitVec s.regs.rdx.toBitVec n str
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK clsAddr 512 ∧ X86WP.RdOK (x.S + 1616#64) 8 ∧
    X86WP.WrOK x.sl 16 ∧ X86WP.WrOK x.base (2 ^ 28)

end ConLecheX86.Prove.F1.PsStr
