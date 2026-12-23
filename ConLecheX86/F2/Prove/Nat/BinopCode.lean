import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.Binop

/-- `nat_binop:` (34 instructions). -/
def b0 : Program := ⸨prog|
nat_binop:
  cmpl $4, %edi
  je nat_binop__beq
  movq (%r15,%rsi,4), %rax
  orq (%r15,%rdx,4), %rax
  testl $2048, %eax
  jne nat_binop__big
  movq %rdx, %r8
  movq 8(%r15,%rsi,4), %rax
  movq 8(%r15,%rdx,4), %rcx
  cmpl $1, %edi
  je nat_binop__sub
  testl %edi, %edi
  je nat_binop__add
  cmpl $2, %edi
  je nat_binop__mul
  cmpl $5, %edi
  je nat_binop__ble
  cmpl $6, %edi
  je nat_binop__div
  cmpl $7, %edi
  je nat_binop__mod
  cmpl $9, %edi
  je nat_binop__land
  cmpl $10, %edi
  je nat_binop__lor
  cmpl $11, %edi
  je nat_binop__xor
  cmpl $12, %edi
  je nat_binop__shl
  cmpl $13, %edi
  je nat_binop__shr
  cmpl $8, %edi
  je nat_binop__gcd
  jmp nat_binop__pow⸩

/-- `nat_binop__add:` (3 instructions). -/
def b1 : Program := ⸨prog|
nat_binop__add:
  addq %rcx, %rax
  jae nat_binop__mk
  jmp nat_binop__big2⸩

/-- `nat_binop__sub:` (4 instructions). -/
def b2 : Program := ⸨prog|
nat_binop__sub:
  cmpq %rcx, %rax
  jb nat_binop__zero
  subq %rcx, %rax
  jmp nat_binop__mk⸩

/-- `nat_binop__mul:` (4 instructions). -/
def b3 : Program := ⸨prog|
nat_binop__mul:
  mulq %rcx
  testq %rdx, %rdx
  je nat_binop__mk
  jmp nat_binop__big2⸩

/-- `nat_binop__ble:` (3 instructions). -/
def b4 : Program := ⸨prog|
nat_binop__ble:
  cmpq %rcx, %rax
  jbe nat_binop__true
  jmp nat_binop__false⸩

/-- `nat_binop__div:` (5 instructions). -/
def b5 : Program := ⸨prog|
nat_binop__div:
  testq %rcx, %rcx
  je nat_binop__zero
  xorl %edx, %edx
  divq %rcx
  jmp nat_binop__mk⸩

/-- `nat_binop__mod:` (6 instructions). -/
def b6 : Program := ⸨prog|
nat_binop__mod:
  testq %rcx, %rcx
  je nat_binop__h1
  xorl %edx, %edx
  divq %rcx
  movq %rdx, %rax
  jmp nat_binop__mk⸩

/-- `nat_binop__land:` (2 instructions). -/
def b7 : Program := ⸨prog|
nat_binop__land:
  andq %rcx, %rax
  jmp nat_binop__mk⸩

/-- `nat_binop__lor:` (2 instructions). -/
def b8 : Program := ⸨prog|
nat_binop__lor:
  orq %rcx, %rax
  jmp nat_binop__mk⸩

/-- `nat_binop__xor:` (2 instructions). -/
def b9 : Program := ⸨prog|
nat_binop__xor:
  xorq %rcx, %rax
  jmp nat_binop__mk⸩

/-- `nat_binop__shl:` (19 instructions). -/
def b10 : Program := ⸨prog|
nat_binop__shl:
  testq %rax, %rax
  je nat_binop__h1
  movl $-1, %edx
  cmpq %rdx, %rcx
  ja nat_binop__reject
  movq %rcx, %rdx
  shrq $3, %rdx
  cmpq $134217719, %rdx
  ja nat_binop__reject
  cmpq $63, %rcx
  ja nat_binop__big2
  movq %rax, %rdx
  shlq %cl, %rdx
  movq %rdx, %r9
  shrq %cl, %r9
  cmpq %rax, %r9
  jne nat_binop__big2
  movq %rdx, %rax
  jmp nat_binop__mk⸩

/-- `nat_binop__shr:` (4 instructions). -/
def b11 : Program := ⸨prog|
nat_binop__shr:
  cmpq $63, %rcx
  ja nat_binop__zero
  shrq %cl, %rax
  jmp nat_binop__mk⸩

/-- `nat_binop__gcd:` (9 instructions). -/
def b12 : Program := ⸨prog|
nat_binop__gcd:
  testq %rax, %rax
  je nat_binop__gcd_done
  movq %rax, %r9
  movq %rcx, %rax
  xorl %edx, %edx
  divq %r9
  movq %r9, %rcx
  movq %rdx, %rax
  jmp nat_binop__gcd⸩

/-- `nat_binop__gcd_done:` (2 instructions). -/
def b13 : Program := ⸨prog|
nat_binop__gcd_done:
  movq %rcx, %rax
  jmp nat_binop__mk⸩

/-- `nat_binop__pow:` (14 instructions). -/
def b14 : Program := ⸨prog|
nat_binop__pow:
  movl $-1, %edx
  cmpq %rdx, %rcx
  ja nat_binop__reject
  cmpq $1, %rax
  jbe nat_binop__pow_base01
  testq %rcx, %rcx
  je nat_binop__one
  movq %rax, %r9
  movl $134217728, %eax
  xorl %edx, %edx
  divq %rcx
  cmpq $8, %rax
  jb nat_binop__reject
  movl $1, %r10d⸩

/-- `nat_binop__pow_loop:` (7 instructions). -/
def b15 : Program := ⸨prog|
nat_binop__pow_loop:
  testl $1, %ecx
  je nat_binop__pow_sq
  movq %r10, %rax
  mulq %r9
  testq %rdx, %rdx
  jne nat_binop__big2
  movq %rax, %r10⸩

/-- `nat_binop__pow_sq:` (9 instructions). -/
def b16 : Program := ⸨prog|
nat_binop__pow_sq:
  shrq %rcx
  testq %rcx, %rcx
  je nat_binop__pow_done
  movq %r9, %rax
  mulq %r9
  testq %rdx, %rdx
  jne nat_binop__big2
  movq %rax, %r9
  jmp nat_binop__pow_loop⸩

/-- `nat_binop__pow_done:` (2 instructions). -/
def b17 : Program := ⸨prog|
nat_binop__pow_done:
  movq %r10, %rax
  jmp nat_binop__mk⸩

/-- `nat_binop__pow_base01:` (5 instructions). -/
def b18 : Program := ⸨prog|
nat_binop__pow_base01:
  testq %rax, %rax
  jne nat_binop__one
  testq %rcx, %rcx
  je nat_binop__one
  jmp nat_binop__zero⸩

/-- `nat_binop__one:` (2 instructions). -/
def b19 : Program := ⸨prog|
nat_binop__one:
  movl $1, %eax
  jmp nat_binop__mk⸩

/-- `nat_binop__zero:` (1 instructions). -/
def b20 : Program := ⸨prog|
nat_binop__zero:
  xorl %eax, %eax⸩

/-- `nat_binop__mk:` (5 instructions). -/
def b21 : Program := ⸨prog|
nat_binop__mk:
  subq $8, %rsp
  movq %rax, %rdi
  callq st_mk_natlit
  addq $8, %rsp
  retq⸩

/-- `nat_binop__h1:` (2 instructions). -/
def b22 : Program := ⸨prog|
nat_binop__h1:
  movq %rsi, %rax
  retq⸩

/-- `nat_binop__beq:` (2 instructions). -/
def b23 : Program := ⸨prog|
nat_binop__beq:
  cmpq %rdx, %rsi
  jne nat_binop__false⸩

/-- `nat_binop__true:` (2 instructions). -/
def b24 : Program := ⸨prog|
nat_binop__true:
  movq 728(%r14), %rax
  retq⸩

/-- `nat_binop__false:` (2 instructions). -/
def b25 : Program := ⸨prog|
nat_binop__false:
  movq 736(%r14), %rax
  retq⸩

/-- `nat_binop__reject:` (1 instructions). -/
def b26 : Program := ⸨prog|
nat_binop__reject:
  jmp cl_reject⸩

/-- `nat_binop__big2:` (1 instructions). -/
def b27 : Program := ⸨prog|
nat_binop__big2:
  movq %r8, %rdx⸩

/-- `nat_binop__big:` (4 instructions). -/
def b28 : Program := ⸨prog|
nat_binop__big:
  subq $8, %rsp
  callq nat_big
  addq $8, %rsp
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.nat_binop := by rfl

end ConLecheX86.F2.Prove.Nat.Binop
