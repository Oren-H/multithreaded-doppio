import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.Big

/-- `nat_big:` (28 instructions): the two views, the place of the result. -/
def b0 : Program := ⸨prog|
nat_big:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rsi, (%rsp)
  movl %edi, %ebx
  movq %rdx, %rbp
  movq %rsi, %rdi
  callq nat_view
  movq %rax, %r12
  movq %rdx, %r13
  movq %rbp, %rdi
  callq nat_view
  movq %rax, %rbp
  movq %rdx, %rcx
  movq %rax, %rdx
  movq %r12, %rdi
  movq %r13, %rsi
  movq 712(%r14), %r8
  movq 720(%r14), %r9
  movq 72(%r14), %rax
  addq $11, %rax
  andq $-2, %rax
  leaq (%rax,%r9,2), %r10
  cmpq 80(%r14), %r10
  ja nat_big__at_l
  leaq (%r15,%rax,4), %r8⸩

/-- `nat_big__at_l:` (29 instructions): the jump on the operation. -/
def b0l : Program := ⸨prog|
nat_big__at_l:
  movq %r8, %r12
  testl %ebx, %ebx
  je nat_big__add
  cmpl $1, %ebx
  je nat_big__sub
  cmpl $2, %ebx
  je nat_big__mul
  cmpl $3, %ebx
  je nat_big__pow
  cmpl $4, %ebx
  je nat_big__beq
  cmpl $5, %ebx
  je nat_big__ble
  cmpl $6, %ebx
  je nat_big__divmod
  cmpl $7, %ebx
  je nat_big__divmod
  cmpl $8, %ebx
  je nat_big__gcd
  cmpl $9, %ebx
  je nat_big__land
  cmpl $10, %ebx
  je nat_big__lor
  cmpl $11, %ebx
  je nat_big__xor
  cmpl $12, %ebx
  je nat_big__shl
  jmp nat_big__shr⸩

/-- `nat_big__add:` (2 instructions). -/
def b1 : Program := ⸨prog|
nat_big__add:
  callq pilot_nat_add
  jmp nat_big__sized⸩

/-- `nat_big__sub:` (2 instructions). -/
def b2 : Program := ⸨prog|
nat_big__sub:
  callq nat_sub
  jmp nat_big__sized⸩

/-- `nat_big__mul:` (9 instructions). -/
def b3 : Program := ⸨prog|
nat_big__mul:
  movq %rsi, %rax
  imulq %rcx, %rax
  testq %rax, %rax
  je nat_big__mul_go
  leaq -1(%rsi,%rcx), %r10
  cmpq $16777216, %r10
  ja nat_big__reject
  cmpq $1073741824, %rax
  ja nat_big__decline⸩

/-- `nat_big__mul_go:` (2 instructions). -/
def b4 : Program := ⸨prog|
nat_big__mul_go:
  callq nat_mul
  jmp nat_big__sized⸩

/-- `nat_big__land:` (2 instructions). -/
def b5 : Program := ⸨prog|
nat_big__land:
  callq nat_and
  jmp nat_big__fit⸩

/-- `nat_big__lor:` (2 instructions). -/
def b6 : Program := ⸨prog|
nat_big__lor:
  callq nat_or
  jmp nat_big__fit⸩

/-- `nat_big__xor:` (2 instructions). -/
def b7 : Program := ⸨prog|
nat_big__xor:
  callq nat_xor
  jmp nat_big__fit⸩

/-- `nat_big__beq:` (4 instructions). -/
def b8 : Program := ⸨prog|
nat_big__beq:
  callq nat_cmp
  cmpl $1, %eax
  je nat_big__true
  jmp nat_big__false⸩

/-- `nat_big__ble:` (4 instructions). -/
def b9 : Program := ⸨prog|
nat_big__ble:
  callq nat_cmp
  cmpl $1, %eax
  jbe nat_big__true
  jmp nat_big__false⸩

/-- `nat_big__divmod:` (8 instructions). -/
def b10 : Program := ⸨prog|
nat_big__divmod:
  testq %rcx, %rcx
  je nat_big__div0
  cmpq $2, %rcx
  jb nat_big__dm_size
  movq %rsi, %rax
  imulq %rcx, %rax
  cmpq $1073741824, %rax
  ja nat_big__decline⸩

/-- `nat_big__dm_size:` (4 instructions). -/
def b11 : Program := ⸨prog|
nat_big__dm_size:
  movq %rsi, %r12
  testq %rsi, %rsi
  jne nat_big__dm_m
  movl $1, %r12d⸩

/-- `nat_big__dm_m:` (11 instructions). -/
def b12 : Program := ⸨prog|
nat_big__dm_m:
  movq 712(%r14), %r8
  leaq 1(%r12,%rcx), %rax
  cmpq %r9, %rax
  ja nat_big__exhausted
  leaq (%r8,%r12,8), %r9
  callq nat_divmod
  cmpl $6, %ebx
  je nat_big__div_q
  movq 712(%r14), %rdi
  leaq (%rdi,%r12,8), %rdi
  movq %rdx, %rsi
  jmp nat_big__make⸩

/-- `nat_big__div_q:` (3 instructions). -/
def b13 : Program := ⸨prog|
nat_big__div_q:
  movq 712(%r14), %rdi
  movq %rax, %rsi
  jmp nat_big__make⸩

/-- `nat_big__div0:` (4 instructions). -/
def b14 : Program := ⸨prog|
nat_big__div0:
  cmpl $6, %ebx
  je nat_big__zero
  movq (%rsp), %rax
  jmp nat_big__ret⸩

/-- `nat_big__shl:` (8 instructions). -/
def b15 : Program := ⸨prog|
nat_big__shl:
  testq %rsi, %rsi
  je nat_big__zero
  cmpq $2, %rcx
  jae nat_big__reject
  xorl %eax, %eax
  testq %rcx, %rcx
  je nat_big__shl_y
  movq (%rdx), %rax⸩

/-- `nat_big__shl_y:` (13 instructions). -/
def b16 : Program := ⸨prog|
nat_big__shl_y:
  movl $-1, %ecx
  cmpq %rcx, %rax
  ja nat_big__reject
  movq %rax, %rdx
  shrq $3, %rdx
  leaq 1(%rdx,%rsi,8), %rdx
  cmpq $134217728, %rdx
  ja nat_big__reject
  movq %rax, %rdx
  movq %r8, %rcx
  movq %r9, %r8
  callq nat_shl
  jmp nat_big__fit⸩

/-- `nat_big__shr:` (6 instructions). -/
def b17 : Program := ⸨prog|
nat_big__shr:
  cmpq $2, %rcx
  jae nat_big__zero
  xorl %eax, %eax
  testq %rcx, %rcx
  je nat_big__shr_y
  movq (%rdx), %rax⸩

/-- `nat_big__shr_y:` (5 instructions). -/
def b18 : Program := ⸨prog|
nat_big__shr_y:
  movq %rax, %rdx
  movq %r8, %rcx
  movq %r9, %r8
  callq nat_shr
  jmp nat_big__fit⸩

/-- `nat_big__pow:` (6 instructions). -/
def b19 : Program := ⸨prog|
nat_big__pow:
  cmpq $2, %rcx
  jae nat_big__reject
  xorl %eax, %eax
  testq %rcx, %rcx
  je nat_big__pow_y
  movq (%rdx), %rax⸩

/-- `nat_big__pow_y:` (9 instructions). -/
def b20 : Program := ⸨prog|
nat_big__pow_y:
  movl $-1, %ecx
  cmpq %rcx, %rax
  ja nat_big__reject
  testq %rsi, %rsi
  je nat_big__pow_a0
  cmpq $1, %rsi
  jne nat_big__pow_a2
  cmpq $1, (%rdi)
  je nat_big__one⸩

/-- `nat_big__pow_a2:` (12 instructions). -/
def b21 : Program := ⸨prog|
nat_big__pow_a2:
  testq %rax, %rax
  je nat_big__one
  movq %rax, %rcx
  movl $134217728, %eax
  xorl %edx, %edx
  divq %rcx
  leaq (,%rsi,8), %rdx
  cmpq %rax, %rdx
  ja nat_big__reject
  leaq -1(%rsi), %r10
  shlq $6, %r10
  movq -8(%rdi,%rsi,8), %rax⸩

/-- `nat_big__pow_bits:` (16 instructions). -/
def b22 : Program := ⸨prog|
nat_big__pow_bits:
  incq %r10
  shrq %rax
  jne nat_big__pow_bits
  cmpq $1, %rsi
  jne nat_big__pow_gen
  movq (%rdi), %rax
  leaq -1(%rax), %rdx
  testq %rdx, %rax
  jne nat_big__pow_gen
  decq %r10
  leaq -1(%rcx), %rdx
  imulq %r10, %rdx
  movq %r8, %rcx
  movq %r9, %r8
  callq nat_shl
  jmp nat_big__fit⸩

/-- `nat_big__pow_gen:` (10 instructions). -/
def b22g : Program := ⸨prog|
nat_big__pow_gen:
  imulq %rcx, %r10
  cmpq $4194304, %r10
  ja nat_big__decline
  movq %rcx, %rdx
  movq 712(%r14), %rcx
  movq %r9, %r8
  callq nat_pow_limbs
  movq %rax, %rdi
  movq %rdx, %rsi
  jmp nat_big__make⸩

/-- `nat_big__pow_a0:` (3 instructions). -/
def b23 : Program := ⸨prog|
nat_big__pow_a0:
  testq %rax, %rax
  je nat_big__one
  jmp nat_big__zero⸩

/-- `nat_big__gcd:` (9 instructions). -/
def b24 : Program := ⸨prog|
nat_big__gcd:
  movq %rsi, %rax
  imulq %rcx, %rax
  cmpq $16777216, %rax
  ja nat_big__decline
  movq 712(%r14), %r8
  callq nat_gcd_limbs
  movq %rax, %rdi
  movq %rdx, %rsi
  jmp nat_big__make⸩

/-- `nat_big__sized:` (5 instructions). -/
def b25 : Program := ⸨prog|
nat_big__sized:
  cmpq $-1, %rax
  je nat_big__exhausted
  cmpq $16777216, %rax
  ja nat_big__reject
  jmp nat_big__make_l⸩

/-- `nat_big__fit:` (2 instructions). -/
def b26 : Program := ⸨prog|
nat_big__fit:
  cmpq $-1, %rax
  je nat_big__exhausted⸩

/-- `nat_big__make_l:` (2 instructions). -/
def b27 : Program := ⸨prog|
nat_big__make_l:
  movq %r12, %rdi
  movq %rax, %rsi⸩

/-- `nat_big__make:` (2 instructions). -/
def b28 : Program := ⸨prog|
nat_big__make:
  callq nat_make
  jmp nat_big__ret⸩

/-- `nat_big__one:` (3 instructions). -/
def b29 : Program := ⸨prog|
nat_big__one:
  movl $1, %edi
  callq st_mk_natlit
  jmp nat_big__ret⸩

/-- `nat_big__zero:` (3 instructions). -/
def b30 : Program := ⸨prog|
nat_big__zero:
  xorl %edi, %edi
  callq st_mk_natlit
  jmp nat_big__ret⸩

/-- `nat_big__true:` (2 instructions). -/
def b31 : Program := ⸨prog|
nat_big__true:
  movq 728(%r14), %rax
  jmp nat_big__ret⸩

/-- `nat_big__false:` (1 instructions). -/
def b32 : Program := ⸨prog|
nat_big__false:
  movq 736(%r14), %rax⸩

/-- `nat_big__ret:` (6 instructions). -/
def b33 : Program := ⸨prog|
nat_big__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `nat_big__reject:` (1 instructions). -/
def b34 : Program := ⸨prog|
nat_big__reject:
  jmp cl_reject⸩

/-- `nat_big__decline:` (1 instructions). -/
def b35 : Program := ⸨prog|
nat_big__decline:
  jmp cl_decline⸩

/-- `nat_big__exhausted:` (1 instructions). -/
def b36 : Program := ⸨prog|
nat_big__exhausted:
  jmp cl_exhausted⸩

def code : Program := b0 ++ b0l ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b22g ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36

end ConLecheX86.F2.Prove.Nat.Big
