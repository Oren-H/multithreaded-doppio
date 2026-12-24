import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.IsPropType
open_if_ns ConLecheX86.Prove.F7.IsPropType ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `is_prop_type:` (19 instructions). -/
def b0 : Program := ⸨prog|
is_prop_type:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  movq %rsi, %rbx
  movq %rsi, %rdx
  movl $1, %esi
  callq infer
  movl %eax, %edi
  movq %rbx, %rsi
  callq whnf
  cmpb $3, 0(%r15,%rax,4)
  jne is_prop_type__false
  movl 8(%r15,%rax,4), %edi
  movl 8456(%r14), %esi
  callq lvl_equiv
  cmpl $2, %eax
  je cl_decline
  popq %rbx
  retq⸩

/-- `is_prop_type__false:` (3 instructions). -/
def b1 : Program := ⸨prog|
is_prop_type__false:
  xorl %eax, %eax
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1

end ConLecheX86.F2.Prove.F7.IsPropType

namespace ConLecheX86.F2.Prove.F7.FormerSortLoop
open_if_ns ConLecheX86.Prove.F7.FormerSortLoop ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `former_sort_loop:` (8 instructions). -/
def b0 : Program := ⸨prog|
former_sort_loop:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movq %rsi, %rbp
  movq %rdx, %r12⸩

/-- `former_sort_loop__loop:` (10 instructions). -/
def b1 : Program := ⸨prog|
former_sort_loop__loop:
  movl %ebx, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  testq %rbp, %rbp
  jne former_sort_loop__pi
  cmpl $3, %ecx
  jne former_sort_loop__none
  movl 8(%r15,%rax,4), %eax
  jmp former_sort_loop__out⸩

/-- `former_sort_loop__pi:` (15 instructions). -/
def b2 : Program := ⸨prog|
former_sort_loop__pi:
  cmpl $7, %ecx
  jne former_sort_loop__none
  movl 8(%r15,%rax,4), %ebx
  movl 4(%r15,%rax,4), %esi
  movq %r12, %rdi
  xorl %edx, %edx
  callq ctx_open
  movl %ebx, %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  addq $1, %r12
  subq $1, %rbp
  jmp former_sort_loop__loop⸩

/-- `former_sort_loop__none:` (1 instructions). -/
def b3 : Program := ⸨prog|
former_sort_loop__none:
  xorl %eax, %eax⸩

/-- `former_sort_loop__out:` (4 instructions). -/
def b4 : Program := ⸨prog|
former_sort_loop__out:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.F2.Prove.F7.FormerSortLoop

namespace ConLecheX86.F2.Prove.F7.FormerNeverZero
open_if_ns ConLecheX86.Prove.F7.FormerNeverZero ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `former_never_zero:` (13 instructions). -/
def b0 : Program := ⸨prog|
former_never_zero:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %r8, 0(%rsp)
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rcx, %r13
  movl 16(%rbx), %eax⸩

/-- `former_never_zero__res:` (5 instructions). -/
def b1 : Program := ⸨prog|
former_never_zero__res:
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne former_never_zero__resend
  movl 8(%r15,%rax,4), %eax
  jmp former_never_zero__res⸩

/-- `former_never_zero__resend:` (9 instructions). -/
def b2 : Program := ⸨prog|
former_never_zero__resend:
  movl 12(%rbx), %edi
  leaq (%rbp,%rdi,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  movq %r12, %rsi
  movq %r13, %rdx
  cmpq %r8, %rdx
  jbe former_never_zero__nok
  movq %r8, %rdx⸩

/-- `former_never_zero__nok:` (7 instructions). -/
def b3 : Program := ⸨prog|
former_never_zero__nok:
  cmpl $3, %ecx
  jne former_never_zero__walk
  movl 8(%r15,%rax,4), %ecx
  callq lvl_subst
  movl %eax, %edi
  callq lvl_zeroness
  jmp former_never_zero__answer⸩

/-- `former_never_zero__walk:` (12 instructions). -/
def b4 : Program := ⸨prog|
former_never_zero__walk:
  movl 16(%rbx), %ecx
  callq inst_lparams
  movl %eax, %edi
  movl 24(%rbx), %esi
  movl 28(%rbx), %eax
  addq %rax, %rsi
  movq 0(%rsp), %rdx
  callq former_sort_loop
  testl %eax, %eax
  je former_never_zero__no
  movl %eax, %edi
  callq lvl_zeroness⸩

/-- `former_never_zero__answer:` (4 instructions). -/
def b5 : Program := ⸨prog|
former_never_zero__answer:
  testl %eax, %eax
  jne former_never_zero__no
  movl $1, %eax
  jmp former_never_zero__out⸩

/-- `former_never_zero__no:` (1 instructions). -/
def b6 : Program := ⸨prog|
former_never_zero__no:
  xorl %eax, %eax⸩

/-- `former_never_zero__out:` (6 instructions). -/
def b7 : Program := ⸨prog|
former_never_zero__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

end ConLecheX86.F2.Prove.F7.FormerNeverZero

namespace ConLecheX86.F2.Prove.F7.UnitLikeLoop
open_if_ns ConLecheX86.Prove.F7.UnitLikeLoop ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `unit_like_loop:` (15 instructions). -/
def b0 : Program := ⸨prog|
unit_like_loop:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movq %rsi, %rbp
  movq %rbx, 0(%rsp)
  movq %rbx, %rdi
  movq %rbx, %rsi
  cmpl $0, 68(%r14)
  je cl_exhausted
  callq pm_get
  testl %eax, %eax
  jne unit_like_loop__kept⸩

/-- `unit_like_loop__loop:` (20 instructions). -/
def b1 : Program := ⸨prog|
unit_like_loop__loop:
  subq $1, 64(%r14)
  jb cl_exhausted
  movl %ebx, %edi
  movq %rbp, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne unit_like_loop__struct
  movl 8(%r15,%rax,4), %ebx
  movl 4(%r15,%rax,4), %esi
  movq %rbp, %rdi
  xorl %edx, %edx
  callq ctx_open
  movl %ebx, %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  addq $1, %rbp
  jmp unit_like_loop__loop⸩

/-- `unit_like_loop__struct:` (10 instructions). -/
def b2 : Program := ⸨prog|
unit_like_loop__struct:
  movl %eax, %edi
  movq %rbp, %rsi
  callq unit_like_struct
  movl %eax, %ebx
  movq 0(%rsp), %rdi
  movq %rdi, %rsi
  movl %eax, %edx
  callq pm_put
  movl %ebx, %eax
  jmp unit_like_loop__out⸩

/-- `unit_like_loop__kept:` (1 instructions). -/
def b2a : Program := ⸨prog|
unit_like_loop__kept:
  subl $1, %eax⸩

/-- `unit_like_loop__out:` (4 instructions). -/
def b2b : Program := ⸨prog|
unit_like_loop__out:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b2a ++ b2b

end ConLecheX86.F2.Prove.F7.UnitLikeLoop

namespace ConLecheX86.F2.Prove.F7.UnitLikeStruct
open_if_ns ConLecheX86.Prove.F7.UnitLikeStruct ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `unit_like_struct:` (46 instructions). -/
def b0 : Program := ⸨prog|
unit_like_struct:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movq %rsi, %rbp
  callq spine_len
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $4, %ecx
  jne unit_like_struct__false
  movq %rax, %r12
  movl 12(%r15,%rdx,4), %r13d
  movl 8(%r15,%rdx,4), %edi
  callq env_find_table
  testq %rax, %rax
  je unit_like_struct__false
  testl $65536, 0(%rdx)
  je unit_like_struct__false
  movl 12(%rdx), %esi
  movl (%rcx,%rsi,8), %esi
  cmpq 8(%r15,%r13,4), %rsi
  jne unit_like_struct__false
  movl 8(%rax), %esi
  cmpq %rsi, %r12
  jne unit_like_struct__false
  movl 4(%rax), %ecx
  movq %rcx, 0(%rsp)
  movl 0(%rax), %edi
  callq env_find
  testq %rax, %rax
  je unit_like_struct__false
  cmpb $5, 0(%rax)
  jne unit_like_struct__false
  movl 16(%rax), %ecx
  movl %edi, %r11d
  movl 12(%rax), %edi
  leaq (%rdx,%rdi,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  leaq 16(%r15,%r13,4), %rsi
  movq 8(%r15,%r13,4), %rdx
  cmpq %r8, %rdx
  jbe unit_like_struct__nok
  movq %r8, %rdx⸩

/-- `unit_like_struct__peel:` (8 instructions). -/
def b2 : Program := ⸨prog|
unit_like_struct__peel:
  testq %rcx, %rcx
  je unit_like_struct__peeled
  movzbl 0(%r15,%rax,4), %edx
  cmpl $7, %edx
  jne unit_like_struct__false
  movl 8(%r15,%rax,4), %eax
  subq $1, %rcx
  jmp unit_like_struct__peel⸩

/-- `unit_like_struct__peeled:` (23 instructions). -/
def b3 : Program := ⸨prog|
unit_like_struct__peeled:
  movl %eax, %r13d
  leaq 15(,%r12,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movl %ebx, %edi
  movq %rsp, %rsi
  movq %r12, %rdx
  callq spine_fill
  movl %r13d, %edi
  leaq (%rsp,%r12,4), %rsi
  movq %r12, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  leaq 15(,%r12,4), %rcx
  andq $-16, %rcx
  addq %rcx, %rsp
  movl %eax, %ebx
  movq 0(%rsp), %r12⸩

/-- `unit_like_struct__fields:` (16 instructions). -/
def b4 : Program := ⸨prog|
unit_like_struct__fields:
  testq %r12, %r12
  je unit_like_struct__true
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $7, %ecx
  jne unit_like_struct__false
  movl 4(%r15,%rbx,4), %r13d
  movl %r13d, %edi
  movq %rbp, %rsi
  callq is_prop_type
  testl %eax, %eax
  jne unit_like_struct__open
  movl %r13d, %edi
  movq %rbp, %rsi
  callq unit_like_loop
  testl %eax, %eax
  je unit_like_struct__false⸩

/-- `unit_like_struct__open:` (12 instructions). -/
def b5 : Program := ⸨prog|
unit_like_struct__open:
  movq %rbp, %rdi
  movl %r13d, %esi
  xorl %edx, %edx
  callq ctx_open
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  addq $1, %rbp
  subq $1, %r12
  jmp unit_like_struct__fields⸩

/-- `unit_like_struct__true:` (2 instructions). -/
def b6 : Program := ⸨prog|
unit_like_struct__true:
  movl $1, %eax
  jmp unit_like_struct__out⸩

/-- `unit_like_struct__false:` (1 instructions). -/
def b7 : Program := ⸨prog|
unit_like_struct__false:
  xorl %eax, %eax⸩

/-- `unit_like_struct__out:` (6 instructions). -/
def b8 : Program := ⸨prog|
unit_like_struct__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

end ConLecheX86.F2.Prove.F7.UnitLikeStruct

namespace ConLecheX86.F2.Prove.F7.StructUnitCert
open_if_ns ConLecheX86.Prove.F7.StructUnitCert ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `struct_unit_cert:` (19 instructions). -/
def b0 : Program := ⸨prog|
struct_unit_cert:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movl %esi, %ebp
  movq %rdx, %r12
  movl %ebx, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne struct_unit_cert__ul
  movl %ebx, %edx⸩

/-- `struct_unit_cert__hda:` (5 instructions). -/
def b1 : Program := ⸨prog|
struct_unit_cert__hda:
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $5, %ecx
  jne struct_unit_cert__hda_end
  movl 4(%r15,%rdx,4), %edx
  jmp struct_unit_cert__hda⸩

/-- `struct_unit_cert__hda_end:` (6 instructions). -/
def b2 : Program := ⸨prog|
struct_unit_cert__hda_end:
  cmpl $6, %ecx
  je struct_unit_cert__false
  cmpl $8, %ecx
  je struct_unit_cert__false
  cmpl $1, %ecx
  je struct_unit_cert__false⸩

/-- `struct_unit_cert__ul:` (17 instructions). -/
def b3 : Program := ⸨prog|
struct_unit_cert__ul:
  movl %eax, %ebx
  movl %eax, %edi
  movq %r12, %rsi
  callq unit_like_loop
  testl %eax, %eax
  je struct_unit_cert__false
  movl %ebp, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne struct_unit_cert__eq
  movl %ebp, %edx⸩

/-- `struct_unit_cert__hdb:` (5 instructions). -/
def b4 : Program := ⸨prog|
struct_unit_cert__hdb:
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $5, %ecx
  jne struct_unit_cert__hdb_end
  movl 4(%r15,%rdx,4), %edx
  jmp struct_unit_cert__hdb⸩

/-- `struct_unit_cert__hdb_end:` (6 instructions). -/
def b5 : Program := ⸨prog|
struct_unit_cert__hdb_end:
  cmpl $6, %ecx
  je struct_unit_cert__false
  cmpl $8, %ecx
  je struct_unit_cert__false
  cmpl $1, %ecx
  je struct_unit_cert__false⸩

/-- `struct_unit_cert__eq:` (5 instructions). -/
def b6 : Program := ⸨prog|
struct_unit_cert__eq:
  movl %ebx, %edi
  movl %eax, %esi
  movq %r12, %rdx
  callq defeq
  jmp struct_unit_cert__out⸩

/-- `struct_unit_cert__false:` (1 instructions). -/
def b7 : Program := ⸨prog|
struct_unit_cert__false:
  xorl %eax, %eax⸩

/-- `struct_unit_cert__out:` (4 instructions). -/
def b8 : Program := ⸨prog|
struct_unit_cert__out:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

end ConLecheX86.F2.Prove.F7.StructUnitCert

namespace ConLecheX86.F2.Prove.F7.MajorIsProof
open_if_ns ConLecheX86.Prove.F7.MajorIsProof ConLecheX86.Prove.F7 ConLecheX86.Prove

end ConLecheX86.F2.Prove.F7.MajorIsProof

namespace ConLecheX86.F2.Prove.F7.PropPw
open_if_ns ConLecheX86.Prove.F7.PropPw ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `prop_pw:` (0 instructions). -/
def b0 : Program := ⸨prog|
prop_pw:
  ⸩

/-- `prop_pw__walk:` (2 instructions). -/
def b1 : Program := ⸨prog|
prop_pw__walk:
  cmpb $5, 0(%r15,%rdi,4)
  jne prop_pw__head⸩

/-- `prop_pw__app:` (3 instructions). -/
def b2 : Program := ⸨prog|
prop_pw__app:
  movl 4(%r15,%rdi,4), %edi
  cmpb $5, 0(%r15,%rdi,4)
  je prop_pw__app⸩

/-- `prop_pw__head:` (13 instructions). -/
def b3 : Program := ⸨prog|
prop_pw__head:
  cmpb $4, 0(%r15,%rdi,4)
  je prop_pw__const
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $2, %eax
  je prop_pw__fvar
  cmpl $6, %eax
  je prop_pw__lam
  cmpl $1, %eax
  je prop_pw__ret0
  cmpl $8, %eax
  je prop_pw__let
  cmpl $11, %eax
  je prop_pw__proj⸩

/-- `prop_pw__ret1:` (2 instructions). -/
def b4 : Program := ⸨prog|
prop_pw__ret1:
  movl $1, %eax
  retq⸩

/-- `prop_pw__lam:` (2 instructions). -/
def b5 : Program := ⸨prog|
prop_pw__lam:
  movl 8(%r15,%rdi,4), %edi
  jmp prop_pw__walk⸩

/-- `prop_pw__let:` (2 instructions). -/
def b6 : Program := ⸨prog|
prop_pw__let:
  movl 24(%r15,%rdi,4), %edi
  jmp prop_pw__walk⸩

/-- `prop_pw__fvar:` (3 instructions). -/
def b7 : Program := ⸨prog|
prop_pw__fvar:
  movl 12(%r15,%rdi,4), %edi
  xorl %r8d, %r8d
  jmp prop_pw__tsp⸩

/-- `prop_pw__proj:` (13 instructions). -/
def b8 : Program := ⸨prog|
prop_pw__proj:
  pushq %rdi
  movl 8(%r15,%rdi,4), %edi
  callq env_find_table
  popq %rdi
  testq %rax, %rax
  je prop_pw__ret0
  movl 4(%rax), %ecx
  movq 24(%r15,%rdi,4), %rdx
  cmpq %rcx, %rdx
  jae prop_pw__ret0
  movl 16(%rax,%rdx,4), %edi
  movabsq $4294967296, %r8
  jmp prop_pw__tsp⸩

/-- `prop_pw__const_slow:` (6 instructions). -/
def b9 : Program := ⸨prog|
prop_pw__const_slow:
  pushq %rdi
  movl %ecx, %edi
  callq env_find
  popq %rdi
  testq %rax, %rax
  jne prop_pw__const_found⸩

/-- `prop_pw__ret0:` (2 instructions). -/
def b10 : Program := ⸨prog|
prop_pw__ret0:
  xorl %eax, %eax
  retq⸩

/-- `prop_pw__const:` (5 instructions). -/
def b11 : Program := ⸨prog|
prop_pw__const:
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  shrq $40, %rax
  andq $-8, %rax
  movq 1576(%r14), %rcx⸩

/-- `prop_pw__pwm_probe:` (8 instructions). -/
def b12 : Program := ⸨prog|
prop_pw__pwm_probe:
  movq (%rcx,%rax), %rdx
  testq %rdx, %rdx
  je prop_pw__pwm_miss
  cmpl %edi, %edx
  je prop_pw__pwm_hit
  addq $8, %rax
  andq $16777208, %rax
  jmp prop_pw__pwm_probe⸩

/-- `prop_pw__pwm_hit:` (3 instructions). -/
def b13 : Program := ⸨prog|
prop_pw__pwm_hit:
  shrq $32, %rdx
  movl %edx, %eax
  retq⸩

/-- `prop_pw__pwm_miss:` (6 instructions). -/
def b14 : Program := ⸨prog|
prop_pw__pwm_miss:
  movl 8(%r15,%rdi,4), %ecx
  movl 16(%r15,%rcx,4), %eax
  testl %eax, %eax
  je prop_pw__const_slow
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `prop_pw__const_found:` (7 instructions). -/
def b15 : Program := ⸨prog|
prop_pw__const_found:
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rdi,4), %esi
  movl %edi, %r8d
  cmpq 8(%r15,%rsi,4), %rcx
  jne prop_pw__r0
  movl 16(%rax), %edi⸩

/-- `prop_pw__tsp:` (4 instructions). -/
def b16 : Program := ⸨prog|
prop_pw__tsp:
  movl %edi, %esi
  xorl %r11d, %r11d
  cmpb $7, 0(%r15,%rdi,4)
  jne prop_pw__tsp_npi⸩

/-- `prop_pw__tsp_pi:` (8 instructions). -/
def b17 : Program := ⸨prog|
prop_pw__tsp_pi:
  movl 8(%r15,%rdi,4), %edi
  cmpb $7, 0(%r15,%rdi,4)
  jne prop_pw__tsp_pio
  movl 8(%r15,%rdi,4), %edi
  addq $2, %r11
  cmpb $7, 0(%r15,%rdi,4)
  je prop_pw__tsp_pi
  jmp prop_pw__tsp_npi⸩

/-- `prop_pw__tsp_pio:` (1 instructions). -/
def b18 : Program := ⸨prog|
prop_pw__tsp_pio:
  addq $1, %r11⸩

/-- `prop_pw__tsp_npi:` (6 instructions). -/
def b19 : Program := ⸨prog|
prop_pw__tsp_npi:
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $3, %eax
  je prop_pw__r1
  xorl %r10d, %r10d
  cmpl $5, %eax
  jne prop_pw__htp⸩

/-- `prop_pw__tsp_app:` (5 instructions). -/
def b20 : Program := ⸨prog|
prop_pw__tsp_app:
  movl 4(%r15,%rdi,4), %edi
  addq $1, %r10
  cmpb $5, 0(%r15,%rdi,4)
  je prop_pw__tsp_app
  movzbl 0(%r15,%rdi,4), %eax⸩

/-- `prop_pw__htp:` (9 instructions). -/
def b21 : Program := ⸨prog|
prop_pw__htp:
  cmpl $4, %eax
  je prop_pw__htp_const
  cmpl $1, %eax
  je prop_pw__htp_bvar
  cmpl $2, %eax
  jne prop_pw__r0
  movl 12(%r15,%rdi,4), %esi
  xorl %r9d, %r9d
  jmp prop_pw__peel⸩

/-- `prop_pw__htp_bvar:` (6 instructions). -/
def b22 : Program := ⸨prog|
prop_pw__htp_bvar:
  movq 8(%r15,%rdi,4), %rax
  cmpq %r11, %rax
  jae prop_pw__r0
  movq %r11, %rcx
  subq %rax, %rcx
  subq $1, %rcx⸩

/-- `prop_pw__bd:` (6 instructions). -/
def b23 : Program := ⸨prog|
prop_pw__bd:
  cmpb $7, 0(%r15,%rsi,4)
  jne prop_pw__r0
  subq $1, %rcx
  jb prop_pw__bd_dom
  movl 8(%r15,%rsi,4), %esi
  jmp prop_pw__bd⸩

/-- `prop_pw__bd_dom:` (3 instructions). -/
def b24 : Program := ⸨prog|
prop_pw__bd_dom:
  movl 4(%r15,%rsi,4), %esi
  xorl %r9d, %r9d
  jmp prop_pw__peel⸩

/-- `prop_pw__htp_slow:` (11 instructions). -/
def b25 : Program := ⸨prog|
prop_pw__htp_slow:
  pushq %rdi
  pushq %r8
  pushq %r10
  movl %ecx, %edi
  callq env_find
  popq %r10
  popq %r8
  popq %rdi
  testq %rax, %rax
  je prop_pw__r0
  jmp prop_pw__htp_found⸩

/-- `prop_pw__htp_const:` (6 instructions). -/
def b26 : Program := ⸨prog|
prop_pw__htp_const:
  movl 8(%r15,%rdi,4), %ecx
  movl 16(%r15,%rcx,4), %eax
  testl %eax, %eax
  je prop_pw__htp_slow
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `prop_pw__htp_found:` (7 instructions). -/
def b27 : Program := ⸨prog|
prop_pw__htp_found:
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rdi,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne prop_pw__r0
  movl %edi, %r9d
  movl 16(%rax), %esi⸩

/-- `prop_pw__peel:` (2 instructions). -/
def b28 : Program := ⸨prog|
prop_pw__peel:
  testq %r10, %r10
  je prop_pw__peel0⸩

/-- `prop_pw__peel_k:` (5 instructions). -/
def b29 : Program := ⸨prog|
prop_pw__peel_k:
  cmpb $7, 0(%r15,%rsi,4)
  jne prop_pw__uw0
  movl 8(%r15,%rsi,4), %esi
  subq $1, %r10
  jne prop_pw__peel_k⸩

/-- `prop_pw__peel0:` (2 instructions). -/
def b30 : Program := ⸨prog|
prop_pw__peel0:
  cmpb $3, 0(%r15,%rsi,4)
  je prop_pw__res_sort⸩

/-- `prop_pw__uw0:` (1 instructions). -/
def b31 : Program := ⸨prog|
prop_pw__uw0:
  movl $4, %r11d⸩

/-- `prop_pw__uw:` (5 instructions). -/
def b32 : Program := ⸨prog|
prop_pw__uw:
  movl %esi, %edi
  xorl %ecx, %ecx
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $5, %eax
  jne prop_pw__uw_hd⸩

/-- `prop_pw__uw_app:` (5 instructions). -/
def b33 : Program := ⸨prog|
prop_pw__uw_app:
  movl 4(%r15,%rdi,4), %edi
  addq $1, %rcx
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $5, %eax
  je prop_pw__uw_app⸩

/-- `prop_pw__uw_hd:` (8 instructions). -/
def b34 : Program := ⸨prog|
prop_pw__uw_hd:
  cmpl $4, %eax
  jne prop_pw__uw_done
  movl 8(%r15,%rdi,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je prop_pw__uw_slow
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `prop_pw__uw_found:` (7 instructions). -/
def b35 : Program := ⸨prog|
prop_pw__uw_found:
  cmpb $2, 0(%rax)
  jne prop_pw__uw_done
  movl 20(%rax), %edi
  xorl %edx, %edx
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $6, %eax
  jne prop_pw__uw_lpe⸩

/-- `prop_pw__uw_lp:` (5 instructions). -/
def b36 : Program := ⸨prog|
prop_pw__uw_lp:
  movl 8(%r15,%rdi,4), %edi
  addq $1, %rdx
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $6, %eax
  je prop_pw__uw_lp⸩

/-- `prop_pw__uw_lpe:` (10 instructions). -/
def b37 : Program := ⸨prog|
prop_pw__uw_lpe:
  cmpl $1, %eax
  jne prop_pw__uw_done
  movq 8(%r15,%rdi,4), %rax
  cmpq %rdx, %rax
  jae prop_pw__uw_done
  cmpq %rdx, %rcx
  jne prop_pw__uw_done
  movl %esi, %edi
  testq %rax, %rax
  je prop_pw__uw_take⸩

/-- `prop_pw__uw_j:` (3 instructions). -/
def b38 : Program := ⸨prog|
prop_pw__uw_j:
  movl 4(%r15,%rdi,4), %edi
  subq $1, %rax
  jne prop_pw__uw_j⸩

/-- `prop_pw__uw_take:` (3 instructions). -/
def b39 : Program := ⸨prog|
prop_pw__uw_take:
  movl 8(%r15,%rdi,4), %esi
  subl $1, %r11d
  jne prop_pw__uw⸩

/-- `prop_pw__uw_done:` (8 instructions). -/
def b40 : Program := ⸨prog|
prop_pw__uw_done:
  testq %r10, %r10
  je prop_pw__res
  cmpb $7, 0(%r15,%rsi,4)
  jne prop_pw__r0
  movl 8(%r15,%rsi,4), %esi
  subq $1, %r10
  jne prop_pw__peel_k
  jmp prop_pw__peel0⸩

/-- `prop_pw__uw_slow:` (18 instructions). -/
def b41 : Program := ⸨prog|
prop_pw__uw_slow:
  pushq %rsi
  pushq %r8
  pushq %r9
  pushq %r10
  pushq %r11
  pushq %rcx
  subq $8, %rsp
  callq env_find
  addq $8, %rsp
  popq %rcx
  popq %r11
  popq %r10
  popq %r9
  popq %r8
  popq %rsi
  testq %rax, %rax
  jne prop_pw__uw_found
  jmp prop_pw__uw_done⸩

/-- `prop_pw__res:` (2 instructions). -/
def b42 : Program := ⸨prog|
prop_pw__res:
  cmpb $3, 0(%r15,%rsi,4)
  jne prop_pw__r0⸩

/-- `prop_pw__res_sort:` (19 instructions). -/
def b43 : Program := ⸨prog|
prop_pw__res_sort:
  movl 8(%r15,%rsi,4), %edi
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $17, %eax
  je prop_pw__r1
  cmpl $16, %eax
  je prop_pw__c1
  cmpl $20, %eax
  je prop_pw__c2
  pushq %rdi
  pushq %r8
  pushq %r9
  callq lvl_zeroness
  popq %r9
  popq %r8
  popq %rdi
  testl %eax, %eax
  je prop_pw__r1
  cmpl $1, %eax
  jne prop_pw__c2⸩

/-- `prop_pw__c1:` (5 instructions). -/
def b44 : Program := ⸨prog|
prop_pw__c1:
  movq %r8, %rcx
  shrq $32, %rcx
  jne prop_pw__r0
  movl $2, %eax
  jmp prop_pw__out⸩

/-- `prop_pw__c2:` (12 instructions). -/
def b45 : Program := ⸨prog|
prop_pw__c2:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movq %r8, %rbp
  movl %r9d, %r12d
  testl %r12d, %r12d
  je prop_pw__c2_out
  movl %r12d, %edi
  movl %ebx, %esi
  callq prop_pw_lsub
  movl %eax, %ebx⸩

/-- `prop_pw__c2_out:` (6 instructions). -/
def b46 : Program := ⸨prog|
prop_pw__c2_out:
  testl %ebp, %ebp
  je prop_pw__c2_cls
  movl %ebp, %edi
  movl %ebx, %esi
  callq prop_pw_lsub
  movl %eax, %ebx⸩

/-- `prop_pw__c2_cls:` (12 instructions). -/
def b47 : Program := ⸨prog|
prop_pw__c2_cls:
  movl %ebx, %edi
  callq lvl_zeroness
  movq %rbp, %rcx
  shrq $32, %rcx
  testl %eax, %eax
  je prop_pw__c2_one
  testq %rcx, %rcx
  jne prop_pw__c2_zero
  cmpl $1, %eax
  jne prop_pw__c2_one
  movl $2, %eax
  jmp prop_pw__c2_ret⸩

/-- `prop_pw__c2_zero:` (2 instructions). -/
def b48 : Program := ⸨prog|
prop_pw__c2_zero:
  xorl %eax, %eax
  jmp prop_pw__c2_ret⸩

/-- `prop_pw__c2_one:` (1 instructions). -/
def b49 : Program := ⸨prog|
prop_pw__c2_one:
  movl $1, %eax⸩

/-- `prop_pw__c2_ret:` (5 instructions). -/
def b50 : Program := ⸨prog|
prop_pw__c2_ret:
  movq %rbp, %r8
  popq %r12
  popq %rbp
  popq %rbx
  jmp prop_pw__out⸩

/-- `prop_pw__r0:` (2 instructions). -/
def b51 : Program := ⸨prog|
prop_pw__r0:
  xorl %eax, %eax
  jmp prop_pw__out⸩

/-- `prop_pw__r1:` (1 instructions). -/
def b52 : Program := ⸨prog|
prop_pw__r1:
  movl $1, %eax⸩

/-- `prop_pw__out:` (14 instructions). -/
def b53 : Program := ⸨prog|
prop_pw__out:
  testl %r8d, %r8d
  je prop_pw__out_ret
  movl %r8d, %edi
  movl 8(%r15,%rdi,4), %ecx
  movl 16(%r15,%rcx,4), %edx
  testl %edx, %edx
  je prop_pw__out_ret
  movq 1248(%r14), %rcx
  leaq (%rcx,%rdx,8), %rdx
  movl 16(%rdx), %esi
  testl $1024, 0(%r15,%rsi,4)
  jne prop_pw__out_ret
  cmpb $7, 0(%r15,%rsi,4)
  jne prop_pw__out_app⸩

/-- `prop_pw__out_pi:` (3 instructions). -/
def b54 : Program := ⸨prog|
prop_pw__out_pi:
  movl 8(%r15,%rsi,4), %esi
  cmpb $7, 0(%r15,%rsi,4)
  je prop_pw__out_pi⸩

/-- `prop_pw__out_app:` (2 instructions). -/
def b55 : Program := ⸨prog|
prop_pw__out_app:
  cmpb $5, 0(%r15,%rsi,4)
  jne prop_pw__out_hd⸩

/-- `prop_pw__out_app_l:` (3 instructions). -/
def b56 : Program := ⸨prog|
prop_pw__out_app_l:
  movl 4(%r15,%rsi,4), %esi
  cmpb $5, 0(%r15,%rsi,4)
  je prop_pw__out_app_l⸩

/-- `prop_pw__out_hd:` (11 instructions). -/
def b57 : Program := ⸨prog|
prop_pw__out_hd:
  cmpb $4, 0(%r15,%rsi,4)
  jne prop_pw__out_put
  movl 8(%r15,%rsi,4), %ecx
  movl 16(%r15,%rcx,4), %edx
  testl %edx, %edx
  je prop_pw__out_ret
  movq 1248(%r14), %rcx
  leaq (%rcx,%rdx,8), %rdx
  movl 16(%rdx), %esi
  testl $1024, 0(%r15,%rsi,4)
  jne prop_pw__out_ret⸩

/-- `prop_pw__out_put:` (2 instructions). -/
def b58 : Program := ⸨prog|
prop_pw__out_put:
  movl %eax, %esi
  jmp pwm_put⸩

/-- `prop_pw__out_ret:` (1 instructions). -/
def b59 : Program := ⸨prog|
prop_pw__out_ret:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59

end ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.PropPwLsub
open_if_ns ConLecheX86.Prove.F7.PropPwLsub ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `prop_pw_lsub:` (21 instructions). -/
def b0 : Program := ⸨prog|
prop_pw_lsub:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movl 8(%r15,%rbx,4), %edi
  callq env_find
  testq %rax, %rax
  je cl_exhausted
  movl 12(%rax), %ecx
  leaq (%rdx,%rcx,8), %rdi
  movl (%rdi), %edx
  addq $4, %rdi
  movl 12(%r15,%rbx,4), %esi
  leaq 16(%r15,%rsi,4), %rsi
  movl %ebp, %ecx
  callq lvl_subst
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0

end ConLecheX86.F2.Prove.F7.PropPwLsub
