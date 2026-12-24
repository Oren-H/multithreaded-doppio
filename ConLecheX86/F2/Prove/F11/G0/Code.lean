import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G0.StripCode

/-- `ib_strip_pis:` (3 instructions). -/
def b0 : Program := ⸨prog|
ib_strip_pis:
  movl $7, %edx
  movl $1, %ecx
  jmp ib_strip_go⸩

/-- `ib_strip_lams:` (3 instructions). -/
def b1 : Program := ⸨prog|
ib_strip_lams:
  movl $6, %edx
  movl $1, %ecx
  jmp ib_strip_go⸩

/-- `ib_strip_pis_body:` (3 instructions). -/
def b2 : Program := ⸨prog|
ib_strip_pis_body:
  movl $7, %edx
  xorl %ecx, %ecx
  jmp ib_strip_go⸩

/-- `ib_strip_lams_body:` (3 instructions). -/
def b3 : Program := ⸨prog|
ib_strip_lams_body:
  movl $6, %edx
  xorl %ecx, %ecx
  jmp ib_strip_go⸩

/-- `ib_strip_go:` (2 instructions). -/
def b4 : Program := ⸨prog|
ib_strip_go:
  movq 944(%r14), %r8
  movq %r8, %r9⸩

/-- `ib_strip_go__loop:` (14 instructions). -/
def b5 : Program := ⸨prog|
ib_strip_go__loop:
  testq %rdi, %rdi
  je ib_strip_go__done
  movzbl 0(%r15,%rsi,4), %eax
  cmpl %edx, %eax
  jne ib_strip_go__none
  testl %ecx, %ecx
  je ib_strip_go__next
  movq 952(%r14), %rax
  subq %r9, %rax
  cmpq $4, %rax
  jb cl_exhausted
  movl 4(%r15,%rsi,4), %eax
  movl %eax, (%r9)
  addq $4, %r9⸩

/-- `ib_strip_go__next:` (3 instructions). -/
def b6 : Program := ⸨prog|
ib_strip_go__next:
  movl 8(%r15,%rsi,4), %esi
  subq $1, %rdi
  jmp ib_strip_go__loop⸩

/-- `ib_strip_go__done:` (6 instructions). -/
def b7 : Program := ⸨prog|
ib_strip_go__done:
  testl %ecx, %ecx
  je ib_strip_go__ret
  movq %r9, %rax
  andq $4, %rax
  addq %rax, %r9
  movq %r9, 944(%r14)⸩

/-- `ib_strip_go__ret:` (3 instructions). -/
def b8 : Program := ⸨prog|
ib_strip_go__ret:
  movl %esi, %eax
  movq %r8, %rdx
  retq⸩

/-- `ib_strip_go__none:` (2 instructions). -/
def b9 : Program := ⸨prog|
ib_strip_go__none:
  xorl %eax, %eax
  retq⸩

/-- `ib_pi_result:` (1 instructions). -/
def b10 : Program := ⸨prog|
ib_pi_result:
  movl %edi, %eax⸩

/-- `ib_pi_result__loop:` (4 instructions). -/
def b11 : Program := ⸨prog|
ib_pi_result__loop:
  cmpb $7, 0(%r15,%rax,4)
  jne ib_pi_result__done
  movl 8(%r15,%rax,4), %eax
  jmp ib_pi_result__loop⸩

/-- `ib_pi_result__done:` (1 instructions). -/
def b12 : Program := ⸨prog|
ib_pi_result__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

end ConLecheX86.F2.Prove.F11.G0.StripCode

namespace ConLecheX86.F2.Prove.F11.G0.PiBindersCode

/-- `ib_pi_binders:` (2 instructions). -/
def b0 : Program := ⸨prog|
ib_pi_binders:
  movq 944(%r14), %r8
  movq %r8, %r9⸩

/-- `ib_pi_binders__loop:` (11 instructions). -/
def b1 : Program := ⸨prog|
ib_pi_binders__loop:
  cmpb $7, 0(%r15,%rdi,4)
  jne ib_pi_binders__done
  movq 952(%r14), %rax
  subq %r9, %rax
  cmpq $4, %rax
  jb cl_exhausted
  movl 4(%r15,%rdi,4), %eax
  movl %eax, (%r9)
  addq $4, %r9
  movl 8(%r15,%rdi,4), %edi
  jmp ib_pi_binders__loop⸩

/-- `ib_pi_binders__done:` (10 instructions). -/
def b2 : Program := ⸨prog|
ib_pi_binders__done:
  movq %r9, %rcx
  subq %r8, %rcx
  shrq $2, %rcx
  movq %r9, %rax
  andq $4, %rax
  addq %rax, %r9
  movq %r9, 944(%r14)
  movl %edi, %eax
  movq %r8, %rdx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

end ConLecheX86.F2.Prove.F11.G0.PiBindersCode

namespace ConLecheX86.F2.Prove.F11.G0.OpenPisCode

/-- `ib_open_pis:` (9 instructions). -/
def b0 : Program := ⸨prog|
ib_open_pis:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdx
  movq %rdi, %rbp
  movl %esi, %ebx
  movq 944(%r14), %r12
  xorl %r13d, %r13d⸩

/-- `ib_open_pis__loop:` (23 instructions). -/
def b1 : Program := ⸨prog|
ib_open_pis__loop:
  testq %rbp, %rbp
  je ib_open_pis__done
  cmpb $7, 0(%r15,%rbx,4)
  jne ib_open_pis__none
  movl 4(%r15,%rbx,4), %edi
  leaq (%r12,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_list
  movq (%rsp), %rdi
  addq %r13, %rdi
  movl %eax, %esi
  callq st_mk_fvar
  leaq (%r12,%r13,4), %rcx
  movq 952(%r14), %rdx
  subq %rcx, %rdx
  cmpq $4, %rdx
  jb cl_exhausted
  movl %eax, (%rcx)
  addq $1, %r13
  movl 8(%r15,%rbx,4), %ebx
  subq $1, %rbp
  jmp ib_open_pis__loop⸩

/-- `ib_open_pis__done:` (11 instructions). -/
def b2 : Program := ⸨prog|
ib_open_pis__done:
  movl %ebx, %edi
  leaq (%r12,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_list
  leaq (%r12,%r13,4), %rcx
  movq %rcx, %rdx
  andq $4, %rdx
  addq %rdx, %rcx
  movq %rcx, 944(%r14)
  jmp ib_open_pis__ret⸩

/-- `ib_open_pis__none:` (1 instructions). -/
def b3 : Program := ⸨prog|
ib_open_pis__none:
  xorl %eax, %eax⸩

/-- `ib_open_pis__ret:` (7 instructions). -/
def b4 : Program := ⸨prog|
ib_open_pis__ret:
  movq %r12, %rdx
  popq %rcx
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.F2.Prove.F11.G0.OpenPisCode

namespace ConLecheX86.F2.Prove.F11.G0.FvarRangeCode

def t0 : Program := ⸨prog|
ib_fvar_range:
  testb $1, 96(%r14)
  jne ib_fvar_range_b⸩

def b0 : Program := ⸨prog|
ib_fvar_range__door:
  movl %edi, %edi
  testl $256, 0(%r15,%rdi,4)
  je ib_fvar_range__zero
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdi
  addl $65536, 3640(%r14)
  jb ib_fvar_range__wrap⸩

/-- `ib_fvar_range__go:` (16 instructions). -/
def b1 : Program := ⸨prog|
ib_fvar_range__go:
  movl 3908(%r14), %eax
  movl %eax, 3912(%r14)
  movl $0, 3908(%r14)
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  callq ib_fvr_go
  cmpq $0, 3920(%r14)
  je ib_fvar_range__full
  movl 3912(%r14), %ecx
  movl %ecx, 3908(%r14)
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b1n1 : Program := ⸨prog|
ib_fvar_range__full:
  movl 3912(%r14), %ecx
  movl %ecx, 3908(%r14)
  subq $1, 96(%r14)
  popq %rdi
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp ib_fvar_range_b⸩

/-- `ib_fvar_range__wrap:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_fvar_range__wrap:
  callq bw_clear
  jmp ib_fvar_range__go⸩

/-- `ib_fvar_range__zero:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_fvar_range__zero:
  xorl %eax, %eax
  retq⸩

def b3F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

/-- `ib_fvr_go:` (17 instructions). -/
def b4 : Program := ⸨prog|
ib_fvr_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je ib_fvr_go__zero
  cmpb $2, %al
  je ib_fvr_go__fvar
  cmpb $5, %al
  je ib_fvr_go__c3
  cmpb $6, %al
  je ib_fvr_go__c3
  cmpb $7, %al
  je ib_fvr_go__c3
  cmpb $8, %al
  je ib_fvr_go__memo
  cmpb $11, %al
  je ib_fvr_go__memo⸩

/-- `ib_fvr_go__zero:` (2 instructions). -/
def b5 : Program := ⸨prog|
ib_fvr_go__zero:
  xorl %eax, %eax
  retq⸩

/-- `ib_fvr_go__fvar:` (3 instructions). -/
def b6 : Program := ⸨prog|
ib_fvr_go__fvar:
  movl 8(%r15,%rdi,4), %eax
  addq $1, %rax
  retq⸩

/-- `ib_fvr_go__memo:` (13 instructions). -/
def b7 : Program := ⸨prog|
ib_fvr_go__memo:
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb ib_fvr_go__miss
  ja ib_fvr_go__over
  movl 278921224(%r14,%rcx,8), %eax
  subl $1, %eax
  addq $1, %rax
  retq⸩

/-- `ib_fvr_go__miss:` (20 instructions). -/
def b8 : Program := ⸨prog|
ib_fvr_go__miss:
  pushq %rbp
  pushq %r12
  pushq %rcx
  movq %rdi, %rbp
  cmpb $11, %al
  je ib_fvr_go__proj
  movl 8(%r15,%rbp,4), %edi
  callq ib_fvr_go
  movq %rax, %r12
  movl 12(%r15,%rbp,4), %edi
  callq ib_fvr_go
  cmpq %r12, %rax
  cmovaq %rax, %r12
  cmpb $8, 0(%r15,%rbp,4)
  jne ib_fvr_go__write
  movl 24(%r15,%rbp,4), %edi
  callq ib_fvr_go
  cmpq %r12, %rax
  cmovaq %rax, %r12
  jmp ib_fvr_go__write⸩

/-- `ib_fvr_go__proj:` (4 instructions). -/
def b9 : Program := ⸨prog|
ib_fvr_go__proj:
  movl 12(%r15,%rbp,4), %edi
  callq ib_fvr_go
  movq %rax, %r12
  jmp ib_fvr_go__write⸩

/-- `ib_fvr_go__c3:` (13 instructions). -/
def b10 : Program := ⸨prog|
ib_fvr_go__c3:
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb ib_fvr_go__m3
  ja ib_fvr_go__over3
  movl 278921224(%r14,%rcx,8), %eax
  subl $1, %eax
  addq $1, %rax
  retq⸩

/-- `ib_fvr_go__m3:` (11 instructions). -/
def b11 : Program := ⸨prog|
ib_fvr_go__m3:
  pushq %rbp
  pushq %r12
  pushq %rcx
  movq %rdi, %rbp
  movl 4(%r15,%rbp,4), %edi
  callq ib_fvr_go
  movq %rax, %r12
  movl 8(%r15,%rbp,4), %edi
  callq ib_fvr_go
  cmpq %r12, %rax
  cmovaq %rax, %r12⸩

/-- `ib_fvr_go__write:` (10 instructions). -/
def b12 : Program := ⸨prog|
ib_fvr_go__write:
  popq %rcx
  movq %r12, %rax
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rbp, %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  popq %r12
  popq %rbp
  retq⸩

def b13 : Program := ⸨prog|
ib_fvr_go__over:
  callq wk_look
  testl %eax, %eax
  jne ib_fvr_go__ret
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp ib_fvr_go__miss⸩

def b14 : Program := ⸨prog|
ib_fvr_go__over3:
  callq wk_look
  testl %eax, %eax
  jne ib_fvr_go__ret
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  jmp ib_fvr_go__m3⸩

def b15 : Program := ⸨prog|
ib_fvr_go__ret:
  retq⸩

def code : Program := t0 ++ b0 ++ b1 ++ b1n1 ++ b2 ++ b3 ++ b3F ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15

end ConLecheX86.F2.Prove.F11.G0.FvarRangeCode

namespace ConLecheX86.F2.Prove.F11.G0.FormerShapeCode

/-- `ib_former_shape:` (11 instructions). -/
def b0 : Program := ⸨prog|
ib_former_shape:
  subq $8, %rsp
  callq ib_pi_result
  cmpb $3, 0(%r15,%rax,4)
  jne ib_former_shape__none
  movl 8(%r15,%rax,4), %edi
  movq %rdi, (%rsp)
  callq lvl_zeroness
  movl %eax, %edx
  movq (%rsp), %rax
  addq $8, %rsp
  retq⸩

/-- `ib_former_shape__none:` (4 instructions). -/
def b1 : Program := ⸨prog|
ib_former_shape__none:
  xorl %eax, %eax
  movl $1, %edx
  addq $8, %rsp
  retq⸩

def code : Program := b0 ++ b1

end ConLecheX86.F2.Prove.F11.G0.FormerShapeCode
