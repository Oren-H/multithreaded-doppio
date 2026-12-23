import ConLecheX86Text.F2
import Kraken.X64.Parser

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

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_strip_pis := by rfl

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

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_pi_binders := by rfl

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

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_open_pis := by rfl

end ConLecheX86.F2.Prove.F11.G0.OpenPisCode

namespace ConLecheX86.F2.Prove.F11.G0.FvarRangeCode

/-- `ib_fvar_range:` (6 instructions). -/
def b0 : Program := ⸨prog|
ib_fvar_range:
  movl %edi, %edi
  testl $256, 0(%r15,%rdi,4)
  je ib_fvar_range__zero
  pushq %rbx
  addl $1, 532(%r14)
  jb ib_fvar_range__wrap⸩

/-- `ib_fvar_range__go:` (5 instructions). -/
def b1 : Program := ⸨prog|
ib_fvar_range__go:
  movq 928(%r14), %rbx
  addq $7340032, %rbx
  callq ib_fvr_go
  popq %rbx
  retq⸩

/-- `ib_fvar_range__wrap:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_fvar_range__wrap:
  callq walk_wrap
  jmp ib_fvar_range__go⸩

/-- `ib_fvar_range__zero:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_fvar_range__zero:
  xorl %eax, %eax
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
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne ib_fvr_go__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  jne ib_fvr_go__miss
  movl 12(%rcx), %eax
  addq $1, %rax
  retq⸩

/-- `ib_fvr_go__miss:` (20 instructions). -/
def b8 : Program := ⸨prog|
ib_fvr_go__miss:
  pushq %rbp
  pushq %r12
  subq $8, %rsp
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
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne ib_fvr_go__m3
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  jne ib_fvr_go__m3
  movl 12(%rcx), %eax
  addq $1, %rax
  retq⸩

/-- `ib_fvr_go__m3:` (11 instructions). -/
def b11 : Program := ⸨prog|
ib_fvr_go__m3:
  pushq %rbp
  pushq %r12
  subq $8, %rsp
  movq %rdi, %rbp
  movl 4(%r15,%rbp,4), %edi
  callq ib_fvr_go
  movq %rax, %r12
  movl 8(%r15,%rbp,4), %edi
  callq ib_fvr_go
  cmpq %r12, %rax
  cmovaq %rax, %r12⸩

/-- `ib_fvr_go__write:` (15 instructions). -/
def b12 : Program := ⸨prog|
ib_fvr_go__write:
  movabsq $11400714819323198485, %rcx
  imulq %rbp, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  movq %rbp, 0(%rcx)
  movl 532(%r14), %edx
  movl %edx, 8(%rcx)
  leaq -1(%r12), %rdx
  movl %edx, 12(%rcx)
  movq %r12, %rax
  addq $8, %rsp
  popq %r12
  popq %rbp
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_fvar_range := by rfl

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

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_former_shape := by rfl

end ConLecheX86.F2.Prove.F11.G0.FormerShapeCode
