import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.LiftCode

set_option maxRecDepth 8192
/-- `lift_loose:` (8 instructions). -/
def b0 : Program := ⸨prog|
lift_loose:
  movl %edi, %eax
  testq %rsi, %rsi
  je lift_loose__ret
  movzwl 2(%r15,%rdi,4), %r8d
  cmpq $65535, %r8
  jae lift_loose__go
  cmpq %rdx, %r8
  jbe lift_loose__ret⸩

/-- `lift_loose__go:` (7 instructions). -/
def b1 : Program := ⸨prog|
lift_loose__go:
  cmpq $65535, %rdx
  jae cl_exhausted
  movq %rsi, %r8
  shrq $32, %r8
  jne cl_exhausted
  addl $1, 532(%r14)
  jb lift_loose__wrap⸩

/-- `lift_loose__run:` (5 instructions). -/
def b2 : Program := ⸨prog|
lift_loose__run:
  pushq %r13
  movq %rsi, %r13
  movq %rdx, %rsi
  callq lift_go
  popq %r13⸩

/-- `lift_loose__ret:` (1 instructions). -/
def b3 : Program := ⸨prog|
lift_loose__ret:
  retq⸩

/-- `lift_loose__wrap:` (4 instructions). -/
def b4 : Program := ⸨prog|
lift_loose__wrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp lift_loose__run⸩

/-- `lift_go:` (20 instructions). -/
def b5 : Program := ⸨prog|
lift_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $1, %al
  je lift_go__bvar
  movq %rsi, %rdx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdx, 3145728(%rcx)
  jne lift_go__miss
  movl 532(%r14), %r9d
  cmpl %r9d, 3145736(%rcx)
  jne lift_go__miss
  movl 3145740(%rcx), %eax
  retq⸩

/-- `lift_go__miss:` (16 instructions). -/
def b6 : Program := ⸨prog|
lift_go__miss:
  pushq %rdx
  pushq %rcx
  cmpb $5, %al
  jne lift_go__notapp
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_go__app_f
  movq %rbp, %rsi
  callq lift_go
  movl %eax, %edi⸩

/-- `lift_go__app_f:` (8 instructions). -/
def b7 : Program := ⸨prog|
lift_go__app_f:
  movl %edi, %r12d
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_go__app_a
  movq %rbp, %rsi
  callq lift_go
  movl %eax, %edi⸩

/-- `lift_go__app_a:` (3 instructions). -/
def b8 : Program := ⸨prog|
lift_go__app_a:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app⸩

/-- `lift_go__out:` (10 instructions). -/
def b9 : Program := ⸨prog|
lift_go__out:
  popq %r12
  popq %rbp
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 3145728(%rcx)
  movl 532(%r14), %r9d
  movl %r9d, 3145736(%rcx)
  movl %eax, 3145740(%rcx)
  retq⸩

/-- `lift_go__notapp:` (11 instructions). -/
def b10 : Program := ⸨prog|
lift_go__notapp:
  cmpb $6, %al
  je lift_go__bin
  cmpb $7, %al
  je lift_go__bin
  cmpb $8, %al
  je lift_go__let
  cmpb $11, %al
  je lift_go__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

/-- `lift_go__bvar:` (3 instructions). -/
def b11 : Program := ⸨prog|
lift_go__bvar:
  movq 8(%r15,%rdi,4), %rdi
  addq %r13, %rdi
  jmp st_mk_bvar⸩

/-- `lift_go__bin:` (12 instructions). -/
def b12 : Program := ⸨prog|
lift_go__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_go__bin_t
  movq %rbp, %rsi
  callq lift_go
  movl %eax, %edi⸩

/-- `lift_go__bin_t:` (10 instructions). -/
def b13 : Program := ⸨prog|
lift_go__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rsi
  cmpq $65535, %rsi
  jae lift_go__bin_e
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rsi, %rax
  jbe lift_go__bin_b
  callq lift_go
  movl %eax, %edi⸩

/-- `lift_go__bin_b:` (6 instructions). -/
def b14 : Program := ⸨prog|
lift_go__bin_b:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne lift_go__bin_pi
  callq st_mk_lam
  jmp lift_go__out⸩

/-- `lift_go__bin_pi:` (2 instructions). -/
def b15 : Program := ⸨prog|
lift_go__bin_pi:
  callq st_mk_pi
  jmp lift_go__out⸩

/-- `lift_go__let:` (12 instructions). -/
def b16 : Program := ⸨prog|
lift_go__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_go__let_t
  movq %rbp, %rsi
  callq lift_go
  movl %eax, %edi⸩

/-- `lift_go__let_t:` (8 instructions). -/
def b17 : Program := ⸨prog|
lift_go__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_go__let_v
  movq %rbp, %rsi
  callq lift_go
  movl %eax, %edi⸩

/-- `lift_go__let_v:` (11 instructions). -/
def b18 : Program := ⸨prog|
lift_go__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rsi
  cmpq $65535, %rsi
  jae lift_go__let_e
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rsi, %rax
  jbe lift_go__let_b
  callq lift_go
  movl %eax, %edi⸩

/-- `lift_go__let_b:` (6 instructions). -/
def b19 : Program := ⸨prog|
lift_go__let_b:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp lift_go__out⸩

/-- `lift_go__proj:` (11 instructions). -/
def b20 : Program := ⸨prog|
lift_go__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq lift_go
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp lift_go__out⸩

/-- `lift_go__bin_e:` (7 instructions). -/
def b21 : Program := ⸨prog|
lift_go__bin_e:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_go__bin_b
  callq lift_go_e
  movl %eax, %edi
  jmp lift_go__bin_b⸩

/-- `lift_go__let_e:` (7 instructions). -/
def b22 : Program := ⸨prog|
lift_go__let_e:
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_go__let_b
  callq lift_go_e
  movl %eax, %edi
  jmp lift_go__let_b⸩

/-- `lift_go_e:` (17 instructions). -/
def b23 : Program := ⸨prog|
lift_go_e:
  cmpb $1, 0(%r15,%rdi,4)
  je lift_go_e__bvar
  movl $65535, %edx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdx, 3145728(%rcx)
  jne lift_go_e__miss
  movl 532(%r14), %r9d
  cmpl %r9d, 3145736(%rcx)
  jne lift_go_e__miss
  movl 3145740(%rcx), %eax
  retq⸩

/-- `lift_go_e__bvar:` (5 instructions). -/
def b24 : Program := ⸨prog|
lift_go_e__bvar:
  movq 8(%r15,%rdi,4), %rcx
  cmpq $65535, %rcx
  jae cl_exhausted
  movl %edi, %eax
  retq⸩

/-- `lift_go_e__miss:` (18 instructions). -/
def b25 : Program := ⸨prog|
lift_go_e__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %rbx
  movq %rdi, %rbx
  movl 0(%r15,%rbx,4), %eax
  cmpb $5, %al
  je lift_go_e__app
  cmpb $6, %al
  je lift_go_e__bin
  cmpb $7, %al
  je lift_go_e__bin
  cmpb $8, %al
  je lift_go_e__let
  cmpb $11, %al
  je lift_go_e__proj
  jmp lift_go_e__out⸩

/-- `lift_go_e__app:` (5 instructions). -/
def b26 : Program := ⸨prog|
lift_go_e__app:
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_go_e__app_a
  callq lift_go_e⸩

/-- `lift_go_e__app_a:` (2 instructions). -/
def b27 : Program := ⸨prog|
lift_go_e__app_a:
  movl 8(%r15,%rbx,4), %edi
  jmp lift_go_e__last⸩

/-- `lift_go_e__bin:` (2 instructions). -/
def b28 : Program := ⸨prog|
lift_go_e__bin:
  movl 4(%r15,%rbx,4), %edi
  jmp lift_go_e__last⸩

/-- `lift_go_e__let:` (5 instructions). -/
def b29 : Program := ⸨prog|
lift_go_e__let:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_go_e__let_v
  callq lift_go_e⸩

/-- `lift_go_e__let_v:` (2 instructions). -/
def b30 : Program := ⸨prog|
lift_go_e__let_v:
  movl 12(%r15,%rbx,4), %edi
  jmp lift_go_e__last⸩

/-- `lift_go_e__proj:` (1 instructions). -/
def b31 : Program := ⸨prog|
lift_go_e__proj:
  movl 12(%r15,%rbx,4), %edi⸩

/-- `lift_go_e__last:` (4 instructions). -/
def b32 : Program := ⸨prog|
lift_go_e__last:
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_go_e__out
  callq lift_go_e⸩

/-- `lift_go_e__out:` (9 instructions). -/
def b33 : Program := ⸨prog|
lift_go_e__out:
  movl %ebx, %eax
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 3145728(%rcx)
  movl 532(%r14), %r9d
  movl %r9d, 3145736(%rcx)
  movl %eax, 3145740(%rcx)
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.lift_loose := by rfl

end ConLecheX86.F2.Prove.Walk.LiftCode
