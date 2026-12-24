import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5.InstLiftCode

set_option maxRecDepth 8192

def b0 : Program := ⸨prog|
inst_lift:
  testb $1, 96(%r14)
  jne inst_lift_b⸩

def b28 : Program := ⸨prog|
inst_lift__door:
  movl %edi, %eax
  movzwl 2(%r15,%rdi,4), %r8d
  cmpq $65535, %r8
  jae inst_lift__go
  cmpq %rcx, %r8
  jbe inst_lift__ret⸩

/-- `inst_lift__go:` (4 instructions). -/
def b1 : Program := ⸨prog|
inst_lift__go:
  cmpq $65535, %rcx
  jae cl_exhausted
  addl $65536, 3640(%r14)
  jb inst_lift__wrap⸩

def b2 : Program := ⸨prog|
inst_lift__begun:
  movq %rdx, %r8
  shrq $32, %r8
  jne cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdi
  pushq %rsi
  pushq %rdx
  pushq %rcx
  movq %rsi, 472(%r14)
  movl %edx, 480(%r14)
  movq %rcx, %rsi
  movl 3908(%r14), %eax
  pushq %rax
  movl $0, 3908(%r14)
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  callq inst_lift_go
  cmpq $0, 3920(%r14)
  je inst_lift__full
  popq %rcx
  movl %ecx, 3908(%r14)
  addq $32, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `inst_lift__ret:` (1 instructions). -/
def b3 : Program := ⸨prog|
inst_lift__ret:
  retq⸩

/-- `inst_lift__wrap:` (4 instructions). -/
def b4 : Program := ⸨prog|
inst_lift__wrap:
  subq $8, %rsp
  callq bw_clear
  addq $8, %rsp
  jmp inst_lift__begun⸩

def b4n1 : Program := ⸨prog|
inst_lift__full:
  popq %rcx
  movl %ecx, 3908(%r14)
  subq $1, 96(%r14)
  popq %rcx
  popq %rdx
  popq %rsi
  popq %rdi
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp inst_lift_b⸩

def b4n1F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq⸩

/-- `inst_lift_go:` (17 instructions). -/
def b5 : Program := ⸨prog|
inst_lift_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $1, %al
  je inst_lift_go__bvar
  movl 3640(%r14), %edx
  subq %rsi, %rdx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb inst_lift_go__miss
  ja inst_lift_go__over
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

/-- `inst_lift_go__miss:` (16 instructions). -/
def b6 : Program := ⸨prog|
inst_lift_go__miss:
  pushq %rdx
  pushq %rcx
  cmpb $5, %al
  jne inst_lift_go__notapp
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go__app_f
  movq %rbp, %rsi
  callq inst_lift_go
  movl %eax, %edi⸩

/-- `inst_lift_go__app_f:` (8 instructions). -/
def b7 : Program := ⸨prog|
inst_lift_go__app_f:
  movl %edi, %r12d
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go__app_a
  movq %rbp, %rsi
  callq inst_lift_go
  movl %eax, %edi⸩

/-- `inst_lift_go__app_a:` (3 instructions). -/
def b8 : Program := ⸨prog|
inst_lift_go__app_a:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app⸩

/-- `inst_lift_go__out:` (8 instructions). -/
def b9 : Program := ⸨prog|
inst_lift_go__out:
  popq %r12
  popq %rbp
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def b26 : Program := ⸨prog|
inst_lift_go__over:
  pushq %rsi
  callq wk_look
  popq %rsi
  testl %eax, %eax
  je inst_lift_go__again
  retq⸩

def b27 : Program := ⸨prog|
inst_lift_go__again:
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp inst_lift_go__miss⸩

/-- `inst_lift_go__notapp:` (11 instructions). -/
def b10 : Program := ⸨prog|
inst_lift_go__notapp:
  cmpb $6, %al
  je inst_lift_go__bin
  cmpb $7, %al
  je inst_lift_go__bin
  cmpb $8, %al
  je inst_lift_go__let
  cmpb $11, %al
  je inst_lift_go__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

/-- `inst_lift_go__bvar:` (15 instructions). -/
def b11 : Program := ⸨prog|
inst_lift_go__bvar:
  movq 8(%r15,%rdi,4), %rcx
  cmpq %rsi, %rcx
  jb inst_lift_go__self
  subq %rsi, %rcx
  movl 480(%r14), %edx
  cmpq %rdx, %rcx
  jae inst_lift_go__lower
  movq 472(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %edi
  xorl %edx, %edx
  subq $8, %rsp
  callq lift_loose
  addq $8, %rsp
  retq⸩

/-- `inst_lift_go__lower:` (6 instructions). -/
def b12 : Program := ⸨prog|
inst_lift_go__lower:
  movq 8(%r15,%rdi,4), %rdi
  subq %rdx, %rdi
  subq $8, %rsp
  callq st_mk_bvar
  addq $8, %rsp
  retq⸩

/-- `inst_lift_go__self:` (2 instructions). -/
def b13 : Program := ⸨prog|
inst_lift_go__self:
  movl %edi, %eax
  retq⸩

/-- `inst_lift_go__bin:` (12 instructions). -/
def b14 : Program := ⸨prog|
inst_lift_go__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go__bin_t
  movq %rbp, %rsi
  callq inst_lift_go
  movl %eax, %edi⸩

/-- `inst_lift_go__bin_t:` (10 instructions). -/
def b15 : Program := ⸨prog|
inst_lift_go__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rsi
  cmpq $65535, %rsi
  jae inst_lift_go__bin_e
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rsi, %rax
  jbe inst_lift_go__bin_b
  callq inst_lift_go
  movl %eax, %edi⸩

/-- `inst_lift_go__bin_b:` (6 instructions). -/
def b16 : Program := ⸨prog|
inst_lift_go__bin_b:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne inst_lift_go__bin_pi
  callq st_mk_lam
  jmp inst_lift_go__out⸩

/-- `inst_lift_go__bin_pi:` (2 instructions). -/
def b17 : Program := ⸨prog|
inst_lift_go__bin_pi:
  callq st_mk_pi
  jmp inst_lift_go__out⸩

/-- `inst_lift_go__let:` (12 instructions). -/
def b18 : Program := ⸨prog|
inst_lift_go__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go__let_t
  movq %rbp, %rsi
  callq inst_lift_go
  movl %eax, %edi⸩

/-- `inst_lift_go__let_t:` (8 instructions). -/
def b19 : Program := ⸨prog|
inst_lift_go__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go__let_v
  movq %rbp, %rsi
  callq inst_lift_go
  movl %eax, %edi⸩

/-- `inst_lift_go__let_v:` (11 instructions). -/
def b20 : Program := ⸨prog|
inst_lift_go__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rsi
  cmpq $65535, %rsi
  jae inst_lift_go__let_e
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rsi, %rax
  jbe inst_lift_go__let_b
  callq inst_lift_go
  movl %eax, %edi⸩

/-- `inst_lift_go__let_b:` (6 instructions). -/
def b21 : Program := ⸨prog|
inst_lift_go__let_b:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp inst_lift_go__out⸩

/-- `inst_lift_go__proj:` (11 instructions). -/
def b22 : Program := ⸨prog|
inst_lift_go__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq inst_lift_go
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp inst_lift_go__out⸩

/-- `inst_lift_go__bin_e:` (7 instructions). -/
def b24 : Program := ⸨prog|
inst_lift_go__bin_e:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go__bin_b
  callq inst_lift_go_e
  movl %eax, %edi
  jmp inst_lift_go__bin_b⸩

/-- `inst_lift_go__let_e:` (7 instructions). -/
def b25 : Program := ⸨prog|
inst_lift_go__let_e:
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go__let_b
  callq inst_lift_go_e
  movl %eax, %edi
  jmp inst_lift_go__let_b⸩

/-- `inst_lift_go_e:` (14 instructions). -/
def e0 : Program := ⸨prog|
inst_lift_go_e:
  cmpb $1, 0(%r15,%rdi,4)
  je inst_lift_go_e__bvar
  movl 3640(%r14), %edx
  subl $65535, %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb inst_lift_go_e__miss
  ja inst_lift_go_e__over
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

/-- `inst_lift_go_e__bvar:` (2 instructions). -/
def e1 : Program := ⸨prog|
inst_lift_go_e__bvar:
  movl $65535, %esi
  jmp inst_lift_go⸩

/-- `inst_lift_go_e__miss:` (20 instructions). -/
def e2 : Program := ⸨prog|
inst_lift_go_e__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 0(%r15,%rbx,4), %eax
  cmpb $5, %al
  je inst_lift_go_e__app
  cmpb $6, %al
  je inst_lift_go_e__bin
  cmpb $7, %al
  je inst_lift_go_e__bin
  cmpb $8, %al
  je inst_lift_go_e__let
  cmpb $11, %al
  je inst_lift_go_e__proj
  movl %ebx, %eax⸩

/-- `inst_lift_go_e__out:` (8 instructions). -/
def e3 : Program := ⸨prog|
inst_lift_go_e__out:
  popq %r12
  popq %rbp
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def e15 : Program := ⸨prog|
inst_lift_go_e__over:
  pushq %rsi
  callq wk_look
  popq %rsi
  testl %eax, %eax
  je inst_lift_go_e__again
  retq⸩

def e16 : Program := ⸨prog|
inst_lift_go_e__again:
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp inst_lift_go_e__miss⸩

/-- `inst_lift_go_e__app:` (6 instructions). -/
def e4 : Program := ⸨prog|
inst_lift_go_e__app:
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e__app_f
  callq inst_lift_go_e
  movl %eax, %edi⸩

/-- `inst_lift_go_e__app_f:` (7 instructions). -/
def e5 : Program := ⸨prog|
inst_lift_go_e__app_f:
  movl %edi, %r12d
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e__app_a
  callq inst_lift_go_e
  movl %eax, %edi⸩

/-- `inst_lift_go_e__app_a:` (4 instructions). -/
def e6 : Program := ⸨prog|
inst_lift_go_e__app_a:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app
  jmp inst_lift_go_e__out⸩

/-- `inst_lift_go_e__bin:` (6 instructions). -/
def e7 : Program := ⸨prog|
inst_lift_go_e__bin:
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e__bin_t
  callq inst_lift_go_e
  movl %eax, %edi⸩

/-- `inst_lift_go_e__bin_t:` (5 instructions). -/
def e8 : Program := ⸨prog|
inst_lift_go_e__bin_t:
  movl 8(%r15,%rbx,4), %esi
  cmpb $6, 0(%r15,%rbx,4)
  jne inst_lift_go_e__bin_pi
  callq st_mk_lam
  jmp inst_lift_go_e__out⸩

/-- `inst_lift_go_e__bin_pi:` (2 instructions). -/
def e9 : Program := ⸨prog|
inst_lift_go_e__bin_pi:
  callq st_mk_pi
  jmp inst_lift_go_e__out⸩

/-- `inst_lift_go_e__let:` (6 instructions). -/
def e10 : Program := ⸨prog|
inst_lift_go_e__let:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e__let_t
  callq inst_lift_go_e
  movl %eax, %edi⸩

/-- `inst_lift_go_e__let_t:` (7 instructions). -/
def e11 : Program := ⸨prog|
inst_lift_go_e__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e__let_v
  callq inst_lift_go_e
  movl %eax, %edi⸩

/-- `inst_lift_go_e__let_v:` (5 instructions). -/
def e12 : Program := ⸨prog|
inst_lift_go_e__let_v:
  movl %edi, %esi
  movl %r12d, %edi
  movl 24(%r15,%rbx,4), %edx
  callq st_mk_let
  jmp inst_lift_go_e__out⸩

/-- `inst_lift_go_e__proj:` (6 instructions). -/
def e13 : Program := ⸨prog|
inst_lift_go_e__proj:
  movl 12(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e__proj_e
  callq inst_lift_go_e
  movl %eax, %edi⸩

/-- `inst_lift_go_e__proj_e:` (5 instructions). -/
def e14 : Program := ⸨prog|
inst_lift_go_e__proj_e:
  movl %edi, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp inst_lift_go_e__out⸩

/-- `inst_lift`, the top level. -/
def code_top : Program := b0 ++ b28 ++ b1 ++ b2 ++ b3 ++ b4 ++ b4n1 ++ b4n1F

/-- `inst_lift_go`, the walk. -/
def code_go : Program := b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b26 ++ b27 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b24 ++ b25

/-- `inst_lift_go_e`, the walk at the depth 65,535. -/
def code_go_e : Program := e0 ++ e1 ++ e2 ++ e3 ++ e15 ++ e16 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10 ++ e11 ++ e12 ++ e13 ++ e14

variable [X86WP.XHost]

end ConLecheX86.F2.Prove.F5.InstLiftCode
