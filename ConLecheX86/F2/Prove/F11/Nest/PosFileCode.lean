import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F11.Nest.PosFileCode

set_option maxRecDepth 1000000

/-- `ib_nest_pos:` (45 instructions). -/
def b0 : Program := ⸨prog|
ib_nest_pos:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  testq %rsi, %rsi
  je cl_decline
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movq %rsp, %rbp
  movq %rdi, %rbx
  movq %rcx, %r12
  subq $1, %rsi
  movq %rsi, 0(%rbp)
  movq %r8, 8(%rbp)
  movl %r9d, %eax
  movq %rax, 16(%rbp)
  movq %rdx, 32(%rbp)
  movl 0(%rbx), %eax
  movl 4(%rbx), %ecx
  addq %rcx, %rax
  addq 0(%rdx), %rax
  movq %rax, 24(%rbp)
  movl %r9d, %edi
  movq %r12, %rsi
  callq whnf
  movl %eax, %r13d
  movq 8(%rbx), %rdi
  movl 0(%rbx), %esi
  movl 4(%rbx), %edx
  movq 24(%rbp), %rcx
  movl %r13d, %r8d
  callq ib_nest_occ
  testl %eax, %eax
  jne ib_nest_pos__occ
  movq 8(%rbx), %rdi
  movl 0(%rbx), %esi
  movl 4(%rbx), %edx
  movq 24(%rbp), %rcx
  movl 16(%rbp), %r8d
  callq ib_nest_occ
  movl %r13d, %edx
  testl %eax, %eax
  jne ib_nest_pos__ord
  movl 16(%rbp), %edx⸩

/-- `ib_nest_pos__ord:` (2 instructions). -/
def b1 : Program := ⸨prog|
ib_nest_pos__ord:
  movl $0, %eax
  jmp ib_nest_pos__ret⸩

/-- `ib_nest_pos__occ:` (36 instructions). -/
def b2 : Program := ⸨prog|
ib_nest_pos__occ:
  cmpb $7, 0(%r15,%r13,4)
  jne ib_nest_pos__app
  movq 8(%rbx), %rdi
  movl 0(%rbx), %esi
  movl 4(%rbx), %edx
  movq 24(%rbp), %rcx
  movl 4(%r15,%r13,4), %r8d
  callq ib_nest_occ
  testl %eax, %eax
  jne cl_reject
  movq %r12, %rdi
  movl 4(%r15,%r13,4), %esi
  callq st_mk_fvar
  movl 8(%r15,%r13,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movq %rbx, %rdi
  movq 0(%rbp), %rsi
  movq 32(%rbp), %rdx
  leaq 1(%r12), %rcx
  movq 8(%rbp), %r8
  addq $1, %r8
  movl %eax, %r9d
  callq ib_nest_pos
  movq %rax, 40(%rbp)
  movl %edx, %edi
  movq %r12, %rsi
  xorl %edx, %edx
  callq abs1
  movl 4(%r15,%r13,4), %edi
  movl %eax, %esi
  callq st_mk_pi
  movl %eax, %edx
  movq 40(%rbp), %rax
  jmp ib_nest_pos__ret⸩

/-- `ib_nest_pos__app:` (26 instructions). -/
def b3 : Program := ⸨prog|
ib_nest_pos__app:
  movl %r13d, %edi
  callq spine_len
  movq %rax, 40(%rbp)
  movl %edx, %edx
  movq %rdx, 48(%rbp)
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movl %r13d, %edi
  movq %rsp, %rsi
  movq 40(%rbp), %rdx
  callq spine_fill
  movq 48(%rbp), %rax
  cmpb $2, 0(%r15,%rax,4)
  je ib_nest_pos__hole
  cmpb $4, 0(%r15,%rax,4)
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  movq 8(%rbx), %rcx
  movl 0(%rbx), %edx
  xorl %esi, %esi⸩

/-- `ib_nest_pos__mem:` (6 instructions). -/
def b4 : Program := ⸨prog|
ib_nest_pos__mem:
  cmpq %rdx, %rsi
  jae ib_nest_pos__cont
  cmpl (%rcx,%rsi,4), %eax
  je cl_reject
  addq $1, %rsi
  jmp ib_nest_pos__mem⸩

/-- `ib_nest_pos__cont:` (12 instructions). -/
def b5 : Program := ⸨prog|
ib_nest_pos__cont:
  movq %rsp, 56(%rbp)
  movq 40(%rbp), %rax
  movq %rax, 64(%rbp)
  movq %rbx, %rdi
  movq 0(%rbp), %rsi
  movq 32(%rbp), %rdx
  movq 8(%rbp), %rcx
  movq 48(%rbp), %r8
  leaq 56(%rbp), %r9
  callq ib_nest_cont
  movl %r13d, %edx
  jmp ib_nest_pos__ret⸩

/-- `ib_nest_pos__hole:` (10 instructions). -/
def b6 : Program := ⸨prog|
ib_nest_pos__hole:
  movl 8(%r15,%rax,4), %eax
  movl 4(%rbx), %ecx
  subq %rcx, %rax
  jb cl_reject
  movl 0(%rbx), %ecx
  cmpq %rcx, %rax
  jae ib_nest_pos__phole
  movq 40(%rbx), %rdx
  movl (%rdx,%rax,4), %edx
  jmp ib_nest_pos__hargs⸩

/-- `ib_nest_pos__phole:` (7 instructions). -/
def b7 : Program := ⸨prog|
ib_nest_pos__phole:
  subq %rcx, %rax
  movq 32(%rbp), %rdx
  cmpq 0(%rdx), %rax
  jae cl_reject
  shlq $5, %rax
  leaq 8(%rdx,%rax), %rdx
  movl 28(%rdx), %edx⸩

/-- `ib_nest_pos__hargs:` (2 instructions). -/
def b8 : Program := ⸨prog|
ib_nest_pos__hargs:
  movq %rdx, 56(%rbp)
  xorl %r12d, %r12d⸩

/-- `ib_nest_pos__hocc:` (12 instructions). -/
def b9 : Program := ⸨prog|
ib_nest_pos__hocc:
  cmpq 40(%rbp), %r12
  jae ib_nest_pos__hlen
  movq 8(%rbx), %rdi
  movl 0(%rbx), %esi
  movl 4(%rbx), %edx
  movq 24(%rbp), %rcx
  movl (%rsp,%r12,4), %r8d
  callq ib_nest_occ
  testl %eax, %eax
  jne cl_reject
  addq $1, %r12
  jmp ib_nest_pos__hocc⸩

/-- `ib_nest_pos__hlen:` (16 instructions). -/
def b10 : Program := ⸨prog|
ib_nest_pos__hlen:
  movq 40(%rbp), %rax
  cmpq 56(%rbp), %rax
  jne cl_reject
  movq 48(%rbp), %rax
  movl 8(%r15,%rax,4), %eax
  movl 4(%rbx), %ecx
  movl 0(%rbx), %edx
  addq %rcx, %rdx
  cmpq %rdx, %rax
  jae ib_nest_pos__inprog
  subq %rcx, %rax
  shlq $8, %rax
  cmpq $0, 8(%rbp)
  jne ib_nest_pos__refl
  orq $1, %rax
  jmp ib_nest_pos__hret⸩

/-- `ib_nest_pos__refl:` (2 instructions). -/
def b11 : Program := ⸨prog|
ib_nest_pos__refl:
  orq $2, %rax
  jmp ib_nest_pos__hret⸩

/-- `ib_nest_pos__inprog:` (1 instructions). -/
def b12 : Program := ⸨prog|
ib_nest_pos__inprog:
  movl $3, %eax⸩

/-- `ib_nest_pos__hret:` (1 instructions). -/
def b13 : Program := ⸨prog|
ib_nest_pos__hret:
  movl %r13d, %edx⸩

/-- `ib_nest_pos__ret:` (6 instructions). -/
def b14 : Program := ⸨prog|
ib_nest_pos__ret:
  leaq 72(%rbp), %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_cont:` (32 instructions). -/
def b15 : Program := ⸨prog|
ib_nest_cont:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movq %rsp, %rbp
  movq %rdi, %rbx
  movq %rsi, 0(%rbp)
  movq %rdx, 8(%rbp)
  movq %rcx, 16(%rbp)
  movq %r8, 24(%rbp)
  movq 0(%r9), %rax
  movq %rax, 32(%rbp)
  movq 8(%r9), %rax
  movq %rax, 40(%rbp)
  movl 8(%r15,%r8,4), %edi
  callq ib_nest_container
  cmpq $-1, %rax
  je cl_reject
  movq %rax, 48(%rbp)
  movl 0(%rbx), %eax
  movl 4(%rbx), %ecx
  addq %rcx, %rax
  movq 8(%rbp), %rdx
  addq 0(%rdx), %rax
  movq %rax, 56(%rbp)
  movq 40(%rbp), %rax
  cmpq 48(%rbp), %rax
  jb cl_reject
  movq 48(%rbp), %r12⸩

/-- `ib_nest_cont__idx:` (13 instructions). -/
def b16 : Program := ⸨prog|
ib_nest_cont__idx:
  cmpq 40(%rbp), %r12
  jae ib_nest_cont__quot
  movq 8(%rbx), %rdi
  movl 0(%rbx), %esi
  movl 4(%rbx), %edx
  movq 56(%rbp), %rcx
  movq 32(%rbp), %rax
  movl (%rax,%r12,4), %r8d
  callq ib_nest_occ
  testl %eax, %eax
  jne cl_reject
  addq $1, %r12
  jmp ib_nest_cont__idx⸩

/-- `ib_nest_cont__quot:` (5 instructions). -/
def b17 : Program := ⸨prog|
ib_nest_cont__quot:
  movq 24(%rbp), %rax
  movl 8(%r15,%rax,4), %eax
  cmpl 8236(%r14), %eax
  je cl_reject
  xorl %r12d, %r12d⸩

/-- `ib_nest_cont__pc:` (17 instructions). -/
def b18 : Program := ⸨prog|
ib_nest_cont__pc:
  cmpq 48(%rbp), %r12
  jae ib_nest_cont__key
  movq 32(%rbp), %rax
  movl (%rax,%r12,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  testl %eax, %eax
  je ib_nest_cont__fv
  cmpl $65535, %eax
  jne cl_reject
  movl %edi, %edx
  xorl %edi, %edi
  movl $65536, %esi
  callq has_loose_bvar_in
  testl %eax, %eax
  jne cl_reject
  movq 32(%rbp), %rax
  movl (%rax,%r12,4), %edi⸩

/-- `ib_nest_cont__fv:` (5 instructions). -/
def b19 : Program := ⸨prog|
ib_nest_cont__fv:
  callq ib_fvar_range
  cmpq 56(%rbp), %rax
  ja cl_reject
  addq $1, %r12
  jmp ib_nest_cont__pc⸩

/-- `ib_nest_cont__key:` (16 instructions). -/
def b20 : Program := ⸨prog|
ib_nest_cont__key:
  movq 48(%rbp), %rdi
  leaq 24(,%rdi,4), %rdi
  callq ib_alloc
  movq %rax, %r13
  movq 24(%rbp), %rcx
  movl 8(%r15,%rcx,4), %eax
  movl %eax, 0(%r13)
  movl 12(%r15,%rcx,4), %eax
  movl %eax, 4(%r13)
  leaq 24(%r13), %rax
  movq %rax, 8(%r13)
  movq 48(%rbp), %rax
  movl %eax, 16(%r13)
  movl %eax, 20(%r13)
  movq 32(%rbp), %rcx
  xorl %edx, %edx⸩

/-- `ib_nest_cont__copy:` (6 instructions). -/
def b21 : Program := ⸨prog|
ib_nest_cont__copy:
  cmpq 48(%rbp), %rdx
  jae ib_nest_cont__inst
  movl (%rcx,%rdx,4), %eax
  movl %eax, 24(%r13,%rdx,4)
  addq $1, %rdx
  jmp ib_nest_cont__copy⸩

/-- `ib_nest_cont__inst:` (22 instructions). -/
def b22 : Program := ⸨prog|
ib_nest_cont__inst:
  movq %rbx, %rdi
  movq 56(%rbp), %rsi
  movq %r13, %rdx
  callq ib_nest_inst_type
  movl %edx, %edx
  movq %rdx, 64(%rbp)
  addq 48(%rbp), %rax
  cmpq 40(%rbp), %rax
  jne cl_reject
  movq %rbx, %rdi
  movq 0(%rbp), %rsi
  movq 8(%rbp), %rdx
  movq 16(%rbp), %rcx
  movq %r13, %r8
  movq 64(%rbp), %r9
  callq ib_nest_cont_key
  leaq 72(%rbp), %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_cont_key:` (35 instructions). -/
def b23 : Program := ⸨prog|
ib_nest_cont_key:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rsp, %rbp
  movq %rdi, %rbx
  movq %r8, %r13
  movq %rsi, 0(%rbp)
  movq %rdx, 8(%rbp)
  movq %rcx, 16(%rbp)
  movq %r9, 24(%rbp)
  movq 96(%rbx), %rdi
  movq %r13, %rsi
  callq ib_key_in
  testl %eax, %eax
  jne cl_reject
  movq %rbx, %rdi
  movq %r13, %rsi
  callq ib_nest_ds_closed
  testl %eax, %eax
  je ib_nest_cont_key__new
  movq 88(%rbx), %rdi
  movq %r13, %rsi
  callq ib_key_in
  testl %eax, %eax
  je ib_nest_cont_key__new
  xorl %eax, %eax
  cmpq $0, 16(%rbp)
  setne %al
  shll $8, %eax
  orl $4, %eax
  jmp ib_nest_cont_key__ret⸩

/-- `ib_nest_cont_key__new:` (7 instructions). -/
def b24 : Program := ⸨prog|
ib_nest_cont_key__new:
  movq %rbx, %rdi
  movq 0(%rbp), %rsi
  movq 8(%rbp), %rdx
  movq 16(%rbp), %rcx
  movq %r13, %r8
  movq 24(%rbp), %r9
  callq ib_nest_cont_new⸩

/-- `ib_nest_cont_key__ret:` (6 instructions). -/
def b25 : Program := ⸨prog|
ib_nest_cont_key__ret:
  leaq 40(%rbp), %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_cont_new:` (48 instructions). -/
def b26 : Program := ⸨prog|
ib_nest_cont_new:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movq %rsp, %rbp
  movq %rdi, %rbx
  movq %r8, %r13
  movq %rsi, 0(%rbp)
  movq %rdx, 8(%rbp)
  movq %rcx, 16(%rbp)
  movq %r9, 24(%rbp)
  movq %rbx, %rdi
  movq 8(%rbp), %rsi
  movq %r13, %rdx
  callq ib_nest_walk_stack
  movq %rax, 32(%rbp)
  movl 0(%r13), %edi
  callq ib_nest_frame_mates
  movq %rax, %rcx
  movq %rdx, %r8
  movl 0(%rbx), %eax
  movl 4(%rbx), %esi
  addq %rax, %rsi
  movq 32(%rbp), %rax
  addq 0(%rax), %rsi
  movq %rsi, 40(%rbp)
  movq %rbx, %rdi
  movq %r13, %rdx
  movq 24(%rbp), %r9
  callq ib_nest_grow_group
  movq %rax, 48(%rbp)
  movq 96(%rbx), %rax
  movq %rax, 56(%rbp)
  movq 48(%rbp), %rax
  movq 0(%rax), %rdi
  imulq $32, %rdi, %rdi
  callq ib_alloc
  movq %rax, %r12
  movq 48(%rbp), %rsi
  movq 0(%rsi), %rcx
  leaq 8(%rsi), %rsi
  movq 56(%rbp), %r8
  movq %r12, %rdx
  testq %rcx, %rcx
  je ib_nest_cont_new__frame⸩

/-- `ib_nest_cont_new__cell:` (4 instructions). -/
def b27 : Program := ⸨prog|
ib_nest_cont_new__cell:
  leaq 32(%rdx), %rax
  cmpq $1, %rcx
  jne ib_nest_cont_new__link
  movq %r8, %rax⸩

/-- `ib_nest_cont_new__link:` (17 instructions). -/
def b28 : Program := ⸨prog|
ib_nest_cont_new__link:
  movq %rax, 0(%rdx)
  leaq 8(%rdx), %rax
  movl 0(%rsi), %edi
  movl %edi, 0(%rax)
  movl 4(%r13), %edi
  movl %edi, 4(%rax)
  movq 8(%r13), %rdi
  movq %rdi, 8(%rax)
  movl 16(%r13), %edi
  movl %edi, 16(%rax)
  movl 20(%r13), %edi
  movl %edi, 20(%rax)
  addq $32, %rdx
  addq $8, %rsi
  subq $1, %rcx
  jne ib_nest_cont_new__cell
  movq %r12, %r8⸩

/-- `ib_nest_cont_new__frame:` (17 instructions). -/
def b29 : Program := ⸨prog|
ib_nest_cont_new__frame:
  movq %r8, 96(%rbx)
  movq %rbx, %rdi
  movq 0(%rbp), %rsi
  movq 32(%rbp), %rdx
  movq 40(%rbp), %rcx
  movq %r13, %r8
  movq 48(%rbp), %r9
  callq ib_nest_frame
  movq %rbx, %rdi
  movq %r13, %rsi
  callq ib_nest_ds_closed
  testl %eax, %eax
  je ib_nest_cont_new__done
  movq %rbx, %rdi
  movq %r13, %rsi
  movq 48(%rbp), %rdx
  callq ib_nest_accept_group⸩

/-- `ib_nest_cont_new__done:` (13 instructions). -/
def b30 : Program := ⸨prog|
ib_nest_cont_new__done:
  movq 56(%rbp), %rax
  movq %rax, 96(%rbx)
  xorl %eax, %eax
  cmpq $0, 16(%rbp)
  setne %al
  shll $8, %eax
  orl $4, %eax
  leaq 72(%rbp), %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_frame:` (25 instructions). -/
def b31 : Program := ⸨prog|
ib_nest_frame:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $200, %rsp
  movq %rsp, %rbp
  movq %rdi, %rbx
  movq %r8, %r13
  movq %rsi, 0(%rbp)
  movq %rdx, 8(%rbp)
  movq %rcx, 16(%rbp)
  movq %r9, 24(%rbp)
  movq %rcx, %rax
  shrq $32, %rax
  jne cl_exhausted
  movq 0(%r9), %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 32(%rbp)
  movq 24(%rbp), %rsi
  movq 0(%rsi), %rcx
  leaq 8(%rsi), %rsi
  xorl %edx, %edx⸩

/-- `ib_nest_frame__names:` (7 instructions). -/
def b32 : Program := ⸨prog|
ib_nest_frame__names:
  cmpq %rcx, %rdx
  jae ib_nest_frame__fkc
  movl 0(%rsi), %edi
  movl %edi, (%rax,%rdx,4)
  addq $8, %rsi
  addq $1, %rdx
  jmp ib_nest_frame__names⸩

/-- `ib_nest_frame__fkc:` (24 instructions). -/
def b33 : Program := ⸨prog|
ib_nest_frame__fkc:
  movq 16(%rbp), %rdi
  movl 4(%r13), %esi
  movq 8(%r13), %rdx
  movl 16(%r13), %ecx
  movq 32(%rbp), %r8
  movq 24(%rbp), %r9
  movq 0(%r9), %r9
  callq ib_family_key_checks
  movq 8(%rbp), %rax
  movq 0(%rax), %rdi
  movq 24(%rbp), %rax
  addq 0(%rax), %rdi
  shlq $5, %rdi
  addq $8, %rdi
  callq ib_alloc
  movq %rax, 40(%rbp)
  movq 8(%rbp), %rsi
  movq 0(%rsi), %rcx
  movq 24(%rbp), %rdx
  addq 0(%rdx), %rcx
  movq %rcx, 0(%rax)
  movq 0(%rsi), %rcx
  shlq $5, %rcx
  xorl %edx, %edx⸩

/-- `ib_nest_frame__copy:` (6 instructions). -/
def b34 : Program := ⸨prog|
ib_nest_frame__copy:
  cmpq %rcx, %rdx
  jae ib_nest_frame__fr
  movq 8(%rsi,%rdx), %rdi
  movq %rdi, 8(%rax,%rdx)
  addq $8, %rdx
  jmp ib_nest_frame__copy⸩

/-- `ib_nest_frame__fr:` (6 instructions). -/
def b35 : Program := ⸨prog|
ib_nest_frame__fr:
  leaq 8(%rax,%rcx), %r12
  movq 24(%rbp), %rax
  movq 0(%rax), %rcx
  movq %rcx, 64(%rbp)
  leaq 8(%rax), %rax
  movq %rax, 56(%rbp)⸩

/-- `ib_nest_frame__frl:` (20 instructions). -/
def b36 : Program := ⸨prog|
ib_nest_frame__frl:
  cmpq $0, 64(%rbp)
  je ib_nest_frame__ctors
  movq 56(%rbp), %rax
  movl 0(%rax), %edx
  movl %edx, 0(%r12)
  movl 4(%r13), %edx
  movl %edx, 4(%r12)
  movq 8(%r13), %rdx
  movq %rdx, 8(%r12)
  movl 16(%r13), %edx
  movq %rdx, 16(%r12)
  movl 16(%rbp), %edx
  movl %edx, 24(%r12)
  movl 4(%rax), %edi
  callq ib_pi_binders
  movl %ecx, 28(%r12)
  addq $32, %r12
  addq $8, 56(%rbp)
  subq $1, 64(%rbp)
  jmp ib_nest_frame__frl⸩

/-- `ib_nest_frame__ctors:` (13 instructions). -/
def b37 : Program := ⸨prog|
ib_nest_frame__ctors:
  movl 20(%r13), %edi
  movq 24(%rbp), %rsi
  callq ib_nest_group_ctors
  movq %rax, 48(%rbp)
  movq 24(%rbp), %rax
  movq 0(%rax), %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 56(%rbp)
  movq 24(%rbp), %rax
  leaq 8(%rax), %rax
  movq %rax, 64(%rbp)
  xorl %r12d, %r12d⸩

/-- `ib_nest_frame__holes:` (13 instructions). -/
def b38 : Program := ⸨prog|
ib_nest_frame__holes:
  movq 24(%rbp), %rax
  cmpq 0(%rax), %r12
  jae ib_nest_frame__outs
  movq 64(%rbp), %rax
  movl 4(%rax), %esi
  movq 16(%rbp), %rdi
  addq %r12, %rdi
  callq st_mk_fvar
  movq 56(%rbp), %rcx
  movl %eax, (%rcx,%r12,4)
  addq $8, 64(%rbp)
  addq $1, %r12
  jmp ib_nest_frame__holes⸩

/-- `ib_nest_frame__outs:` (50 instructions). -/
def b39 : Program := ⸨prog|
ib_nest_frame__outs:
  movq 48(%rbp), %rax
  movq 0(%rax), %rdi
  imulq $16, %rdi, %rdi
  callq ib_alloc
  movq %rax, 64(%rbp)
  leaq 72(%rbp), %r12
  movq %rbx, 0(%r12)
  movq 40(%rbp), %rax
  movq %rax, 8(%r12)
  movq 24(%rbp), %rax
  movq 0(%rax), %rcx
  movq 16(%rbp), %rax
  addq %rcx, %rax
  movq %rax, 16(%r12)
  movl 4(%r13), %eax
  movq %rax, 24(%r12)
  movq 8(%r13), %rax
  movq %rax, 32(%r12)
  movl 16(%r13), %eax
  movq %rax, 40(%r12)
  movq 32(%rbp), %rax
  movq %rax, 48(%r12)
  movq %rcx, 56(%r12)
  movq 56(%rbp), %rax
  movq %rax, 64(%r12)
  movq 0(%rbp), %rax
  movq %rax, 72(%r12)
  movq $0, 80(%r12)
  leaq 88(%r12), %rdx
  movq $1, 0(%rdx)
  movq 32(%r12), %rax
  movq %rax, 8(%rdx)
  movq 40(%r12), %rax
  movq %rax, 16(%rdx)
  movq 56(%rbp), %rax
  movq %rax, 24(%rdx)
  movq %rcx, 32(%rdx)
  movq %r12, %rdi
  movq 48(%rbp), %rax
  leaq 8(%rax), %rsi
  movq 0(%rax), %rdx
  movq 64(%rbp), %rcx
  callq ib_nest_ctors
  cmpq $0, 64(%rbx)
  je ib_nest_frame__ret
  movq %rbx, %rdi
  movq 16(%r12), %rsi
  movq 48(%rbp), %rdx
  movq 64(%rbp), %rcx
  callq ib_nest_frame_sorts⸩

/-- `ib_nest_frame__ret:` (6 instructions). -/
def b40 : Program := ⸨prog|
ib_nest_frame__ret:
  leaq 200(%rbp), %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_ctors:` (13 instructions). -/
def b41 : Program := ⸨prog|
ib_nest_ctors:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movq %rsp, %rbp
  movq %rdi, %rbx
  movq %rsi, %r13
  movq %rdx, 0(%rbp)
  movq %rcx, 8(%rbp)
  xorl %r12d, %r12d⸩

/-- `ib_nest_ctors__loop:` (16 instructions). -/
def b42 : Program := ⸨prog|
ib_nest_ctors__loop:
  cmpq 0(%rbp), %r12
  jae ib_nest_ctors__ret
  movq 16(%r13), %rax
  movl 0(%rax), %esi
  leaq 4(%rax), %rdi
  callq ib_name_nodup
  testl %eax, %eax
  je cl_reject
  movq 16(%r13), %rax
  movl 0(%rax), %edx
  leaq 4(%rax), %rdi
  movq 24(%rbx), %rcx
  movl 8(%r15,%rcx,4), %eax
  cmpq %rax, %rdx
  jbe ib_nest_ctors__min
  movq %rax, %rdx⸩

/-- `ib_nest_ctors__min:` (25 instructions). -/
def b43 : Program := ⸨prog|
ib_nest_ctors__min:
  leaq 16(%r15,%rcx,4), %rsi
  movl 4(%r13), %ecx
  callq inst_lparams
  movl %eax, %r8d
  movq 48(%rbx), %rdi
  movq 56(%rbx), %rsi
  movq 24(%rbx), %rdx
  leaq 88(%rbx), %rcx
  callq ib_nest_crest
  testl %eax, %eax
  je cl_reject
  movl %eax, %eax
  movq %rax, 16(%rbp)
  movl %eax, %edi
  xorl %esi, %esi
  movq 16(%rbx), %rdx
  callq infer
  movl %eax, %edi
  movq 16(%rbx), %rsi
  callq ensure_sort
  movq 72(%rbx), %rax
  cmpq $0, 80(%rbx)
  je ib_nest_ctors__fuel
  movl 16(%rbp), %edi
  callq ib_walk_fuel⸩

/-- `ib_nest_ctors__fuel:` (26 instructions). -/
def b44 : Program := ⸨prog|
ib_nest_ctors__fuel:
  movq %rax, 24(%rbp)
  movl 8(%r13), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 32(%rbp)
  movl 8(%r13), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 40(%rbp)
  movq %rbx, %rdi
  movq 24(%rbp), %rsi
  movl 8(%r13), %edx
  movl 16(%rbp), %ecx
  movq 32(%rbp), %r8
  movq 40(%rbp), %r9
  callq ib_nest_fields
  movl %eax, %eax
  movq %rax, 48(%rbp)
  movq 40(%rbp), %rdi
  movl 8(%r13), %esi
  movq 16(%rbx), %rdx
  movl %eax, %ecx
  callq ib_close_tele
  movl %eax, %eax
  movq %rax, 56(%rbp)
  movq $0, 64(%rbp)⸩

/-- `ib_nest_ctors__u4:` (12 instructions). -/
def b45 : Program := ⸨prog|
ib_nest_ctors__u4:
  movl 8(%r13), %eax
  movq 64(%rbp), %rdx
  cmpq %rax, %rdx
  jae ib_nest_ctors__res
  movq 32(%rbp), %rax
  cmpl $0, (%rax,%rdx,4)
  je ib_nest_ctors__u4n
  movl 56(%rbp), %edi
  xorl %esi, %esi
  callq ib_struct_used_later
  testl %eax, %eax
  jne cl_reject⸩

/-- `ib_nest_ctors__u4n:` (2 instructions). -/
def b46 : Program := ⸨prog|
ib_nest_ctors__u4n:
  addq $1, 64(%rbp)
  jmp ib_nest_ctors__u4⸩

/-- `ib_nest_ctors__res:` (19 instructions). -/
def b47 : Program := ⸨prog|
ib_nest_ctors__res:
  movl 48(%rbp), %edi
  callq spine_len
  movl %edx, %edx
  cmpb $2, 0(%r15,%rdx,4)
  jne cl_reject
  movq %rax, 64(%rbp)
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movl 48(%rbp), %edi
  movq %rsp, %rsi
  movq 64(%rbp), %rdx
  callq spine_fill
  movq $0, 24(%rbp)⸩

/-- `ib_nest_ctors__rocc:` (14 instructions). -/
def b48 : Program := ⸨prog|
ib_nest_ctors__rocc:
  movq 24(%rbp), %r8
  cmpq 64(%rbp), %r8
  jae ib_nest_ctors__nf
  movl (%rsp,%r8,4), %r8d
  movq 0(%rbx), %rax
  movq 8(%rax), %rdi
  movl 0(%rax), %esi
  movl 4(%rax), %edx
  movq 16(%rbx), %rcx
  callq ib_nest_occ
  testl %eax, %eax
  jne cl_reject
  addq $1, 24(%rbp)
  jmp ib_nest_ctors__rocc⸩

/-- `ib_nest_ctors__nf:` (16 instructions). -/
def b49 : Program := ⸨prog|
ib_nest_ctors__nf:
  movq %rbp, %rsp
  movq %rbx, %rdi
  movl 0(%r13), %esi
  movl 56(%rbp), %edx
  callq ib_nest_ctor_nf
  imulq $16, %r12, %rax
  addq 8(%rbp), %rax
  movl 56(%rbp), %ecx
  movl %ecx, 0(%rax)
  movl 8(%r13), %ecx
  movl %ecx, 4(%rax)
  movq 32(%rbp), %rcx
  movq %rcx, 8(%rax)
  addq $24, %r13
  addq $1, %r12
  jmp ib_nest_ctors__loop⸩

/-- `ib_nest_ctors__ret:` (6 instructions). -/
def b50 : Program := ⸨prog|
ib_nest_ctors__ret:
  leaq 72(%rbp), %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_nest_fields:` (15 instructions). -/
def b51 : Program := ⸨prog|
ib_nest_fields:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rsp, %rbp
  movq %rdi, %rbx
  movl %ecx, %r13d
  movq %rsi, 0(%rbp)
  movq %rdx, 8(%rbp)
  movq %r8, 16(%rbp)
  movq %r9, 24(%rbp)
  xorl %r12d, %r12d⸩

/-- `ib_nest_fields__loop:` (27 instructions). -/
def b52 : Program := ⸨prog|
ib_nest_fields__loop:
  cmpq 8(%rbp), %r12
  jae ib_nest_fields__done
  cmpb $7, 0(%r15,%r13,4)
  jne cl_reject
  movq 0(%rbx), %rdi
  movq 0(%rbp), %rsi
  movq 8(%rbx), %rdx
  movq 16(%rbx), %rcx
  addq %r12, %rcx
  xorl %r8d, %r8d
  movl 4(%r15,%r13,4), %r9d
  callq ib_nest_pos
  movq 16(%rbp), %rcx
  movl %eax, (%rcx,%r12,4)
  movq 24(%rbp), %rcx
  movl %edx, (%rcx,%r12,4)
  movq 16(%rbx), %rdi
  addq %r12, %rdi
  movl 4(%r15,%r13,4), %esi
  callq st_mk_fvar
  movl 8(%r15,%r13,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %r13d
  addq $1, %r12
  jmp ib_nest_fields__loop⸩

/-- `ib_nest_fields__done:` (7 instructions). -/
def b53 : Program := ⸨prog|
ib_nest_fields__done:
  movl %r13d, %eax
  leaq 40(%rbp), %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- The blocks of `ib_nest_pos` (184 instructions, 199 directives). -/
def fnIbNestPos : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14

/-- The blocks of `ib_nest_cont` (116 instructions, 124 directives). -/
def fnIbNestCont : Program := b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22

/-- The blocks of `ib_nest_cont_key` (48 instructions, 51 directives). -/
def fnIbNestContKey : Program := b23 ++ b24 ++ b25

/-- The blocks of `ib_nest_cont_new` (99 instructions, 104 directives). -/
def fnIbNestContNew : Program := b26 ++ b27 ++ b28 ++ b29 ++ b30

/-- The blocks of `ib_nest_frame` (170 instructions, 180 directives). -/
def fnIbNestFrame : Program := b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40

/-- The blocks of `ib_nest_ctors` (149 instructions, 159 directives). -/
def fnIbNestCtors : Program := b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50

/-- The blocks of `ib_nest_fields` (49 instructions, 52 directives). -/
def fnIbNestFields : Program := b51 ++ b52 ++ b53

/-- The whole file, in its order. -/
def code : Program := fnIbNestPos ++ fnIbNestCont ++ fnIbNestContKey ++ fnIbNestContNew ++ fnIbNestFrame ++ fnIbNestCtors ++ fnIbNestFields

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_nest_pos := by rfl

/-- `ib_nest_pos` is the 1. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_pos [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestPos k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_left.append_left.append_left.append_left.append_left⟩

/-- `ib_nest_cont_key` is the 3. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_cont_key [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestContKey k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_left.append_left.append_left.append_right⟩

/-- `ib_nest_cont_new` is the 4. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_cont_new [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestContNew k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_left.append_left.append_right⟩

/-- `ib_nest_frame` is the 5. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_frame [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestFrame k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_left.append_right⟩

/-- `ib_nest_ctors` is the 6. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_ctors [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestCtors k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_left.append_right⟩

/-- `ib_nest_fields` is the 7. of the 7 functions of the file: its blocks are placed
wherever the file is. (`++` is LEFT-associated, so `append_left` peels the last function off and
`append_right` takes the one in front of what is left; no re-association, which Lean cannot do by
`rfl` on a list of 869 directives.) -/
theorem at_ib_nest_fields [XHost] {k : Nat} (h : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) :
    ∃ k2, XInfixAt fnIbNestFields k2 := by
  rw [← code_eq_text] at h
  exact ⟨_, h.append_right⟩

end ConLecheX86.F2.Prove.F11.Nest.PosFileCode
