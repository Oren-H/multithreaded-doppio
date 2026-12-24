import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.RfvBCode

def b0 : Program := ⸨prog|
ib_replace_fvars_b:
  addl $1, 532(%r14)
  jb ib_replace_fvars_b__wrap⸩

def b1 : Program := ⸨prog|
ib_replace_fvars_b__run:
  pushq %rbx
  pushq %r12
  movq %rdi, %rbx
  xorl %r12d, %r12d
  cmpq $0, 0(%rbx)
  jne ib_replace_fvars_b__go
  movq 24(%rbx), %r12
  movq %r12, %rax
  shrq $32, %rax
  jne cl_exhausted⸩

def b2 : Program := ⸨prog|
ib_replace_fvars_b__go:
  movl %esi, %edi
  subq $8, %rsp
  callq ib_replace_fvars_go_b
  addq $8, %rsp
  popq %r12
  popq %rbx
  retq⸩

def b3 : Program := ⸨prog|
ib_replace_fvars_b__wrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp ib_replace_fvars_b__run⸩

def b4 : Program := ⸨prog|
ib_replace_fvars_go_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $2, %al
  je ib_replace_fvars_go_b__fvar
  cmpb $5, %al
  je ib_replace_fvars_go_b__memo
  cmpb $6, %al
  je ib_replace_fvars_go_b__memo
  cmpb $7, %al
  je ib_replace_fvars_go_b__memo
  cmpb $8, %al
  je ib_replace_fvars_go_b__memo
  cmpb $11, %al
  je ib_replace_fvars_go_b__memo
  movl %edi, %eax
  retq⸩

def b5 : Program := ⸨prog|
ib_replace_fvars_go_b__fvar:
  pushq %rdi
  movl 8(%r15,%rdi,4), %edi
  cmpl $536870912, %edi
  jae cl_exhausted
  callq ib_fv_map_at_b
  popq %rdi
  testl %eax, %eax
  jne ib_replace_fvars_go_b__ret
  movl %edi, %eax⸩

def b6 : Program := ⸨prog|
ib_replace_fvars_go_b__ret:
  retq⸩

def b7 : Program := ⸨prog|
ib_replace_fvars_go_b__memo:
  movq %r12, %rdx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  addq $10485760, %rcx
  cmpq %rdx, 0(%rcx)
  jne ib_replace_fvars_go_b__miss
  movl 532(%r14), %esi
  cmpl %esi, 8(%rcx)
  jne ib_replace_fvars_go_b__miss
  movl 12(%rcx), %eax
  retq⸩

def b8 : Program := ⸨prog|
ib_replace_fvars_go_b__miss:
  pushq %rdi
  pushq %rcx
  pushq %rdx
  pushq %rbp
  pushq %r13
  cmpb $8, %al
  je ib_replace_fvars_go_b__let
  cmpb $11, %al
  je ib_replace_fvars_go_b__proj
  movl 4(%r15,%rdi,4), %edi
  callq ib_replace_fvars_go_b
  movl %eax, %ebp
  movq 32(%rsp), %rdi
  movl 8(%r15,%rdi,4), %edi
  callq ib_replace_fvars_go_b
  movl %eax, %esi
  movl %ebp, %edi
  movq 32(%rsp), %rax
  movl 0(%r15,%rax,4), %eax
  cmpb $5, %al
  je ib_replace_fvars_go_b__app
  cmpb $6, %al
  je ib_replace_fvars_go_b__lam
  callq st_mk_pi
  jmp ib_replace_fvars_go_b__put⸩

def b9 : Program := ⸨prog|
ib_replace_fvars_go_b__app:
  callq st_mk_app
  jmp ib_replace_fvars_go_b__put⸩

def b10 : Program := ⸨prog|
ib_replace_fvars_go_b__lam:
  callq st_mk_lam
  jmp ib_replace_fvars_go_b__put⸩

def b11 : Program := ⸨prog|
ib_replace_fvars_go_b__let:
  movl 8(%r15,%rdi,4), %edi
  callq ib_replace_fvars_go_b
  movl %eax, %ebp
  movq 32(%rsp), %rdi
  movl 12(%r15,%rdi,4), %edi
  callq ib_replace_fvars_go_b
  movl %eax, %r13d
  movq 32(%rsp), %rdi
  movl 24(%r15,%rdi,4), %edi
  callq ib_replace_fvars_go_b
  movl %eax, %edx
  movl %ebp, %edi
  movl %r13d, %esi
  callq st_mk_let
  jmp ib_replace_fvars_go_b__put⸩

def b12 : Program := ⸨prog|
ib_replace_fvars_go_b__proj:
  movl 12(%r15,%rdi,4), %edi
  callq ib_replace_fvars_go_b
  movl %eax, %edx
  movq 32(%rsp), %rax
  movl 8(%r15,%rax,4), %edi
  movq 24(%r15,%rax,4), %rsi
  callq st_mk_proj⸩

def b13 : Program := ⸨prog|
ib_replace_fvars_go_b__put:
  popq %r13
  popq %rbp
  popq %rdx
  popq %rcx
  popq %rdi
  movq %rdx, 0(%rcx)
  movl 532(%r14), %esi
  movl %esi, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

def b14 : Program := ⸨prog|
ib_fv_map_at_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq 0(%rbx), %rax
  cmpq $1, %rax
  je ib_fv_map_at_b__key
  cmpq $2, %rax
  je ib_fv_map_at_b__erase
  cmpq $3, %rax
  je ib_fv_map_at_b__canon
  jmp ib_nest_hole_img_b⸩

def b15 : Program := ⸨prog|
ib_fv_map_at_b__key:
  movq 16(%rbx), %rcx
  cmpq %rcx, %rdi
  jae ib_fv_map_at_b__hole
  movq 8(%rbx), %rax
  movl (%rax,%rdi,4), %eax
  retq⸩

def b16 : Program := ⸨prog|
ib_fv_map_at_b__hole:
  subq %rcx, %rdi
  cmpq 32(%rbx), %rdi
  jae ib_fv_map_at_b__none
  movq 24(%rbx), %rax
  movl (%rax,%rdi,4), %eax
  retq⸩

def b17 : Program := ⸨prog|
ib_fv_map_at_b__canon:
  cmpq 16(%rbx), %rdi
  jae ib_fv_map_at_b__none
  movq 8(%rbx), %rax
  movl (%rax,%rdi,4), %eax
  retq⸩

def b18 : Program := ⸨prog|
ib_fv_map_at_b__none:
  xorl %eax, %eax
  retq⸩

def b19 : Program := ⸨prog|
ib_fv_map_at_b__erase:
  pushq %rdi
  callq st_mk_lzero
  movl %eax, %edi
  callq st_mk_sort
  movl %eax, %esi
  movq (%rsp), %rdi
  callq st_mk_fvar
  addq $8, %rsp
  retq⸩

def b20 : Program := ⸨prog|
ib_nest_hole_img_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbp
  pushq %r13
  pushq %r12
  movq %rdi, %rbp
  movq %r12, %r13⸩

def b21 : Program := ⸨prog|
ib_nest_hole_img_b__loop:
  movq 8(%rbx), %rcx
  movl 4(%rcx), %eax
  movl 0(%rcx), %edx
  addq %rdx, %rax
  testq %r13, %r13
  je ib_nest_hole_img_b__root
  leaq -1(%rax,%r13), %rax
  cmpq %rax, %rbp
  je ib_nest_hole_img_b__frame
  subq $1, %r13
  jmp ib_nest_hole_img_b__loop⸩

def b22 : Program := ⸨prog|
ib_nest_hole_img_b__root:
  movl 4(%rcx), %edx
  movq %rbp, %rax
  subq %rdx, %rax
  jb ib_nest_hole_img_b__none
  movl 0(%rcx), %edx
  cmpq %rdx, %rax
  jae ib_nest_hole_img_b__none
  movq 8(%rcx), %rdx
  movl (%rdx,%rax,4), %edi
  movl 60(%rcx), %esi
  callq st_mk_const
  movq 8(%rbx), %rcx
  movl %eax, %edi
  movq 32(%rcx), %rsi
  xorl %edx, %edx
  movl 4(%rcx), %ecx
  callq mk_app_n
  jmp ib_nest_hole_img_b__out⸩

def b23 : Program := ⸨prog|
ib_nest_hole_img_b__none:
  xorl %eax, %eax
  jmp ib_nest_hole_img_b__out⸩

def b24 : Program := ⸨prog|
ib_nest_hole_img_b__frame:
  subq $1, %r13
  movq 16(%rbx), %rax
  movq %r13, %rcx
  shlq $5, %rcx
  leaq 8(%rax,%rcx), %rbp
  movq 16(%rbp), %rcx
  leaq 15(,%rcx,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %r13, %r12
  xorl %r13d, %r13d⸩

def b25 : Program := ⸨prog|
ib_nest_hole_img_b__ds:
  cmpq 16(%rbp), %r13
  jae ib_nest_hole_img_b__dsdone
  movq 8(%rbp), %rax
  movl (%rax,%r13,4), %edi
  callq ib_replace_fvars_go_b
  movl %eax, (%rsp,%r13,4)
  addq $1, %r13
  jmp ib_nest_hole_img_b__ds⸩

def b26 : Program := ⸨prog|
ib_nest_hole_img_b__dsdone:
  movl 0(%rbp), %edi
  movl 4(%rbp), %esi
  callq st_mk_const
  movl %eax, %edi
  movq %rsp, %rsi
  xorl %edx, %edx
  movq 16(%rbp), %rcx
  callq mk_app_n
  movq 16(%rbp), %rcx
  leaq 15(,%rcx,4), %rcx
  andq $-16, %rcx
  addq %rcx, %rsp⸩

def b27 : Program := ⸨prog|
ib_nest_hole_img_b__out:
  popq %r12
  popq %r13
  popq %rbp
  retq⸩

def code : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++
  b23 ++ b24 ++ b25 ++ b26 ++ b27

end ConLecheX86.F2.Prove.F11.RfvBCode
