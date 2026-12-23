import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86Text.F2

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.Lazy

/-! ## The code (the text's blocks, in order) -/

/-- `lazy_delta:` (11 instructions). -/
def b0 : Program := ⸨prog|
lazy_delta:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  subq $80, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rcx, 0(%rsp)
  movq %r8, 8(%rsp)⸩

/-- `lazy_delta__iter:` (8 instructions). -/
def b1 : Program := ⸨prog|
lazy_delta__iter:
  subq $1, 64(%r14)
  jb cl_exhausted
  movl (%r15,%rbx,4), %r10d
  cmpb $5, %r10b
  jne lazy_delta__pa
  movl 4(%r15,%rbx,4), %eax
  cmpl 8476(%r14), %eax
  je lazy_delta__off⸩

/-- `lazy_delta__pb:` (6 instructions). -/
def b2 : Program := ⸨prog|
lazy_delta__pb:
  movl (%r15,%rbp,4), %r11d
  cmpb $5, %r11b
  jne lazy_delta__pb2
  movl 4(%r15,%rbp,4), %eax
  cmpl 8476(%r14), %eax
  jne lazy_delta__none⸩

/-- `lazy_delta__off:` (8 instructions). -/
def b3 : Program := ⸨prog|
lazy_delta__off:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  callq defeq_offset
  cmpl $2, %eax
  jne lazy_delta__out
  movl (%r15,%rbx,4), %r10d
  movl (%r15,%rbp,4), %r11d⸩

/-- `lazy_delta__none:` (5 instructions). -/
def b4 : Program := ⸨prog|
lazy_delta__none:
  cmpb $0, 1240(%r14)
  jne lazy_delta__fold_a
  orl %r11d, %r10d
  testl $256, %r10d
  jne lazy_delta__step⸩

/-- `lazy_delta__fold_a:` (16 instructions). -/
def b5 : Program := ⸨prog|
lazy_delta__fold_a:
  cmpb $5, (%r15,%rbx,4)
  jne lazy_delta__fold_b
  movl 4(%r15,%rbx,4), %eax
  cmpb $5, (%r15,%rax,4)
  jne lazy_delta__ra_one
  movl 4(%r15,%rax,4), %ecx
  cmpb $4, (%r15,%rcx,4)
  jne lazy_delta__fold_b
  movl 12(%r15,%rcx,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne lazy_delta__fold_b
  movl 8(%r15,%rcx,4), %edx
  movzbl 20(%r15,%rdx,4), %edx
  andl $31, %edx
  subl $8, %edx
  jbe lazy_delta__fold_b⸩

/-- `lazy_delta__ra_call:` (10 instructions). -/
def b6 : Program := ⸨prog|
lazy_delta__ra_call:
  movq %rbx, %rdi
  movq %r12, %rsi
  callq reduce_nat
  testq %rax, %rax
  je lazy_delta__fold_b
  movq %rax, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  callq defeq
  jmp lazy_delta__out⸩

/-- `lazy_delta__fold_b:` (16 instructions). -/
def b7 : Program := ⸨prog|
lazy_delta__fold_b:
  cmpb $5, (%r15,%rbp,4)
  jne lazy_delta__step
  movl 4(%r15,%rbp,4), %eax
  cmpb $5, (%r15,%rax,4)
  jne lazy_delta__rb_one
  movl 4(%r15,%rax,4), %ecx
  cmpb $4, (%r15,%rcx,4)
  jne lazy_delta__step
  movl 12(%r15,%rcx,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne lazy_delta__step
  movl 8(%r15,%rcx,4), %edx
  movzbl 20(%r15,%rdx,4), %edx
  andl $31, %edx
  subl $8, %edx
  jbe lazy_delta__step⸩

/-- `lazy_delta__rb_call:` (10 instructions). -/
def b8 : Program := ⸨prog|
lazy_delta__rb_call:
  movq %rbp, %rdi
  movq %r12, %rsi
  callq reduce_nat
  testq %rax, %rax
  je lazy_delta__step
  movq %rbx, %rdi
  movq %rax, %rsi
  movq %r12, %rdx
  callq defeq
  jmp lazy_delta__out⸩

/-- `lazy_delta__step:` (6 instructions). -/
def b9 : Program := ⸨prog|
lazy_delta__step:
  movq 0(%rsp), %rax
  testq %rax, %rax
  jne lazy_delta__s_ha_done
  movq %rbx, %rax
  cmpb $5, 0(%r15,%rax,4)
  jne lazy_delta__s_ha_done⸩

/-- `lazy_delta__s_ha:` (3 instructions). -/
def b10 : Program := ⸨prog|
lazy_delta__s_ha:
  movl 4(%r15,%rax,4), %eax
  cmpb $5, 0(%r15,%rax,4)
  je lazy_delta__s_ha⸩

/-- `lazy_delta__s_ha_done:` (18 instructions). -/
def b11 : Program := ⸨prog|
lazy_delta__s_ha_done:
  movq %rax, 0(%rsp)
  cmpb $4, 0(%r15,%rax,4)
  jne lazy_delta__s_hb_start
  movl 8(%r15,%rax,4), %edi
  movl 16(%r15,%rdi,4), %ecx
  testl %ecx, %ecx
  je lazy_delta__ef_a0
  movq 1248(%r14), %rdx
  movzwl (%rdx,%rcx,8), %esi
  cmpb $2, %sil
  jne lazy_delta__s_hb_start
  movl %esi, 24(%rsp)
  movq %rcx, 32(%rsp)
  movl 12(%rdx,%rcx,8), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rax,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta__s_hb_start⸩

/-- `lazy_delta__s_hby_start:` (6 instructions). -/
def b12 : Program := ⸨prog|
lazy_delta__s_hby_start:
  movq 8(%rsp), %rax
  testq %rax, %rax
  jne lazy_delta__s_hby_done
  movq %rbp, %rax
  cmpb $5, 0(%r15,%rax,4)
  jne lazy_delta__s_hby_done⸩

/-- `lazy_delta__s_hby:` (3 instructions). -/
def b13 : Program := ⸨prog|
lazy_delta__s_hby:
  movl 4(%r15,%rax,4), %eax
  cmpb $5, 0(%r15,%rax,4)
  je lazy_delta__s_hby⸩

/-- `lazy_delta__s_hby_done:` (18 instructions). -/
def b14 : Program := ⸨prog|
lazy_delta__s_hby_done:
  movq %rax, 8(%rsp)
  cmpb $4, 0(%r15,%rax,4)
  jne lazy_delta__s_a_unf
  movl 8(%r15,%rax,4), %edi
  movl 16(%r15,%rdi,4), %ecx
  testl %ecx, %ecx
  je lazy_delta__ef_b0
  movq 1248(%r14), %rdx
  movzwl (%rdx,%rcx,8), %esi
  cmpb $2, %sil
  jne lazy_delta__s_a_unf
  movl %esi, 48(%rsp)
  movq %rcx, 56(%rsp)
  movl 12(%rdx,%rcx,8), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rax,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta__s_a_unf⸩

/-- `lazy_delta__s_both:` (29 instructions). -/
def b15 : Program := ⸨prog|
lazy_delta__s_both:
  movl 48(%rsp), %eax
  movl 24(%rsp), %ecx
  cmpl %ecx, %eax
  jne lazy_delta__s_hdiff
  cmpb $2, 49(%rsp)
  jne lazy_delta__s_same
  movq 1248(%r14), %rdx
  movq 56(%rsp), %rax
  movq 24(%rdx,%rax,8), %rax
  movq 32(%rsp), %rcx
  movq 24(%rdx,%rcx,8), %rcx
  cmpq %rcx, %rax
  jb lazy_delta__s_ra
  ja lazy_delta__s_rb
  cmpb $5, 0(%r15,%rbx,4)
  jne lazy_delta__s_same
  cmpb $5, 0(%r15,%rbp,4)
  jne lazy_delta__s_same
  movq 0(%rsp), %rax
  movl 8(%r15,%rax,4), %eax
  movq 8(%rsp), %rcx
  cmpl 8(%r15,%rcx,4), %eax
  jne lazy_delta__s_same
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  callq defeq_spine
  testl %eax, %eax
  jne lazy_delta__s_eq⸩

/-- `lazy_delta__s_same:` (15 instructions). -/
def b16 : Program := ⸨prog|
lazy_delta__s_same:
  movl 0(%rsp), %eax
  cmpl 8(%rsp), %eax
  jne lazy_delta__s_same_u
  movq 32(%rsp), %rax
  movq 1248(%r14), %rcx
  movl 20(%rcx,%rax,8), %ecx
  cmpb $6, 0(%r15,%rcx,4)
  jne lazy_delta__s_same_u
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  callq proj_field
  cmpl $1, %eax
  je lazy_delta__s_eq
  jb lazy_delta__false⸩

/-- `lazy_delta__s_same_u:` (18 instructions). -/
def b17 : Program := ⸨prog|
lazy_delta__s_same_u:
  movq %rbx, %rdi
  movq %r12, %rdx
  movq $-1, %r10
  callq unfold_whnf_c
  testq %rax, %rax
  je lazy_delta__stop
  movq %rax, 64(%rsp)
  movq %rbp, %rdi
  movq %r12, %rdx
  movq $-1, %r10
  callq unfold_whnf_c
  testq %rax, %rax
  je lazy_delta__stop
  movq %rax, %rbp
  movq 64(%rsp), %rbx
  movq $0, 0(%rsp)
  movq $0, 8(%rsp)
  jmp lazy_delta__s_quick⸩

/-- `lazy_delta__s_ra:` (9 instructions). -/
def b18 : Program := ⸨prog|
lazy_delta__s_ra:
  movl $1, %r10d
  cmpb $2, 49(%rsp)
  jne lazy_delta__s_ta
  shlq $32, %r10
  movq 1248(%r14), %rdx
  movq 56(%rsp), %rax
  addq 24(%rdx,%rax,8), %r10
  jb lazy_delta__s_xa
  jmp lazy_delta__s_ta⸩

/-- `lazy_delta__s_na:` (1 instructions). -/
def b19 : Program := ⸨prog|
lazy_delta__s_na:
  xorl %r10d, %r10d⸩

/-- `lazy_delta__s_ta:` (10 instructions). -/
def b20 : Program := ⸨prog|
lazy_delta__s_ta:
  cmpb $5, (%r15,%rbp,4)
  jne lazy_delta__s_xa
  movq 8(%rsp), %rax
  cmpb $4, (%r15,%rax,4)
  jne lazy_delta__s_unfold_a
  cmpl 8476(%r14), %eax
  je lazy_delta__s_xa
  movl 8(%r15,%rax,4), %eax
  testb $24, 20(%r15,%rax,4)
  je lazy_delta__s_unfold_a⸩

/-- `lazy_delta__s_xa:` (1 instructions). -/
def b21 : Program := ⸨prog|
lazy_delta__s_xa:
  movq $-1, %r10⸩

/-- `lazy_delta__s_unfold_a:` (8 instructions). -/
def b22 : Program := ⸨prog|
lazy_delta__s_unfold_a:
  movq %rbx, %rdi
  movq %r12, %rdx
  callq unfold_whnf_c
  testq %rax, %rax
  je lazy_delta__stop
  movq %rax, %rbx
  movq $0, 0(%rsp)
  jmp lazy_delta__s_quick⸩

/-- `lazy_delta__s_rb:` (9 instructions). -/
def b23 : Program := ⸨prog|
lazy_delta__s_rb:
  movl $1, %r10d
  cmpb $2, 25(%rsp)
  jne lazy_delta__s_tb
  shlq $32, %r10
  movq 1248(%r14), %rdx
  movq 32(%rsp), %rax
  addq 24(%rdx,%rax,8), %r10
  jb lazy_delta__s_xb
  jmp lazy_delta__s_tb⸩

/-- `lazy_delta__s_nb:` (1 instructions). -/
def b24 : Program := ⸨prog|
lazy_delta__s_nb:
  xorl %r10d, %r10d⸩

/-- `lazy_delta__s_tb:` (10 instructions). -/
def b25 : Program := ⸨prog|
lazy_delta__s_tb:
  cmpb $5, (%r15,%rbx,4)
  jne lazy_delta__s_xb
  movq 0(%rsp), %rax
  cmpb $4, (%r15,%rax,4)
  jne lazy_delta__s_unfold_b
  cmpl 8476(%r14), %eax
  je lazy_delta__s_xb
  movl 8(%r15,%rax,4), %eax
  testb $24, 20(%r15,%rax,4)
  je lazy_delta__s_unfold_b⸩

/-- `lazy_delta__s_xb:` (1 instructions). -/
def b26 : Program := ⸨prog|
lazy_delta__s_xb:
  movq $-1, %r10⸩

/-- `lazy_delta__s_unfold_b:` (7 instructions). -/
def b27 : Program := ⸨prog|
lazy_delta__s_unfold_b:
  movq %rbp, %rdi
  movq %r12, %rdx
  callq unfold_whnf_c
  testq %rax, %rax
  je lazy_delta__stop
  movq %rax, %rbp
  movq $0, 8(%rsp)⸩

/-- `lazy_delta__s_quick:` (6 instructions). -/
def b28 : Program := ⸨prog|
lazy_delta__s_quick:
  cmpb $5, 0(%r15,%rbx,4)
  jne lazy_delta__s_qc
  cmpb $5, 0(%r15,%rbp,4)
  jne lazy_delta__s_qc
  cmpl %ebp, %ebx
  jne lazy_delta__iter⸩

/-- `lazy_delta__s_qc:` (9 instructions). -/
def b29 : Program := ⸨prog|
lazy_delta__s_qc:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  callq quick_defeq
  cmpl $1, %eax
  je lazy_delta__s_eq
  testl %eax, %eax
  je lazy_delta__false
  jmp lazy_delta__iter⸩

/-- `lazy_delta__s_eq:` (2 instructions). -/
def b30 : Program := ⸨prog|
lazy_delta__s_eq:
  movl $1, %eax
  jmp lazy_delta__out⸩

/-- `lazy_delta__s_hb_start:` (6 instructions). -/
def b31 : Program := ⸨prog|
lazy_delta__s_hb_start:
  movq 8(%rsp), %rax
  testq %rax, %rax
  jne lazy_delta__s_hb_done
  movq %rbp, %rax
  cmpb $5, 0(%r15,%rax,4)
  jne lazy_delta__s_hb_done⸩

/-- `lazy_delta__s_hb:` (3 instructions). -/
def b32 : Program := ⸨prog|
lazy_delta__s_hb:
  movl 4(%r15,%rax,4), %eax
  cmpb $5, 0(%r15,%rax,4)
  je lazy_delta__s_hb⸩

/-- `lazy_delta__s_hb_done:` (18 instructions). -/
def b33 : Program := ⸨prog|
lazy_delta__s_hb_done:
  movq %rax, 8(%rsp)
  cmpb $4, 0(%r15,%rax,4)
  jne lazy_delta__stop
  movl 8(%r15,%rax,4), %edi
  movl 16(%r15,%rdi,4), %ecx
  testl %ecx, %ecx
  je lazy_delta__ef_c0
  movq 1248(%r14), %rdx
  movzwl (%rdx,%rcx,8), %esi
  cmpb $2, %sil
  jne lazy_delta__stop
  movl %esi, 48(%rsp)
  movq %rcx, 56(%rsp)
  movl 12(%rdx,%rcx,8), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rax,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta__stop⸩

/-- `lazy_delta__s_dispatch:` (8 instructions). -/
def b34 : Program := ⸨prog|
lazy_delta__s_dispatch:
  movq %rbx, %rdi
  movq %rbp, %rsi
  callq str_of_list_expand
  testl %eax, %eax
  je lazy_delta__s_dproj
  movq %rax, %rbx
  movq $0, 0(%rsp)
  jmp lazy_delta__s_quick⸩

/-- `lazy_delta__s_dproj:` (12 instructions). -/
def b35 : Program := ⸨prog|
lazy_delta__s_dproj:
  movq 0(%rsp), %rax
  cmpb $11, 0(%r15,%rax,4)
  jne lazy_delta__s_nb
  movq %rbx, %rdi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  cmpl %eax, %ebx
  je lazy_delta__s_nb
  movq %rax, %rbx
  movq $0, 0(%rsp)
  jmp lazy_delta__s_quick⸩

/-- `lazy_delta__s_a_unf:` (8 instructions). -/
def b36 : Program := ⸨prog|
lazy_delta__s_a_unf:
  movq %rbp, %rdi
  movq %rbx, %rsi
  callq str_of_list_expand
  testl %eax, %eax
  je lazy_delta__s_aproj
  movq %rax, %rbp
  movq $0, 8(%rsp)
  jmp lazy_delta__s_quick⸩

/-- `lazy_delta__s_aproj:` (12 instructions). -/
def b37 : Program := ⸨prog|
lazy_delta__s_aproj:
  movq 8(%rsp), %rax
  cmpb $11, 0(%r15,%rax,4)
  jne lazy_delta__s_na
  movq %rbp, %rdi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  cmpl %eax, %ebp
  je lazy_delta__s_na
  movq %rax, %rbp
  movq $0, 8(%rsp)
  jmp lazy_delta__s_quick⸩

/-- `lazy_delta__stop:` (5 instructions). -/
def b38 : Program := ⸨prog|
lazy_delta__stop:
  movq 0(%rsp), %r8
  movq 8(%rsp), %r9
  movl %ebp, %edx
  movl %ebx, %edi
  movl $2, %eax⸩

/-- `lazy_delta__out:` (5 instructions). -/
def b39 : Program := ⸨prog|
lazy_delta__out:
  addq $80, %rsp
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `lazy_delta__pa:` (5 instructions). -/
def b40 : Program := ⸨prog|
lazy_delta__pa:
  cmpb $9, %r10b
  je lazy_delta__off
  cmpl 8472(%r14), %ebx
  jne lazy_delta__pb
  jmp lazy_delta__off⸩

/-- `lazy_delta__pb2:` (5 instructions). -/
def b41 : Program := ⸨prog|
lazy_delta__pb2:
  cmpb $9, %r11b
  je lazy_delta__off
  cmpl 8472(%r14), %ebp
  jne lazy_delta__none
  jmp lazy_delta__off⸩

/-- `lazy_delta__ef_a0:` (18 instructions). -/
def b42 : Program := ⸨prog|
lazy_delta__ef_a0:
  callq env_find
  testq %rax, %rax
  je lazy_delta__s_hb_start
  movzwl (%rax), %esi
  cmpb $2, %sil
  jne lazy_delta__s_hb_start
  movl %esi, 24(%rsp)
  movq %rax, %rcx
  subq 1248(%r14), %rcx
  sarq $3, %rcx
  movq %rcx, 32(%rsp)
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movq (%rsp), %rsi
  movl 12(%r15,%rsi,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta__s_hb_start
  jmp lazy_delta__s_hby_start⸩

/-- `lazy_delta__ef_b0:` (18 instructions). -/
def b43 : Program := ⸨prog|
lazy_delta__ef_b0:
  callq env_find
  testq %rax, %rax
  je lazy_delta__s_a_unf
  movzwl (%rax), %esi
  cmpb $2, %sil
  jne lazy_delta__s_a_unf
  movl %esi, 48(%rsp)
  movq %rax, %rcx
  subq 1248(%r14), %rcx
  sarq $3, %rcx
  movq %rcx, 56(%rsp)
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movq 8(%rsp), %rsi
  movl 12(%r15,%rsi,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta__s_a_unf
  jmp lazy_delta__s_both⸩

/-- `lazy_delta__ef_c0:` (18 instructions). -/
def b44 : Program := ⸨prog|
lazy_delta__ef_c0:
  callq env_find
  testq %rax, %rax
  je lazy_delta__stop
  movzwl (%rax), %esi
  cmpb $2, %sil
  jne lazy_delta__stop
  movl %esi, 48(%rsp)
  movq %rax, %rcx
  subq 1248(%r14), %rcx
  sarq $3, %rcx
  movq %rcx, 56(%rsp)
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movq 8(%rsp), %rsi
  movl 12(%r15,%rsi,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne lazy_delta__stop
  jmp lazy_delta__s_dispatch⸩

/-- `lazy_delta__s_hdiff:` (9 instructions). -/
def b45 : Program := ⸨prog|
lazy_delta__s_hdiff:
  cmpb $1, 49(%rsp)
  je lazy_delta__s_rb
  cmpb $1, 25(%rsp)
  je lazy_delta__s_ra
  cmpb $2, 49(%rsp)
  je lazy_delta__s_rb
  cmpb $2, 25(%rsp)
  je lazy_delta__s_ra
  jmp lazy_delta__s_same⸩

/-- `lazy_delta__false:` (2 instructions). -/
def b46 : Program := ⸨prog|
lazy_delta__false:
  xorl %eax, %eax
  jmp lazy_delta__out⸩

/-- `lazy_delta__ra_one:` (11 instructions). -/
def b47 : Program := ⸨prog|
lazy_delta__ra_one:
  cmpb $4, (%r15,%rax,4)
  jne lazy_delta__fold_b
  movl 12(%r15,%rax,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne lazy_delta__fold_b
  movl 8(%r15,%rax,4), %edx
  cmpl 8212(%r14), %edx
  je lazy_delta__ra_call
  cmpl 8596(%r14), %edx
  jne lazy_delta__fold_b
  jmp lazy_delta__ra_call⸩

/-- `lazy_delta__rb_one:` (11 instructions). -/
def b48 : Program := ⸨prog|
lazy_delta__rb_one:
  cmpb $4, (%r15,%rax,4)
  jne lazy_delta__step
  movl 12(%r15,%rax,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne lazy_delta__step
  movl 8(%r15,%rax,4), %edx
  cmpl 8212(%r14), %edx
  je lazy_delta__rb_call
  cmpl 8596(%r14), %edx
  jne lazy_delta__step
  jmp lazy_delta__rb_call⸩

/-- The text of the routine: its blocks in order. -/
def code : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++
  b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++
  b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48

set_option maxRecDepth 100000 in
/-- The blocks are the text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.lazy_delta := by rfl

end ConLecheX86.F2.Prove.F7.Lazy
