import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F10.HoistC16

/-- `pr_hoist:` (27 instructions). -/
def b0 : Program := ⸨prog|
pr_hoist:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $632, %rsp
  movq 1200(%r14), %rax
  movq %rax, 0(%rsp)
  movq 1088(%r14), %rcx
  movq %rcx, 256(%rsp)
  cmpq $5, %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  ja cl_exhausted
  movq 1096(%r14), %rdx
  cmpq %rdx, %rcx
  ja cl_exhausted
  movq 1120(%r14), %rdx
  movq %rdx, 32(%rsp)
  movq 1128(%r14), %rsi
  cmpq %rsi, %rdx
  ja cl_exhausted
  movq 1192(%r14), %rsi
  movq %rsi, 8(%rsp)
  movq 1080(%r14), %rsi
  movq %rsi, 16(%rsp)
  movq 1112(%r14), %rsi
  movq %rsi, 24(%rsp)⸩

/-- `pr_hoist__carve:` (5 instructions). -/
def b1 : Program := ⸨prog|
pr_hoist__carve:
  shrq $2, %rdx
  leaq 1(%rax,%rdx), %rdx
  addq %rdx, %rdx
  movl $1024, %esi
  movl $10, %edi⸩

/-- `pr_hoist__cap:` (5 instructions). -/
def b2 : Program := ⸨prog|
pr_hoist__cap:
  cmpq %rdx, %rsi
  jae pr_hoist__cap_done
  addq %rsi, %rsi
  addl $1, %edi
  jmp pr_hoist__cap⸩

/-- `pr_hoist__cap_done:` (21 instructions). -/
def b3 : Program := ⸨prog|
pr_hoist__cap_done:
  leaq -1(%rsi), %rcx
  movq %rcx, 48(%rsp)
  movl $64, %ecx
  subl %edi, %ecx
  movq %rcx, 56(%rsp)
  movq %rsi, %rcx
  shrq %rcx
  movq %rcx, 72(%rsp)
  movq $0, 64(%rsp)
  shlq $3, %rsi
  leaq 7(,%rax,4), %r8
  andq $-8, %r8
  leaq (%rsi,%r8,2), %r9
  movq 2160(%r14), %r10
  cmpq %r10, %r9
  ja cl_exhausted
  subq %r9, %r10
  cmpq $16384, %r10
  jb cl_exhausted
  movl $1024, %ecx
  movl $10, %edi⸩

/-- `pr_hoist__vcap:` (9 instructions). -/
def b4 : Program := ⸨prog|
pr_hoist__vcap:
  cmpq $67108864, %rcx
  je pr_hoist__vcap_done
  movq %rcx, %rdx
  shlq $5, %rdx
  cmpq %r10, %rdx
  ja pr_hoist__vcap_done
  addq %rcx, %rcx
  addl $1, %edi
  jmp pr_hoist__vcap⸩

/-- `pr_hoist__vcap_done:` (30 instructions). -/
def b5 : Program := ⸨prog|
pr_hoist__vcap_done:
  leaq -1(%rcx), %rdx
  movq %rdx, 88(%rsp)
  movl $64, %edx
  subl %edi, %edx
  movq %rdx, 96(%rsp)
  movq %rcx, %rdx
  shrq %rdx
  movq %rdx, 104(%rsp)
  shlq $3, %rcx
  subq %rcx, %r10
  shrq $2, %r10
  movq %r10, 136(%rsp)
  movq 1608(%r14), %rdx
  movq %rdx, 40(%rsp)
  addq %rsi, %rdx
  movq %rdx, 112(%rsp)
  addq %r8, %rdx
  movq %rdx, 120(%rsp)
  addq %r8, %rdx
  movq %rdx, 80(%rsp)
  addq %rcx, %rdx
  movq %rdx, 128(%rsp)
  leaq (%rdx,%r10,4), %rdx
  movq %rdx, 624(%rsp)
  movq $0, 144(%rsp)
  movq $0, 152(%rsp)
  movq $0, 160(%rsp)
  movq $0, 168(%rsp)
  movq $0, 176(%rsp)
  xorl %ecx, %ecx⸩

/-- `pr_hoist__fp0:` (5 instructions). -/
def b6 : Program := ⸨prog|
pr_hoist__fp0:
  cmpl $15, %ecx
  je pr_hoist__h1
  movq $0, 264(%rsp,%rcx,8)
  addl $1, %ecx
  jmp pr_hoist__fp0⸩

/-- `pr_hoist__h1:` (2 instructions). -/
def b7 : Program := ⸨prog|
pr_hoist__h1:
  movq 40(%rsp), %r12
  xorl %ebx, %ebx⸩

/-- `pr_hoist__h1_rec:` (27 instructions). -/
def b8 : Program := ⸨prog|
pr_hoist__h1_rec:
  cmpq 0(%rsp), %rbx
  je pr_hoist__h2
  movq 8(%rsp), %rax
  movl (%rax,%rbx,4), %ecx
  cmpq 256(%rsp), %rcx
  jae cl_exhausted
  shlq $5, %rcx
  addq 16(%rsp), %rcx
  movq %rcx, %rbp
  movzbl (%rbp), %eax
  cmpl $6, %eax
  je pr_hoist__h1_ind
  movl 8(%rbp), %edx
  movzbl 20(%r15,%rdx,4), %eax
  andl $31, %eax
  subl $8, %eax
  cmpl $14, %eax
  ja pr_hoist__n1_ix
  cmpb $2, (%rbp)
  jne pr_hoist__n1_fp
  movq 144(%rsp), %rcx
  cmpq $15, %rcx
  je cl_decline
  movq %rbx, 384(%rsp,%rcx,8)
  movq %rax, 504(%rsp,%rcx,8)
  addq $1, %rcx
  movq %rcx, 144(%rsp)⸩

/-- `pr_hoist__n1_fp:` (4 instructions). -/
def b9 : Program := ⸨prog|
pr_hoist__n1_fp:
  cmpq $0, 264(%rsp,%rax,8)
  jne pr_hoist__n1_ix
  leaq 1(%rbx), %rsi
  movq %rsi, 264(%rsp,%rax,8)⸩

/-- `pr_hoist__n1_ix:` (6 instructions). -/
def b10 : Program := ⸨prog|
pr_hoist__n1_ix:
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  movq %rax, %r10
  orq $1, %r10
  movq 56(%rsp), %rcx
  shrq %cl, %rax⸩

/-- `pr_hoist__n1_probe:` (8 instructions). -/
def b11 : Program := ⸨prog|
pr_hoist__n1_probe:
  movq (%r12,%rax,8), %rsi
  testq %rsi, %rsi
  je pr_hoist__n1_ins
  cmpl %edx, %esi
  je pr_hoist__h1_next
  addq %r10, %rax
  andq 48(%rsp), %rax
  jmp pr_hoist__n1_probe⸩

/-- `pr_hoist__n1_ins:` (10 instructions). -/
def b12 : Program := ⸨prog|
pr_hoist__n1_ins:
  movq 64(%rsp), %rsi
  cmpq 72(%rsp), %rsi
  je cl_exhausted
  addq $1, %rsi
  movq %rsi, 64(%rsp)
  leaq 1(%rbx), %rsi
  shlq $32, %rsi
  orq %rdx, %rsi
  movq %rsi, (%r12,%rax,8)
  jmp pr_hoist__h1_next⸩

/-- `pr_hoist__h1_ind:` (18 instructions). -/
def b13 : Program := ⸨prog|
pr_hoist__h1_ind:
  movq 24(%rbp), %rcx
  movq 32(%rsp), %r8
  cmpq %r8, %rcx
  jae cl_exhausted
  subq %rcx, %r8
  subq $1, %r8
  movq 24(%rsp), %rbp
  leaq (%rbp,%rcx,8), %rbp
  movq (%rbp), %rdx
  movzwl %dx, %r13d
  movq %rdx, %rax
  shrq $16, %rax
  movzwl %ax, %eax
  addq %rax, %r13
  shrq $32, %rdx
  movzwl %dx, %edx
  addq %rdx, %r13
  addq $8, %rbp⸩

/-- `pr_hoist__h1_mem:` (14 instructions). -/
def b14 : Program := ⸨prog|
pr_hoist__h1_mem:
  testq %r13, %r13
  je pr_hoist__h1_next
  cmpq $4, %r8
  jb cl_exhausted
  movl 8(%rbp), %edx
  movzbl 20(%r15,%rdx,4), %eax
  andl $31, %eax
  subl $8, %eax
  cmpl $14, %eax
  ja pr_hoist__n2_ix
  cmpq $0, 264(%rsp,%rax,8)
  jne pr_hoist__n2_ix
  leaq 1(%rbx), %rsi
  movq %rsi, 264(%rsp,%rax,8)⸩

/-- `pr_hoist__n2_ix:` (6 instructions). -/
def b15 : Program := ⸨prog|
pr_hoist__n2_ix:
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  movq %rax, %r10
  orq $1, %r10
  movq 56(%rsp), %rcx
  shrq %cl, %rax⸩

/-- `pr_hoist__n2_probe:` (8 instructions). -/
def b16 : Program := ⸨prog|
pr_hoist__n2_probe:
  movq (%r12,%rax,8), %rsi
  testq %rsi, %rsi
  je pr_hoist__n2_ins
  cmpl %edx, %esi
  je pr_hoist__h1_step
  addq %r10, %rax
  andq 48(%rsp), %rax
  jmp pr_hoist__n2_probe⸩

/-- `pr_hoist__n2_ins:` (9 instructions). -/
def b17 : Program := ⸨prog|
pr_hoist__n2_ins:
  movq 64(%rsp), %rsi
  cmpq 72(%rsp), %rsi
  je cl_exhausted
  addq $1, %rsi
  movq %rsi, 64(%rsp)
  leaq 1(%rbx), %rsi
  shlq $32, %rsi
  orq %rdx, %rsi
  movq %rsi, (%r12,%rax,8)⸩

/-- `pr_hoist__h1_step:` (5 instructions). -/
def b18 : Program := ⸨prog|
pr_hoist__h1_step:
  movl $4, %eax
  cmpb $3, (%rbp)
  jne pr_hoist__h1_adv
  movl 20(%rbp), %ecx
  leaq (%rax,%rcx,2), %rax⸩

/-- `pr_hoist__h1_adv:` (6 instructions). -/
def b19 : Program := ⸨prog|
pr_hoist__h1_adv:
  cmpq %rax, %r8
  jb cl_exhausted
  subq %rax, %r8
  leaq (%rbp,%rax,8), %rbp
  subq $1, %r13
  jmp pr_hoist__h1_mem⸩

/-- `pr_hoist__h1_next:` (2 instructions). -/
def b20 : Program := ⸨prog|
pr_hoist__h1_next:
  addq $1, %rbx
  jmp pr_hoist__h1_rec⸩

/-- `pr_hoist__h2:` (4 instructions). -/
def b21 : Program := ⸨prog|
pr_hoist__h2:
  cmpq $0, 144(%rsp)
  je pr_hoist__ret
  movq 128(%rsp), %r12
  movq $0, 240(%rsp)⸩

/-- `pr_hoist__h2_op:` (5 instructions). -/
def b22 : Program := ⸨prog|
pr_hoist__h2_op:
  movq 240(%rsp), %rax
  cmpq 144(%rsp), %rax
  je pr_hoist__h3
  movq 384(%rsp,%rax,8), %rbx
  movq $0, 248(%rsp)⸩

/-- `pr_hoist__h2_g:` (25 instructions). -/
def b23 : Program := ⸨prog|
pr_hoist__h2_g:
  movq 240(%rsp), %rax
  movq 504(%rsp,%rax,8), %rax
  leaq pr_hoist__deps(%rip), %rcx
  leaq (%rcx,%rax,8), %rcx
  movzbl (%rcx), %edx
  movq 248(%rsp), %rsi
  cmpq %rdx, %rsi
  je pr_hoist__h2_opnext
  movzbl 1(%rcx,%rsi), %eax
  addq $1, %rsi
  movq %rsi, 248(%rsp)
  movq 264(%rsp,%rax,8), %rax
  testq %rax, %rax
  je pr_hoist__h2_g
  subq $1, %rax
  cmpq %rbx, %rax
  jbe pr_hoist__h2_g
  movq 136(%rsp), %rcx
  testq %rcx, %rcx
  je cl_exhausted
  subq $1, %rcx
  movq %rcx, 136(%rsp)
  movl %eax, (%r12)
  addq $4, %r12
  addq $1, 168(%rsp)⸩

/-- `pr_hoist__dfs:` (13 instructions). -/
def b24 : Program := ⸨prog|
pr_hoist__dfs:
  cmpq $0, 168(%rsp)
  je pr_hoist__h2_g
  subq $4, %r12
  movl (%r12), %ebp
  subq $1, 168(%rsp)
  addq $1, 136(%rsp)
  movq 112(%rsp), %rcx
  movl (%rcx,%rbp,4), %eax
  testl %eax, %eax
  je pr_hoist__dfs_set
  subl $1, %eax
  cmpq %rbx, %rax
  jbe pr_hoist__dfs⸩

/-- `pr_hoist__dfs_set:` (27 instructions). -/
def b25 : Program := ⸨prog|
pr_hoist__dfs_set:
  leal 1(%rbx), %eax
  movl %eax, (%rcx,%rbp,4)
  movq 240(%rsp), %rcx
  movl $1, %eax
  shlq %cl, %rax
  orq %rax, 160(%rsp)
  addq $1, 152(%rsp)
  movq $0, 184(%rsp)
  movq 624(%rsp), %r13
  movq 8(%rsp), %rax
  movl (%rax,%rbp,4), %eax
  shlq $5, %rax
  addq 16(%rsp), %rax
  movzbl (%rax), %ecx
  movq $0, 192(%rsp)
  cmpl $5, %ecx
  je pr_hoist__root
  cmpl $6, %ecx
  je pr_hoist__root_ind
  movq $1, 192(%rsp)
  leaq 16(%rax), %rdx
  movq %rdx, 200(%rsp)
  movq $1, 208(%rsp)
  cmpl $1, %ecx
  je pr_hoist__root
  movq $2, 208(%rsp)
  jmp pr_hoist__root⸩

/-- `pr_hoist__root_ind:` (23 instructions). -/
def b26 : Program := ⸨prog|
pr_hoist__root_ind:
  movq 24(%rax), %rcx
  movq 32(%rsp), %rdx
  cmpq %rdx, %rcx
  jae cl_exhausted
  subq %rcx, %rdx
  subq $1, %rdx
  movq %rdx, 232(%rsp)
  movq 24(%rsp), %rax
  leaq (%rax,%rcx,8), %rax
  movq (%rax), %rdx
  movzwl %dx, %esi
  movq %rdx, %rcx
  shrq $16, %rcx
  movzwl %cx, %ecx
  addq %rcx, %rsi
  shrq $32, %rdx
  movzwl %dx, %edx
  addq %rdx, %rsi
  movq %rsi, 208(%rsp)
  addq $8, %rax
  movq %rax, 200(%rsp)
  movq $0, 216(%rsp)
  movq $2, 192(%rsp)⸩

/-- `pr_hoist__root:` (18 instructions). -/
def b27 : Program := ⸨prog|
pr_hoist__root:
  movq 192(%rsp), %rax
  cmpq $1, %rax
  je pr_hoist__root_flat
  cmpq $2, %rax
  jne pr_hoist__dfs
  movq 200(%rsp), %rax
  movq 216(%rsp), %rdx
  testq %rdx, %rdx
  jne pr_hoist__root_rule
  cmpq $0, 208(%rsp)
  je pr_hoist__dfs
  movq 232(%rsp), %r8
  cmpq $4, %r8
  jb cl_exhausted
  xorl %ecx, %ecx
  cmpb $3, (%rax)
  jne pr_hoist__root_nr
  movl 20(%rax), %ecx⸩

/-- `pr_hoist__root_nr:` (12 instructions). -/
def b28 : Program := ⸨prog|
pr_hoist__root_nr:
  movq %rcx, 224(%rsp)
  leaq 4(,%rcx,2), %rdx
  cmpq %rdx, %r8
  jb cl_exhausted
  movl 16(%rax), %edi
  testq %rcx, %rcx
  jne pr_hoist__root_r1
  subq %rdx, 232(%rsp)
  leaq (%rax,%rdx,8), %rax
  movq %rax, 200(%rsp)
  subq $1, 208(%rsp)
  jmp pr_hoist__wpush_root⸩

/-- `pr_hoist__root_r1:` (2 instructions). -/
def b29 : Program := ⸨prog|
pr_hoist__root_r1:
  movq $1, 216(%rsp)
  jmp pr_hoist__wpush_root⸩

/-- `pr_hoist__root_rule:` (15 instructions). -/
def b30 : Program := ⸨prog|
pr_hoist__root_rule:
  leaq -1(%rdx), %rcx
  shlq $4, %rcx
  movl 40(%rax,%rcx), %edi
  addq $1, %rdx
  movq %rdx, 216(%rsp)
  cmpq 224(%rsp), %rdx
  jbe pr_hoist__wpush_root
  movq 224(%rsp), %rcx
  leaq 4(,%rcx,2), %rdx
  subq %rdx, 232(%rsp)
  leaq (%rax,%rdx,8), %rax
  movq %rax, 200(%rsp)
  subq $1, 208(%rsp)
  movq $0, 216(%rsp)
  jmp pr_hoist__wpush_root⸩

/-- `pr_hoist__root_flat:` (7 instructions). -/
def b31 : Program := ⸨prog|
pr_hoist__root_flat:
  cmpq $0, 208(%rsp)
  je pr_hoist__dfs
  movq 200(%rsp), %rax
  movl (%rax), %edi
  addq $4, %rax
  movq %rax, 200(%rsp)
  subq $1, 208(%rsp)⸩

/-- `pr_hoist__wpush_root:` (8 instructions). -/
def b32 : Program := ⸨prog|
pr_hoist__wpush_root:
  movq 136(%rsp), %rcx
  testq %rcx, %rcx
  je cl_exhausted
  subq $1, %rcx
  movq %rcx, 136(%rsp)
  subq $4, %r13
  movl %edi, (%r13)
  addq $1, 176(%rsp)⸩

/-- `pr_hoist__wl:` (14 instructions). -/
def b33 : Program := ⸨prog|
pr_hoist__wl:
  cmpq $0, 176(%rsp)
  je pr_hoist__root
  movl (%r13), %edx
  addq $4, %r13
  subq $1, 176(%rsp)
  addq $1, 136(%rsp)
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  movq %rax, %r10
  orq $1, %r10
  movq 96(%rsp), %rcx
  shrq %cl, %rax
  movq 80(%rsp), %r8
  movq 152(%rsp), %r9⸩

/-- `pr_hoist__vprobe:` (10 instructions). -/
def b34 : Program := ⸨prog|
pr_hoist__vprobe:
  movq (%r8,%rax,8), %rsi
  movq %rsi, %rdi
  shrq $32, %rdi
  cmpq %r9, %rdi
  jne pr_hoist__vins
  cmpl %edx, %esi
  je pr_hoist__wl
  addq %r10, %rax
  andq 88(%rsp), %rax
  jmp pr_hoist__vprobe⸩

/-- `pr_hoist__vins:` (25 instructions). -/
def b35 : Program := ⸨prog|
pr_hoist__vins:
  movq 184(%rsp), %rsi
  cmpq 104(%rsp), %rsi
  je cl_exhausted
  addq $1, %rsi
  movq %rsi, 184(%rsp)
  movq %r9, %rsi
  shlq $32, %rsi
  orq %rdx, %rsi
  movq %rsi, (%r8,%rax,8)
  movzbl (%r15,%rdx,4), %eax
  cmpl $5, %eax
  je pr_hoist__v_app
  cmpl $4, %eax
  je pr_hoist__v_const
  cmpl $6, %eax
  je pr_hoist__v_bind
  cmpl $7, %eax
  je pr_hoist__v_bind
  cmpl $8, %eax
  je pr_hoist__v_let
  cmpl $11, %eax
  je pr_hoist__v_proj
  cmpl $2, %eax
  je pr_hoist__v_fvar
  jmp pr_hoist__wl⸩

/-- `pr_hoist__v_app:` (0 instructions). -/
def b36 : Program := ⸨prog|
pr_hoist__v_app:
  ⸩

/-- `pr_hoist__v_bind:` (12 instructions). -/
def b37 : Program := ⸨prog|
pr_hoist__v_bind:
  movq 136(%rsp), %rcx
  cmpq $2, %rcx
  jb cl_exhausted
  subq $2, %rcx
  movq %rcx, 136(%rsp)
  movl 8(%r15,%rdx,4), %eax
  movl %eax, -4(%r13)
  movl 4(%r15,%rdx,4), %eax
  movl %eax, -8(%r13)
  subq $8, %r13
  addq $2, 176(%rsp)
  jmp pr_hoist__wl⸩

/-- `pr_hoist__v_let:` (14 instructions). -/
def b38 : Program := ⸨prog|
pr_hoist__v_let:
  movq 136(%rsp), %rcx
  cmpq $3, %rcx
  jb cl_exhausted
  subq $3, %rcx
  movq %rcx, 136(%rsp)
  movl 24(%r15,%rdx,4), %eax
  movl %eax, -4(%r13)
  movl 12(%r15,%rdx,4), %eax
  movl %eax, -8(%r13)
  movl 8(%r15,%rdx,4), %eax
  movl %eax, -12(%r13)
  subq $12, %r13
  addq $3, 176(%rsp)
  jmp pr_hoist__wl⸩

/-- `pr_hoist__v_fvar:` (2 instructions). -/
def b39 : Program := ⸨prog|
pr_hoist__v_fvar:
  movl 12(%r15,%rdx,4), %edi
  jmp pr_hoist__wpush_one⸩

/-- `pr_hoist__v_proj:` (4 instructions). -/
def b40 : Program := ⸨prog|
pr_hoist__v_proj:
  movl 12(%r15,%rdx,4), %edi
  movl 8(%r15,%rdx,4), %edx
  movl $1, %r11d
  jmp pr_hoist__emit⸩

/-- `pr_hoist__v_const:` (2 instructions). -/
def b41 : Program := ⸨prog|
pr_hoist__v_const:
  movl 8(%r15,%rdx,4), %edx
  xorl %r11d, %r11d⸩

/-- `pr_hoist__emit:` (7 instructions). -/
def b42 : Program := ⸨prog|
pr_hoist__emit:
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  movq %rax, %r10
  orq $1, %r10
  movq 56(%rsp), %rcx
  shrq %cl, %rax
  movq 40(%rsp), %r8⸩

/-- `pr_hoist__eprobe:` (8 instructions). -/
def b43 : Program := ⸨prog|
pr_hoist__eprobe:
  movq (%r8,%rax,8), %rsi
  testq %rsi, %rsi
  je pr_hoist__emit_done
  cmpl %edx, %esi
  je pr_hoist__emit_found
  addq %r10, %rax
  andq 48(%rsp), %rax
  jmp pr_hoist__eprobe⸩

/-- `pr_hoist__emit_found:` (14 instructions). -/
def b44 : Program := ⸨prog|
pr_hoist__emit_found:
  shrq $32, %rsi
  subq $1, %rsi
  cmpq %rbx, %rsi
  jbe pr_hoist__emit_done
  cmpq %rbp, %rsi
  je pr_hoist__emit_done
  movq 136(%rsp), %rcx
  testq %rcx, %rcx
  je cl_exhausted
  subq $1, %rcx
  movq %rcx, 136(%rsp)
  movl %esi, (%r12)
  addq $4, %r12
  addq $1, 168(%rsp)⸩

/-- `pr_hoist__emit_done:` (2 instructions). -/
def b45 : Program := ⸨prog|
pr_hoist__emit_done:
  testl %r11d, %r11d
  je pr_hoist__wl⸩

/-- `pr_hoist__wpush_one:` (9 instructions). -/
def b46 : Program := ⸨prog|
pr_hoist__wpush_one:
  movq 136(%rsp), %rcx
  testq %rcx, %rcx
  je cl_exhausted
  subq $1, %rcx
  movq %rcx, 136(%rsp)
  subq $4, %r13
  movl %edi, (%r13)
  addq $1, 176(%rsp)
  jmp pr_hoist__wl⸩

/-- `pr_hoist__h2_opnext:` (2 instructions). -/
def b47 : Program := ⸨prog|
pr_hoist__h2_opnext:
  addq $1, 240(%rsp)
  jmp pr_hoist__h2_op⸩

/-- `pr_hoist__h3:` (6 instructions). -/
def b48 : Program := ⸨prog|
pr_hoist__h3:
  cmpq $0, 160(%rsp)
  je pr_hoist__ret
  movq 8(%rsp), %rsi
  movq 120(%rsp), %rdi
  movq 0(%rsp), %rdx
  xorl %ecx, %ecx⸩

/-- `pr_hoist__copy:` (6 instructions). -/
def b49 : Program := ⸨prog|
pr_hoist__copy:
  cmpq %rdx, %rcx
  je pr_hoist__merge
  movl (%rsi,%rcx,4), %eax
  movl %eax, (%rdi,%rcx,4)
  addq $1, %rcx
  jmp pr_hoist__copy⸩

/-- `pr_hoist__merge:` (4 instructions). -/
def b50 : Program := ⸨prog|
pr_hoist__merge:
  movq 112(%rsp), %r8
  xorl %ebx, %ebx
  xorl %ebp, %ebp
  xorl %r12d, %r12d⸩

/-- `pr_hoist__m_p:` (14 instructions). -/
def b51 : Program := ⸨prog|
pr_hoist__m_p:
  cmpq %rdx, %rbx
  je pr_hoist__ret
  cmpq 144(%rsp), %r12
  je pr_hoist__m_self
  cmpq 384(%rsp,%r12,8), %rbx
  jne pr_hoist__m_self
  movq 160(%rsp), %rax
  movl %r12d, %ecx
  shrq %cl, %rax
  addq $1, %r12
  testl $1, %eax
  je pr_hoist__m_self
  leaq 1(%rbx), %r9
  leal 1(%rbx), %r10d⸩

/-- `pr_hoist__m_q:` (7 instructions). -/
def b52 : Program := ⸨prog|
pr_hoist__m_q:
  cmpq %rdx, %r9
  je pr_hoist__m_self
  cmpl (%r8,%r9,4), %r10d
  jne pr_hoist__m_qnext
  movl (%rdi,%r9,4), %eax
  movl %eax, (%rsi,%rbp,4)
  addq $1, %rbp⸩

/-- `pr_hoist__m_qnext:` (2 instructions). -/
def b53 : Program := ⸨prog|
pr_hoist__m_qnext:
  addq $1, %r9
  jmp pr_hoist__m_q⸩

/-- `pr_hoist__m_self:` (5 instructions). -/
def b54 : Program := ⸨prog|
pr_hoist__m_self:
  cmpl $0, (%r8,%rbx,4)
  jne pr_hoist__m_pnext
  movl (%rdi,%rbx,4), %eax
  movl %eax, (%rsi,%rbp,4)
  addq $1, %rbp⸩

/-- `pr_hoist__m_pnext:` (2 instructions). -/
def b55 : Program := ⸨prog|
pr_hoist__m_pnext:
  addq $1, %rbx
  jmp pr_hoist__m_p⸩

/-- `pr_hoist__ret:` (6 instructions). -/
def b56 : Program := ⸨prog|
pr_hoist__ret:
  addq $632, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56

end ConLecheX86.F2.Prove.F10.HoistC16
