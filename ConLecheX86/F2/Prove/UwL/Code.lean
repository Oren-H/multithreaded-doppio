import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.UwL.Code

/-- `unfold_whnf_c:` (12 instructions). -/
def u0 : Program := ⸨prog|
unfold_whnf_c:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdx
  movl %edi, %ebx
  movl %edi, %edx
  xorl %r12d, %r12d
  cmpb $5, 0(%r15,%rdx,4)
  jne unfold_whnf_c__sl_done
  subq $1104, %rsp
  leaq 1024(%rsp), %r9⸩

/-- `unfold_whnf_c__w2:` (13 instructions). -/
def u1 : Program := ⸨prog|
unfold_whnf_c__w2:
  movl 8(%r15,%rdx,4), %eax
  movl %eax, -4(%r9)
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne unfold_whnf_c__w_one
  movl 8(%r15,%rdx,4), %eax
  movl %eax, -8(%r9)
  movl 4(%r15,%rdx,4), %edx
  subq $8, %r9
  cmpq %rsp, %r9
  je unfold_whnf_c__w_back
  cmpb $5, 0(%r15,%rdx,4)
  je unfold_whnf_c__w2⸩

/-- `unfold_whnf_c__w_done:` (22 instructions). -/
def u2 : Program := ⸨prog|
unfold_whnf_c__w_done:
  leaq 1024(%rsp), %r12
  subq %r9, %r12
  shrq $2, %r12
  movl %edx, %ebp
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je unfold_whnf_c__w_back
  movl 28(%r15,%rbp,4), %eax
  testl %eax, %eax
  je unfold_whnf_c__w_raw
  movl %eax, %ebp
  cmpb $6, (%r15,%rbp,4)
  jne unfold_whnf_c__w_back
  subq $2, 64(%r14)
  jb cl_exhausted
  leaq 95(,%r12,4), %rcx
  andq $-16, %rcx
  movq %rcx, %r13
  subq $1104, %rcx
  subq %rcx, %rsp
  jmp unfold_whnf_c__lbody⸩

/-- `unfold_whnf_c__w_one:` (2 instructions). -/
def u3 : Program := ⸨prog|
unfold_whnf_c__w_one:
  subq $4, %r9
  jmp unfold_whnf_c__w_done⸩

/-- `unfold_whnf_c__w_back:` (3 instructions). -/
def u4 : Program := ⸨prog|
unfold_whnf_c__w_back:
  addq $1104, %rsp
  movl %ebx, %edx
  xorl %r12d, %r12d⸩

/-- `unfold_whnf_c__sl_loop:` (7 instructions). -/
def u5 : Program := ⸨prog|
unfold_whnf_c__sl_loop:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne unfold_whnf_c__sl_one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %r12
  cmpb $5, 0(%r15,%rdx,4)
  je unfold_whnf_c__sl_loop⸩

/-- `unfold_whnf_c__sl_done:` (5 instructions). -/
def u6 : Program := ⸨prog|
unfold_whnf_c__sl_done:
  movl %edx, %ebp
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je unfold_whnf_c__ef0⸩

/-- `unfold_whnf_c__ef_k:` (6 instructions). -/
def u7 : Program := ⸨prog|
unfold_whnf_c__ef_k:
  movl 28(%r15,%rbp,4), %eax
  testl %eax, %eax
  jne unfold_whnf_c__cv_k
  movl %ebp, %edi
  callq const_val_at
  movq $-1, %r10⸩

/-- `unfold_whnf_c__cv_k:` (12 instructions). -/
def u8 : Program := ⸨prog|
unfold_whnf_c__cv_k:
  movl %eax, %ebp
  testq %r12, %r12
  je unfold_whnf_c__tail_v
  cmpb $6, (%r15,%rbp,4)
  je unfold_whnf_c__lam
  leaq 15(,%r12,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

/-- `unfold_whnf_c__buf:` (13 instructions). -/
def u9 : Program := ⸨prog|
unfold_whnf_c__buf:
  subq %rcx, %rsp
  movq %rcx, %r13
  movl %ebx, %edi
  movq %rsp, %rsi
  movq %r12, %rdx
  callq spine_fill
  movl %ebp, %edi
  movq %rsp, %rsi
  xorl %edx, %edx
  movq %r12, %rcx
  callq mk_app_n
  addq %r13, %rsp
  jmp unfold_whnf_c__tail_v⸩

/-- `unfold_whnf_c__lam:` (9 instructions). -/
def u10 : Program := ⸨prog|
unfold_whnf_c__lam:
  subq $2, 64(%r14)
  jb cl_exhausted
  leaq 95(,%r12,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

/-- `unfold_whnf_c__buf_lam:` (8 instructions). -/
def u11 : Program := ⸨prog|
unfold_whnf_c__buf_lam:
  subq %rcx, %rsp
  movq %rcx, %r13
  movl %ebx, %edi
  leaq -80(%rsp,%r13), %rsi
  leaq 0(,%r12,4), %rdx
  subq %rdx, %rsi
  movq %rsi, %r9
  movq %r12, %rdx⸩

/-- `unfold_whnf_c__wm2f2l:` (5 instructions). -/
def u12 : Program := ⸨prog|
unfold_whnf_c__wm2f2l:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne unfold_whnf_c__wm2f2l⸩

/-- `unfold_whnf_c__lbody:` (6 instructions). -/
def u13 : Program := ⸨prog|
unfold_whnf_c__lbody:
  movl 8(%r15,%rbp,4), %edi
  movl $1, %esi
  subq %r12, %rsi
  je unfold_whnf_c__peel_end
  cmpb $6, (%r15,%rdi,4)
  jne unfold_whnf_c__peel_end⸩

/-- `unfold_whnf_c__peel:` (5 instructions). -/
def u14 : Program := ⸨prog|
unfold_whnf_c__peel:
  movl 8(%r15,%rdi,4), %edi
  addq $1, %rsi
  je unfold_whnf_c__peel_end
  cmpb $6, (%r15,%rdi,4)
  je unfold_whnf_c__peel⸩

/-- `unfold_whnf_c__peel_end:` (4 instructions). -/
def u15 : Program := ⸨prog|
unfold_whnf_c__peel_end:
  addq %r12, %rsi
  cmpb $5, (%r15,%rdi,4)
  jne unfold_whnf_c__inst
  movl 4(%r15,%rdi,4), %eax⸩

/-- `unfold_whnf_c__look:` (4 instructions). -/
def u16 : Program := ⸨prog|
unfold_whnf_c__look:
  cmpb $5, (%r15,%rax,4)
  jne unfold_whnf_c__look_h
  movl 4(%r15,%rax,4), %eax
  jmp unfold_whnf_c__look⸩

/-- `unfold_whnf_c__look_h:` (9 instructions). -/
def u17 : Program := ⸨prog|
unfold_whnf_c__look_h:
  cmpb $4, (%r15,%rax,4)
  jne unfold_whnf_c__look_o
  movl 8(%r15,%rax,4), %ecx
  movl 16(%r15,%rcx,4), %ecx
  testl %ecx, %ecx
  je unfold_whnf_c__inst
  movq 1248(%r14), %rdx
  cmpb $6, (%rdx,%rcx,8)
  jne unfold_whnf_c__look_d⸩

/-- `unfold_whnf_c__look_go:` (19 instructions). -/
def u18 : Program := ⸨prog|
unfold_whnf_c__look_go:
  cmpw $0, 2(%r15,%rbx,4)
  jne unfold_whnf_c__inst
  cmpw $0, 2(%r15,%rbp,4)
  jne unfold_whnf_c__inst
  movq %rdi, -80(%rsp,%r13)
  movq %rsi, -72(%rsp,%r13)
  movq %r9, -64(%rsp,%r13)
  movq %rsi, %rdx
  movq %r9, %rsi
  movq %r12, %rcx
  movq 0(%rsp,%r13), %r8
  xorl %r11d, %r11d
  callq wm_core
  testl %eax, %eax
  jne unfold_whnf_c__core
  movq -80(%rsp,%r13), %rdi
  movq -72(%rsp,%r13), %rsi
  movq -64(%rsp,%r13), %r9
  jmp unfold_whnf_c__inst⸩

/-- `unfold_whnf_c__look_o:` (2 instructions). -/
def u18o : Program := ⸨prog|
unfold_whnf_c__look_o:
  cmpb $6, (%r15,%rax,4)
  je unfold_whnf_c__look_go⸩

/-- `unfold_whnf_c__inst:` (7 instructions). -/
def u19 : Program := ⸨prog|
unfold_whnf_c__inst:
  movq %rsi, %rdx
  leaq (%r9,%rsi,4), %rsi
  xorl %ecx, %ecx
  cmpw $0, 2(%r15,%rbx,4)
  movq %rdx, %rbx
  jne unfold_whnf_c__beta_open
  callq inst_rev_range_c⸩

/-- `unfold_whnf_c__beta_put:` (the label alone). -/
def u19o : Program := ⸨prog|
unfold_whnf_c__beta_put:⸩

/-- `unfold_whnf_c__insted:` (3 instructions). -/
def u20 : Program := ⸨prog|
unfold_whnf_c__insted:
  subq %r12, %rbx
  je unfold_whnf_c__lam_free
  leaq -80(%rsp,%r13), %rbp⸩

/-- `unfold_whnf_c__mk:` (5 instructions). -/
def u21 : Program := ⸨prog|
unfold_whnf_c__mk:
  movl %eax, %edi
  movl (%rbp,%rbx,4), %esi
  callq st_mk_app
  addq $1, %rbx
  jne unfold_whnf_c__mk⸩

/-- `unfold_whnf_c__lam_free:` (1 instructions). -/
def u22 : Program := ⸨prog|
unfold_whnf_c__lam_free:
  addq %r13, %rsp⸩

/-- `unfold_whnf_c__tail_v:` (1 instructions). -/
def u23 : Program := ⸨prog|
unfold_whnf_c__tail_v:
  movl %eax, %edi⸩

/-- `unfold_whnf_c__tail:` (7 instructions). -/
def u24 : Program := ⸨prog|
unfold_whnf_c__tail:
  movl $1, %esi
  popq %rdx
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp whnf_core⸩

/-- `unfold_whnf_c__beta_open:` (2 instructions). -/
def u24o : Program := ⸨prog|
unfold_whnf_c__beta_open:
  callq inst_rev_range_m
  jmp unfold_whnf_c__beta_put⸩

/-- `unfold_whnf_c__core:` (7 instructions). -/
def u25 : Program := ⸨prog|
unfold_whnf_c__core:
  addq %r13, %rsp
  popq %rdx
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `unfold_whnf_c__look_d:` (16 instructions). -/
def u26 : Program := ⸨prog|
unfold_whnf_c__look_d:
  leaq (%rdx,%rcx,8), %r8
  cmpb $2, (%r8)
  jne unfold_whnf_c__inst
  movl 8(%r15,%rax,4), %ecx
  testb $24, 20(%r15,%rcx,4)
  jne unfold_whnf_c__inst
  movzbl 1(%r8), %eax
  movl $1, %ecx
  cmpl $1, %eax
  je unfold_whnf_c__look_ab
  cmpl $2, %eax
  jne unfold_whnf_c__look_c
  movl $1, %ecx
  shlq $32, %rcx
  addq 24(%r8), %rcx
  jmp unfold_whnf_c__look_c⸩

/-- `unfold_whnf_c__look_ab:` (2 instructions). -/
def u27 : Program := ⸨prog|
unfold_whnf_c__look_ab:
  movl $2, %ecx
  shlq $32, %rcx⸩

/-- `unfold_whnf_c__look_c:` (3 instructions). -/
def u28 : Program := ⸨prog|
unfold_whnf_c__look_c:
  cmpq %r10, %rcx
  jbe unfold_whnf_c__inst
  jmp unfold_whnf_c__look_go⸩

/-- `unfold_whnf_c__w_raw:` (22 instructions). -/
def u29 : Program := ⸨prog|
unfold_whnf_c__w_raw:
  movl 16(%r15,%rdi,4), %ecx
  movq 1248(%r14), %r8
  leaq (%r8,%rcx,8), %r8
  movl 20(%r8), %ebp
  cmpb $6, (%r15,%rbp,4)
  jne unfold_whnf_c__w_back
  testl $512, (%r15,%rbp,4)
  je unfold_whnf_c__w_back
  cmpw $0, 2(%r15,%rbp,4)
  jne unfold_whnf_c__w_back
  cmpw $0, 2(%r15,%rbx,4)
  jne unfold_whnf_c__w_back
  imulq $-1640531535, %rdx, %rcx
  shrq $13, %rcx
  andq $65528, %rcx
  addq %r14, %rcx
  cmpl %edx, 2785280(%rcx)
  jne unfold_whnf_c__w_first
  cmpl $3, 2785284(%rcx)
  jae unfold_whnf_c__w_back
  addl $1, 2785284(%rcx)
  jmp unfold_whnf_c__w_go⸩

/-- `unfold_whnf_c__w_first:` (2 instructions). -/
def u30 : Program := ⸨prog|
unfold_whnf_c__w_first:
  movl %edx, 2785280(%rcx)
  movl $1, 2785284(%rcx)⸩

/-- `unfold_whnf_c__w_go:` (14 instructions). -/
def u31 : Program := ⸨prog|
unfold_whnf_c__w_go:
  subq $2, 64(%r14)
  jb cl_exhausted
  leaq 95(,%r12,4), %rcx
  andq $-16, %rcx
  movq %rcx, %r13
  subq $1104, %rcx
  subq %rcx, %rsp
  movq %rdx, -56(%rsp,%r13)
  movl 8(%r15,%rbp,4), %edi
  movl $1, %esi
  subq %r12, %rsi
  je unfold_whnf_c__r_peel_end
  cmpb $6, (%r15,%rdi,4)
  jne unfold_whnf_c__r_peel_end⸩

/-- `unfold_whnf_c__r_peel:` (5 instructions). -/
def u32 : Program := ⸨prog|
unfold_whnf_c__r_peel:
  movl 8(%r15,%rdi,4), %edi
  addq $1, %rsi
  je unfold_whnf_c__r_peel_end
  cmpb $6, (%r15,%rdi,4)
  je unfold_whnf_c__r_peel⸩

/-- `unfold_whnf_c__r_peel_end:` (4 instructions). -/
def u33 : Program := ⸨prog|
unfold_whnf_c__r_peel_end:
  addq %r12, %rsi
  cmpb $5, (%r15,%rdi,4)
  jne unfold_whnf_c__r_inst
  movl 4(%r15,%rdi,4), %eax⸩

/-- `unfold_whnf_c__r_look:` (4 instructions). -/
def u34 : Program := ⸨prog|
unfold_whnf_c__r_look:
  cmpb $5, (%r15,%rax,4)
  jne unfold_whnf_c__r_look_h
  movl 4(%r15,%rax,4), %eax
  jmp unfold_whnf_c__r_look⸩

/-- `unfold_whnf_c__r_look_h:` (9 instructions). -/
def u35 : Program := ⸨prog|
unfold_whnf_c__r_look_h:
  cmpb $4, (%r15,%rax,4)
  jne unfold_whnf_c__r_look_o
  movl 8(%r15,%rax,4), %ecx
  movl 16(%r15,%rcx,4), %ecx
  testl %ecx, %ecx
  je unfold_whnf_c__r_inst
  movq 1248(%r14), %rdx
  cmpb $6, (%rdx,%rcx,8)
  jne unfold_whnf_c__r_look_d⸩

/-- `unfold_whnf_c__r_look_go:` (15 instructions). -/
def u36 : Program := ⸨prog|
unfold_whnf_c__r_look_go:
  movq %rdi, -80(%rsp,%r13)
  movq %rsi, -72(%rsp,%r13)
  movq %r9, -64(%rsp,%r13)
  movq %rsi, %rdx
  movq %r9, %rsi
  movq %r12, %rcx
  movq 0(%rsp,%r13), %r8
  movq -56(%rsp,%r13), %r11
  callq wm_core
  testl %eax, %eax
  jne unfold_whnf_c__core
  movq -80(%rsp,%r13), %rdi
  movq -72(%rsp,%r13), %rsi
  movq -64(%rsp,%r13), %r9
  jmp unfold_whnf_c__r_inst⸩

/-- `unfold_whnf_c__r_look_o:` (2 instructions). -/
def u36o : Program := ⸨prog|
unfold_whnf_c__r_look_o:
  cmpb $6, (%r15,%rax,4)
  je unfold_whnf_c__r_look_go⸩

/-- `unfold_whnf_c__r_inst:` (6 instructions). -/
def u37 : Program := ⸨prog|
unfold_whnf_c__r_inst:
  movq %rsi, %rbx
  movq %rsi, %rdx
  leaq (%r9,%rsi,4), %rsi
  movq -56(%rsp,%r13), %rcx
  callq inst_lr
  jmp unfold_whnf_c__insted⸩

/-- `unfold_whnf_c__r_look_d:` (16 instructions). -/
def u38 : Program := ⸨prog|
unfold_whnf_c__r_look_d:
  leaq (%rdx,%rcx,8), %r8
  cmpb $2, (%r8)
  jne unfold_whnf_c__r_inst
  movl 8(%r15,%rax,4), %ecx
  testb $24, 20(%r15,%rcx,4)
  jne unfold_whnf_c__r_inst
  movzbl 1(%r8), %eax
  movl $1, %ecx
  cmpl $1, %eax
  je unfold_whnf_c__r_look_ab
  cmpl $2, %eax
  jne unfold_whnf_c__r_look_c
  movl $1, %ecx
  shlq $32, %rcx
  addq 24(%r8), %rcx
  jmp unfold_whnf_c__r_look_c⸩

/-- `unfold_whnf_c__r_look_ab:` (2 instructions). -/
def u39 : Program := ⸨prog|
unfold_whnf_c__r_look_ab:
  movl $2, %ecx
  shlq $32, %rcx⸩

/-- `unfold_whnf_c__r_look_c:` (3 instructions). -/
def u40 : Program := ⸨prog|
unfold_whnf_c__r_look_c:
  cmpq %r10, %rcx
  jbe unfold_whnf_c__r_inst
  jmp unfold_whnf_c__r_look_go⸩

/-- `unfold_whnf_c__none:` (7 instructions). -/
def u41 : Program := ⸨prog|
unfold_whnf_c__none:
  xorl %eax, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `unfold_whnf_c__sl_one:` (2 instructions). -/
def u42 : Program := ⸨prog|
unfold_whnf_c__sl_one:
  addq $1, %r12
  jmp unfold_whnf_c__sl_done⸩

/-- `unfold_whnf_c__ef0:` (4 instructions). -/
def u43 : Program := ⸨prog|
unfold_whnf_c__ef0:
  callq env_find
  testq %rax, %rax
  je unfold_whnf_c__none
  jmp unfold_whnf_c__ef_k⸩

/-- `unfold_whnf_c` (337 instructions). -/
def code : Program :=
  u0 ++ u1 ++ u2 ++ u3 ++ u4 ++ u5 ++ u6 ++ u7 ++ u8 ++ u9 ++ u10 ++ u11 ++ u12 ++ u13 ++ u14 ++ u15 ++ u16 ++ u17 ++ u18 ++ u18o ++ u19 ++ u19o ++ u20 ++ u21 ++ u22 ++ u23 ++ u24 ++ u24o ++ u25 ++ u26 ++ u27 ++ u28 ++ u29 ++ u30 ++ u31 ++ u32 ++ u33 ++ u34 ++ u35 ++ u36 ++ u36o ++ u37 ++ u38 ++ u39 ++ u40 ++ u41 ++ u42 ++ u43

end ConLecheX86.F2.Prove.UwL.Code
