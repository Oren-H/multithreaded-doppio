import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

/-- `whnf_core:` (13 instructions). -/
def c0 : Program := ⸨prog|
whnf_core:
  subq $2, 64(%r14)
  jb cl_exhausted
  movzbl (%r15,%rdi,4), %eax
  cmpl $5, %eax
  je whnf_core__fa
  cmpl $11, %eax
  je whnf_core__eproj
  cmpl $8, %eax
  je whnf_core__slow
  cmpl $1, %eax
  je whnf_core__slow
  movl %edi, %eax
  retq⸩

/-- `whnf_core__fa:` (3 instructions). -/
def c0a : Program := ⸨prog|
whnf_core__fa:
  movq %rdx, %r9
  movl %edi, %edx
  xorl %eax, %eax⸩

/-- `whnf_core__fa_loop:` (7 instructions). -/
def c0b : Program := ⸨prog|
whnf_core__fa_loop:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne whnf_core__fa_one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %rax
  cmpb $5, 0(%r15,%rdx,4)
  je whnf_core__fa_loop⸩

/-- `whnf_core__fa_head:` (11 instructions). -/
def c0d : Program := ⸨prog|
whnf_core__fa_head:
  cmpb $4, 0(%r15,%rdx,4)
  jne whnf_core__fa_np
  movl 8(%r15,%rdx,4), %r8d
  movl 16(%r15,%r8,4), %r10d
  testl %r10d, %r10d
  je whnf_core__fa_slow
  movq 1248(%r14), %r11
  cmpb $6, 0(%r11,%r10,8)
  je whnf_core__fa_slow
  movl %edi, %eax
  retq⸩

/-- `whnf_core__fa_one:` (12 instructions). -/
def c0c : Program := ⸨prog|
whnf_core__fa_one:
  leaq 1(%rax), %rax
  cmpb $4, 0(%r15,%rdx,4)
  jne whnf_core__fa_np
  movl 8(%r15,%rdx,4), %r8d
  movl 16(%r15,%r8,4), %r10d
  testl %r10d, %r10d
  je whnf_core__fa_slow
  movq 1248(%r14), %r11
  cmpb $6, 0(%r11,%r10,8)
  je whnf_core__fa_slow
  movl %edi, %eax
  retq⸩

/-- `whnf_core__fa_np:` (5 instructions). -/
def c0n : Program := ⸨prog|
whnf_core__fa_np:
  testl %esi, %esi
  je whnf_core__fa_slow
  cmpb $11, 0(%r15,%rdx,4)
  jne whnf_core__fa_slow
  movl 12(%r15,%rdx,4), %ecx⸩

/-- `whnf_core__fa_np_walk:` (2 instructions). -/
def c0nw : Program := ⸨prog|
whnf_core__fa_np_walk:
  cmpb $5, 0(%r15,%rcx,4)
  jne whnf_core__fa_np_head⸩

/-- `whnf_core__fa_np_walk_l:` (3 instructions). -/
def c0nwl : Program := ⸨prog|
whnf_core__fa_np_walk_l:
  movl 4(%r15,%rcx,4), %ecx
  cmpb $5, 0(%r15,%rcx,4)
  je whnf_core__fa_np_walk_l⸩

/-- `whnf_core__fa_np_head:` (18 instructions). -/
def c0nh : Program := ⸨prog|
whnf_core__fa_np_head:
  cmpb $4, 0(%r15,%rcx,4)
  jne whnf_core__fa_slow
  movl 8(%r15,%rcx,4), %r8d
  movl 16(%r15,%r8,4), %r10d
  testl %r10d, %r10d
  je whnf_core__fa_slow
  movq 1248(%r14), %r11
  cmpb $5, 0(%r11,%r10,8)
  je whnf_core__fa_slow
  cmpb $6, 0(%r11,%r10,8)
  je whnf_core__fa_slow
  subq $4, 64(%r14)
  jb cl_exhausted
  leaq -160(%rsp), %r8
  cmpq 56(%r14), %r8
  jb cl_exhausted
  movl %edi, %eax
  retq⸩

/-- `whnf_core__fa_slow:` (15 instructions). -/
def c0e : Program := ⸨prog|
whnf_core__fa_slow:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $88, %rsp
  movq %rsp, %rbp
  movq $0, 80(%rbp)
  movq %r9, 0(%rbp)
  movl %esi, %esi
  movq %rsi, 8(%rbp)
  movl %edi, %ebx
  xorl %r12d, %r12d
  jmp whnf_core__app_k⸩

/-- `whnf_core__eproj:` (5 instructions). -/
def c0g : Program := ⸨prog|
whnf_core__eproj:
  testl %esi, %esi
  je whnf_core__slow_proj
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 12(%r15,%rdi,4), %ecx⸩

/-- `whnf_core__eps_walk:` (2 instructions). -/
def c0gw : Program := ⸨prog|
whnf_core__eps_walk:
  cmpb $5, 0(%r15,%rcx,4)
  jne whnf_core__eps_head⸩

/-- `whnf_core__eps_walk_l:` (3 instructions). -/
def c0gwl : Program := ⸨prog|
whnf_core__eps_walk_l:
  movl 4(%r15,%rcx,4), %ecx
  cmpb $5, 0(%r15,%rcx,4)
  je whnf_core__eps_walk_l⸩

/-- `whnf_core__eps_head:` (18 instructions). -/
def c0gh : Program := ⸨prog|
whnf_core__eps_head:
  cmpb $4, 0(%r15,%rcx,4)
  jne whnf_core__eps_try
  movl 8(%r15,%rcx,4), %r8d
  movl 16(%r15,%r8,4), %r10d
  testl %r10d, %r10d
  je whnf_core__eps_try
  movq 1248(%r14), %r11
  cmpb $5, 0(%r11,%r10,8)
  je whnf_core__eps_try
  cmpb $6, 0(%r11,%r10,8)
  je whnf_core__eps_try
  subq $2, 64(%r14)
  jb cl_exhausted
  leaq -32(%rsp), %r8
  cmpq 56(%r14), %r8
  jb cl_exhausted
  movl %edi, %eax
  retq⸩

/-- `whnf_core__eps_try:` (19 instructions). -/
def c0gt : Program := ⸨prog|
whnf_core__eps_try:
  pushq %rbx
  subq $16, %rsp
  movq %rdx, 0(%rsp)
  movl %esi, 8(%rsp)
  movl %edi, %ebx
  movl 12(%r15,%rdi,4), %edi
  movl $1, %esi
  callq whnf_core
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  movq 0(%rsp), %rcx
  callq reduce_proj
  testq %rax, %rax
  jne whnf_core__eproj_more
  movl %ebx, %eax
  addq $16, %rsp
  popq %rbx
  retq⸩

/-- `whnf_core__eproj_more:` (15 instructions). -/
def c0h : Program := ⸨prog|
whnf_core__eproj_more:
  movq 0(%rsp), %rdx
  movl 8(%rsp), %esi
  addq $16, %rsp
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $88, %rsp
  movq %rsp, %rbp
  movq $0, 80(%rbp)
  movq %rdx, 0(%rbp)
  movl %esi, %esi
  movq %rsi, 8(%rbp)
  movl %eax, %ebx
  xorl %r12d, %r12d
  jmp whnf_core__loop⸩

def c0f : Program := ⸨prog|
whnf_core__slow_proj:
  cmpb $0, 1240(%r14)
  jne whnf_core__sp_frame
  movl 20(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne whnf_core__sp_kept⸩

def c0fa : Program := ⸨prog|
whnf_core__sp_frame:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $88, %rsp
  movq %rsp, %rbp
  movq $0, 80(%rbp)
  movq %rdx, 0(%rbp)
  movl %esi, %esi
  movq %rsi, 8(%rbp)
  movl %edi, %ebx
  xorl %r12d, %r12d
  cmpb $0, 1240(%r14)
  je whnf_core__proj_kw_miss
  jmp whnf_core__proj⸩

def c0fk : Program := ⸨prog|
whnf_core__sp_kept:
  retq⸩

/-- `whnf_core__app_sl_one:` (2 instructions). -/
def c0s : Program := ⸨prog|
whnf_core__app_sl_one:
  addq $1, %rax
  jmp whnf_core__app_k⸩

/-- `whnf_core__slow:` (15 instructions). -/
def c1 : Program := ⸨prog|
whnf_core__slow:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $88, %rsp
  movq %rsp, %rbp
  movq $0, 80(%rbp)
  movq %rdx, 0(%rbp)
  movl %esi, %esi
  movq %rsi, 8(%rbp)
  movl %edi, %ebx
  xorl %r12d, %r12d
  jmp whnf_core__loop_t⸩

/-- `whnf_core__loop:` (2 instructions). -/
def c2 : Program := ⸨prog|
whnf_core__loop:
  subq $1, 64(%r14)
  jb cl_exhausted⸩

/-- `whnf_core__loop_t:` (11 instructions). -/
def c2t : Program := ⸨prog|
whnf_core__loop_t:
  movzbl (%r15,%rbx,4), %eax
  cmpl $5, %eax
  je whnf_core__app
  cmpl $11, %eax
  je whnf_core__proj
  cmpl $8, %eax
  je whnf_core__let
  cmpl $1, %eax
  je cl_decline
  movl %ebx, %r13d
  jmp whnf_core__finish⸩

/-- `whnf_core__app:` (2 instructions). -/
def c3 : Program := ⸨prog|
whnf_core__app:
  movl %ebx, %edx
  xorl %eax, %eax⸩

/-- `whnf_core__app_sl:` (7 instructions). -/
def c3a : Program := ⸨prog|
whnf_core__app_sl:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne whnf_core__app_sl_one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %rax
  cmpb $5, 0(%r15,%rdx,4)
  je whnf_core__app_sl⸩

/-- `whnf_core__app_k:` (14 instructions). -/
def c3k : Program := ⸨prog|
whnf_core__app_k:
  movq %rax, 16(%rbp)
  movq %rdx, 32(%rbp)
  movzbl (%r15,%rdx,4), %ecx
  cmpl $6, %ecx
  je whnf_core__ns
  cmpl $11, %ecx
  je whnf_core__ns
  cmpl $4, %ecx
  je whnf_core__app_c
  cmpl $8, %ecx
  je whnf_core__ns
  cmpl $1, %ecx
  je whnf_core__ns
  jmp whnf_core__done_e⸩

/-- `whnf_core__app_c:` (6 instructions). -/
def c3c : Program := ⸨prog|
whnf_core__app_c:
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je whnf_core__ef_a0
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `whnf_core__ef_a_k:` (24 instructions). -/
def c3e : Program := ⸨prog|
whnf_core__ef_a_k:
  cmpb $6, 0(%rax)
  jne whnf_core__done_e
  movq 32(%rbp), %rcx
  movl 12(%r15,%rcx,4), %ecx
  movl 12(%rax), %esi
  movl (%rdx,%rsi,8), %esi
  cmpq %rsi, 8(%r15,%rcx,4)
  jne whnf_core__done_e
  movl 24(%rax), %esi
  addq $1, %rsi
  cmpq 16(%rbp), %rsi
  ja whnf_core__done_e
  movq %rax, 40(%rbp)
  movq %rdx, 48(%rbp)
  movq %rsi, 56(%rbp)
  movq %rcx, 64(%rbp)
  movq 16(%rbp), %rax
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

/-- `whnf_core__buf_stuck:` (6 instructions). -/
def c4 : Program := ⸨prog|
whnf_core__buf_stuck:
  subq %rcx, %rsp
  movq %rcx, 24(%rbp)
  movq %rsp, %r13
  movl %ebx, %edi
  movq %r13, %rsi
  movq 16(%rbp), %rdx⸩

/-- `whnf_core__wm2f0l:` (22 instructions: `spine_fill`'s loop, then the rest of buffer A's arm). -/
def c4f : Program := ⸨prog|
whnf_core__wm2f0l:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne whnf_core__wm2f0l
  movq 40(%rbp), %rdi
  movq 48(%rbp), %rsi
  movq 64(%rbp), %rdx
  movq %r13, %rcx
  movq 16(%rbp), %r8
  movq 0(%rbp), %r9
  callq iota_rec
  testq %rax, %rax
  je whnf_core__stuck_none
  movl %eax, %edi
  movq %r13, %rsi
  movq 56(%rbp), %rdx
  movq 16(%rbp), %rcx
  callq mk_app_n
  addq 24(%rbp), %rsp
  movl %eax, %ebx
  jmp whnf_core__loop⸩

/-- `whnf_core__stuck_none:` (1 instructions). -/
def c5 : Program := ⸨prog|
whnf_core__stuck_none:
  addq 24(%rbp), %rsp⸩

/-- `whnf_core__done_e:` (2 instructions). -/
def c6 : Program := ⸨prog|
whnf_core__done_e:
  movl %ebx, %r13d
  jmp whnf_core__finish⸩

/-- `whnf_core__ns:` (12 instructions). -/
def c7 : Program := ⸨prog|
whnf_core__ns:
  cmpl $0, 8(%rbp)
  jne whnf_core__ns_go
  movl %ebx, %edi
  cmpb $0, 1240(%r14)
  jne whnf_core__ns_kw_call
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe whnf_core__ns_kw_t2m
  movl 20(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne whnf_core__ns_kw_hit⸩

/-- `whnf_core__ns_kw_miss:` (2 instructions). -/
def c7m : Program := ⸨prog|
whnf_core__ns_kw_miss:
  cmpq $0, 536(%r14)
  je whnf_core__ns_go⸩

/-- `whnf_core__ns_kw_call:` (3 instructions). -/
def c7c : Program := ⸨prog|
whnf_core__ns_kw_call:
  callq kr_wcore_get
  testl %eax, %eax
  je whnf_core__ns_go⸩

/-- `whnf_core__ns_kw_hit:` (2 instructions). -/
def c7h : Program := ⸨prog|
whnf_core__ns_kw_hit:
  movl %eax, %r13d
  jmp whnf_core__finish⸩

/-- `whnf_core__ns_kw_t2m:` (3 instructions). -/
def c7t : Program := ⸨prog|
whnf_core__ns_kw_t2m:
  leaq 10240(,%rdi,4), %rax
  andq 1504(%r14), %rax
  movq 1496(%r14), %rcx⸩

/-- `whnf_core__ns_kw_probe:` (10 instructions). -/
def c7p : Program := ⸨prog|
whnf_core__ns_kw_probe:
  movq (%rcx,%rax), %rdx
  testq %rdx, %rdx
  je whnf_core__ns_kw_t2miss
  cmpl %edi, %edx
  je whnf_core__ns_kw_t2hit
  addq $8, %rax
  testb $127, %al
  jne whnf_core__ns_kw_probe
  callq kr_far_t2m
  jmp whnf_core__ns_kw_probe⸩

/-- `whnf_core__ns_kw_t2hit:` (5 instructions). -/
def c7th : Program := ⸨prog|
whnf_core__ns_kw_t2hit:
  shrq $32, %rdx
  movl %edx, %eax
  testl %eax, %eax
  jne whnf_core__ns_kw_hit
  jmp whnf_core__ns_kw_miss⸩

/-- `whnf_core__ns_kw_t2miss:` (2 instructions). -/
def c7tm : Program := ⸨prog|
whnf_core__ns_kw_t2miss:
  xorl %eax, %eax
  jmp whnf_core__ns_kw_miss⸩

/-- `whnf_core__ns_go:` (11 instructions). -/
def c8 : Program := ⸨prog|
whnf_core__ns_go:
  movq 32(%rbp), %rdi
  cmpb $6, (%r15,%rdi,4)
  jne whnf_core__ns_call
  movq 16(%rbp), %rax
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

/-- `whnf_core__buf_ns:` (6 instructions). -/
def c9 : Program := ⸨prog|
whnf_core__buf_ns:
  subq %rcx, %rsp
  movq %rcx, 24(%rbp)
  movq %rsp, %r13
  movl %ebx, %ecx
  movq %r13, %rsi
  movq 16(%rbp), %rdx⸩

/-- `whnf_core__wm2f1l:` (5 instructions). -/
def c9f : Program := ⸨prog|
whnf_core__wm2f1l:
  movl 8(%r15,%rcx,4), %eax
  movl 4(%r15,%rcx,4), %ecx
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne whnf_core__wm2f1l⸩

/-- `whnf_core__ns_lam:` (3 instructions). -/
def c10 : Program := ⸨prog|
whnf_core__ns_lam:
  subq $1, 64(%r14)
  jb cl_exhausted
  jmp whnf_core__peel0⸩

/-- `whnf_core__ns_call:` (15 instructions). -/
def c11 : Program := ⸨prog|
whnf_core__ns_call:
  cmpl $0, 8(%rbp)
  jne whnf_core__ns_cc
  cmpb $11, 0(%r15,%rdi,4)
  jne whnf_core__ns_cc
  cmpb $0, 1240(%r14)
  jne whnf_core__ns_cc
  movl 20(%r15,%rdi,4), %eax
  testl %eax, %eax
  je whnf_core__ns_cc
  subq $2, 64(%r14)
  jb cl_exhausted
  leaq -8(%rsp), %r8
  cmpq 56(%r14), %r8
  jb cl_exhausted
  jmp whnf_core__ns_cr⸩

/-- `whnf_core__ns_cc:` (3 instructions). -/
def c11c : Program := ⸨prog|
whnf_core__ns_cc:
  movq 8(%rbp), %rsi
  movq 0(%rbp), %rdx
  callq whnf_core⸩

/-- `whnf_core__ns_cr:` (12 instructions). -/
def c11r : Program := ⸨prog|
whnf_core__ns_cr:
  cmpl 32(%rbp), %eax
  je whnf_core__same_h
  movl %eax, %edi
  movq %rdi, 32(%rbp)
  movq 16(%rbp), %rax
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

/-- `whnf_core__buf_nc:` (6 instructions). -/
def c11b : Program := ⸨prog|
whnf_core__buf_nc:
  subq %rcx, %rsp
  movq %rcx, 24(%rbp)
  movq %rsp, %r13
  movl %ebx, %ecx
  movq %r13, %rsi
  movq 16(%rbp), %rdx⸩

/-- `whnf_core__wm2f3l:` (7 instructions). -/
def c11f : Program := ⸨prog|
whnf_core__wm2f3l:
  movl 8(%r15,%rcx,4), %eax
  movl 4(%r15,%rcx,4), %ecx
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne whnf_core__wm2f3l
  cmpb $6, (%r15,%rdi,4)
  jne whnf_core__nl⸩

/-- `whnf_core__peel0:` (3 instructions). -/
def c12 : Program := ⸨prog|
whnf_core__peel0:
  movl 8(%r15,%rdi,4), %edi
  movl $1, %esi
  movq 16(%rbp), %rcx⸩

/-- `whnf_core__peel:` (4 instructions). -/
def c13 : Program := ⸨prog|
whnf_core__peel:
  cmpq %rcx, %rsi
  je whnf_core__peel_end
  cmpb $6, (%r15,%rdi,4)
  jne whnf_core__peel_end⸩

/-- `whnf_core__peel_l:` (6 instructions). -/
def c13l : Program := ⸨prog|
whnf_core__peel_l:
  movl 8(%r15,%rdi,4), %edi
  addq $1, %rsi
  cmpq %rcx, %rsi
  je whnf_core__peel_end
  cmpb $6, (%r15,%rdi,4)
  je whnf_core__peel_l⸩

/-- `whnf_core__peel_end:` (7 instructions). -/
def c14 : Program := ⸨prog|
whnf_core__peel_end:
  movq %rsi, 56(%rbp)
  movq %rsi, %rdx
  leaq (%r13,%rsi,4), %rsi
  xorl %ecx, %ecx
  cmpw $0, 2(%r15,%rbx,4)
  jne whnf_core__beta_open
  callq asks_range_c⸩

/-- `whnf_core__beta_put:` (7 instructions). -/
def c14p : Program := ⸨prog|
whnf_core__beta_put:
  movq 56(%rbp), %rdx
  movq 16(%rbp), %rcx
  cmpq %rcx, %rdx
  je whnf_core__peel_done
  movl %eax, %edi
  movq %r13, %rsi
  callq mk_app_n⸩

/-- `whnf_core__peel_done:` (2 instructions). -/
def c15 : Program := ⸨prog|
whnf_core__peel_done:
  addq 24(%rbp), %rsp
  jmp whnf_core__cont_key⸩

/-- `whnf_core__beta_open:` (2 instructions). -/
def c15o : Program := ⸨prog|
whnf_core__beta_open:
  callq asks_range_m
  jmp whnf_core__beta_put⸩

/-- `whnf_core__nl:` (11 instructions). -/
def c16 : Program := ⸨prog|
whnf_core__nl:
  callq spine_len
  cmpb $4, (%r15,%rdx,4)
  jne whnf_core__acc
  movq %rax, 56(%rbp)
  movq %rdx, 64(%rbp)
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je whnf_core__ef_b0
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `whnf_core__ef_b_k:` (34 instructions). -/
def c16e : Program := ⸨prog|
whnf_core__ef_b_k:
  cmpb $6, 0(%rax)
  jne whnf_core__acc
  movq 64(%rbp), %rcx
  movl 12(%r15,%rcx,4), %ecx
  movl 12(%rax), %esi
  movl (%rdx,%rsi,8), %esi
  cmpq %rsi, 8(%r15,%rcx,4)
  jne whnf_core__acc
  movl 24(%rax), %esi
  subq 56(%rbp), %rsi
  jb whnf_core__acc
  cmpq 16(%rbp), %rsi
  jae whnf_core__acc
  movq %rax, 40(%rbp)
  movq %rdx, 48(%rbp)
  movq %rsi, 56(%rbp)
  movq %rcx, 64(%rbp)
  movl 32(%rbp), %edi
  movq %r13, %rsi
  xorl %edx, %edx
  movq 56(%rbp), %rcx
  addq $1, %rcx
  callq mk_app_n
  movq %rax, 32(%rbp)
  movq 40(%rbp), %rax
  movl 24(%rax), %eax
  addq $1, %rax
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

/-- `whnf_core__buf_iota:` (27 instructions). -/
def c17 : Program := ⸨prog|
whnf_core__buf_iota:
  subq %rcx, %rsp
  movq %rcx, 72(%rbp)
  movl 32(%rbp), %edi
  movq %rsp, %rsi
  movq 40(%rbp), %rdx
  movl 24(%rdx), %edx
  addq $1, %rdx
  callq spine_fill
  movq 40(%rbp), %rdi
  movq 48(%rbp), %rsi
  movq 64(%rbp), %rdx
  movq %rsp, %rcx
  movl 24(%rdi), %r8d
  addq $1, %r8
  movq 0(%rbp), %r9
  callq iota_rec
  addq 72(%rbp), %rsp
  testq %rax, %rax
  je whnf_core__iota_none
  movl %eax, %edi
  movq %r13, %rsi
  movq 56(%rbp), %rdx
  addq $1, %rdx
  movq 16(%rbp), %rcx
  callq mk_app_n
  addq 24(%rbp), %rsp
  jmp whnf_core__cont_key⸩

/-- `whnf_core__iota_none:` (8 instructions). -/
def c18 : Program := ⸨prog|
whnf_core__iota_none:
  movl 32(%rbp), %edi
  movq %r13, %rsi
  movq 56(%rbp), %rdx
  addq $1, %rdx
  movq 16(%rbp), %rcx
  callq mk_app_n
  addq 24(%rbp), %rsp
  jmp whnf_core__done_key⸩

/-- `whnf_core__same_h:` (2 instructions). -/
def c19 : Program := ⸨prog|
whnf_core__same_h:
  movl %ebx, %eax
  jmp whnf_core__done_key⸩

/-- `whnf_core__acc:` (6 instructions). -/
def c20 : Program := ⸨prog|
whnf_core__acc:
  movl 32(%rbp), %edi
  movq %r13, %rsi
  xorl %edx, %edx
  movq 16(%rbp), %rcx
  callq mk_app_n
  addq 24(%rbp), %rsp⸩

/-- `whnf_core__done_key:` (5 instructions). -/
def c21 : Program := ⸨prog|
whnf_core__done_key:
  movl %eax, %r13d
  cmpl $0, 8(%rbp)
  jne whnf_core__finish
  cmpl %ebx, %r13d
  je whnf_core__finish⸩

/-- `whnf_core__done_push:` (3 instructions). -/
def c22 : Program := ⸨prog|
whnf_core__done_push:
  leaq -16(%rsp), %r8
  cmpq 56(%r14), %r8
  jb cl_exhausted⸩

/-- `whnf_core__push_done:` (4 instructions). -/
def c23 : Program := ⸨prog|
whnf_core__push_done:
  subq $16, %rsp
  movl %ebx, (%rsp)
  addq $1, %r12
  jmp whnf_core__finish⸩

/-- `whnf_core__cont_key:` (5 instructions). -/
def c24 : Program := ⸨prog|
whnf_core__cont_key:
  cmpl $0, 8(%rbp)
  jne whnf_core__next_c
  leaq -16(%rsp), %r8
  cmpq 56(%r14), %r8
  jb cl_exhausted⸩

/-- `whnf_core__push_cont:` (3 instructions). -/
def c25 : Program := ⸨prog|
whnf_core__push_cont:
  subq $16, %rsp
  movl %ebx, (%rsp)
  addq $1, %r12⸩

/-- `whnf_core__next:` (2 instructions). -/
def c26 : Program := ⸨prog|
whnf_core__next:
  movl %eax, %ebx
  jmp whnf_core__loop⸩

/-- `whnf_core__next_c:` (25 instructions): the cheap mode's count, and at the fourth step the jump to `wm_core`. -/
def c26c : Program := ⸨prog|
whnf_core__next_c:
  movl %eax, %ebx
  addq $1, 80(%rbp)
  cmpq $4, 80(%rbp)
  jne whnf_core__loop
  movq $0, 80(%rbp)
  cmpw $0, 2(%r15,%rbx,4)
  jne whnf_core__loop
  movq 680(%r14), %rax
  addq $24880, %rax
  cmpq 688(%r14), %rax
  ja whnf_core__loop
  movl %ebx, %edi
  movl %ebx, 3712(%r14)
  leaq 3712(%r14), %rsi
  movl $1, %edx
  movl $1, %ecx
  movq 0(%rbp), %r8
  movq $-1, %r10
  xorl %r11d, %r11d
  addq $88, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp wm_core⸩

/-- `whnf_core__proj:` (12 instructions). -/
def c27 : Program := ⸨prog|
whnf_core__proj:
  cmpl $0, 8(%rbp)
  jne whnf_core__proj_go
  movl %ebx, %edi
  cmpb $0, 1240(%r14)
  jne whnf_core__proj_kw_call
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe whnf_core__proj_kw_t2m
  movl 20(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne whnf_core__proj_kw_hit⸩

/-- `whnf_core__proj_kw_miss:` (2 instructions). -/
def c27m : Program := ⸨prog|
whnf_core__proj_kw_miss:
  cmpq $0, 536(%r14)
  je whnf_core__proj_go⸩

/-- `whnf_core__proj_kw_call:` (3 instructions). -/
def c27c : Program := ⸨prog|
whnf_core__proj_kw_call:
  callq kr_wcore_get
  testl %eax, %eax
  je whnf_core__proj_go⸩

/-- `whnf_core__proj_kw_hit:` (2 instructions). -/
def c27h : Program := ⸨prog|
whnf_core__proj_kw_hit:
  movl %eax, %r13d
  jmp whnf_core__finish⸩

/-- `whnf_core__proj_kw_t2m:` (3 instructions). -/
def c27t : Program := ⸨prog|
whnf_core__proj_kw_t2m:
  leaq 10240(,%rdi,4), %rax
  andq 1504(%r14), %rax
  movq 1496(%r14), %rcx⸩

/-- `whnf_core__proj_kw_probe:` (10 instructions). -/
def c27p : Program := ⸨prog|
whnf_core__proj_kw_probe:
  movq (%rcx,%rax), %rdx
  testq %rdx, %rdx
  je whnf_core__proj_kw_t2miss
  cmpl %edi, %edx
  je whnf_core__proj_kw_t2hit
  addq $8, %rax
  testb $127, %al
  jne whnf_core__proj_kw_probe
  callq kr_far_t2m
  jmp whnf_core__proj_kw_probe⸩

/-- `whnf_core__proj_kw_t2hit:` (5 instructions). -/
def c27th : Program := ⸨prog|
whnf_core__proj_kw_t2hit:
  shrq $32, %rdx
  movl %edx, %eax
  testl %eax, %eax
  jne whnf_core__proj_kw_hit
  jmp whnf_core__proj_kw_miss⸩

/-- `whnf_core__proj_kw_t2miss:` (2 instructions). -/
def c27tm : Program := ⸨prog|
whnf_core__proj_kw_t2miss:
  xorl %eax, %eax
  jmp whnf_core__proj_kw_miss⸩

/-- `whnf_core__proj_go:`. -/
def c28 : Program := ⸨prog|
whnf_core__proj_go:
  movl 12(%r15,%rbx,4), %edi
  cmpl $0, 8(%rbp)
  jne whnf_core__proj_cheap
  movl 8(%r15,%rbx,4), %esi
  movq 24(%r15,%rbx,4), %rdx
  movq 0(%rbp), %rcx
  callq wm_proj
  testq %rax, %rax
  jne whnf_core__cont_key
  movl 12(%r15,%rbx,4), %edi
  movq 0(%rbp), %rsi
  callq whnf
  jmp whnf_core__proj_c⸩

/-- `whnf_core__proj_cheap:` (1 instructions). -/
def c29 : Program := ⸨prog|
whnf_core__proj_cheap:
  movl %edi, %ecx⸩

/-- `whnf_core__pcs_walk:` (4 instructions). -/
def c29w : Program := ⸨prog|
whnf_core__pcs_walk:
  cmpb $5, 0(%r15,%rcx,4)
  jne whnf_core__pcs_head
  movl 4(%r15,%rcx,4), %ecx
  jmp whnf_core__pcs_walk⸩

/-- `whnf_core__pcs_head:` (18 instructions). -/
def c29h : Program := ⸨prog|
whnf_core__pcs_head:
  cmpb $4, 0(%r15,%rcx,4)
  jne whnf_core__pcs_try
  movl 8(%r15,%rcx,4), %r8d
  movl 16(%r15,%r8,4), %r10d
  testl %r10d, %r10d
  je whnf_core__pcs_try
  movq 1248(%r14), %r11
  cmpb $5, 0(%r11,%r10,8)
  je whnf_core__pcs_try
  cmpb $6, 0(%r11,%r10,8)
  je whnf_core__pcs_try
  subq $2, 64(%r14)
  jb cl_exhausted
  leaq -8(%rsp), %r8
  cmpq 56(%r14), %r8
  jb cl_exhausted
  movl %ebx, %r13d
  jmp whnf_core__finish⸩

/-- `whnf_core__pcs_try:` (3 instructions). -/
def c29t : Program := ⸨prog|
whnf_core__pcs_try:
  movl $1, %esi
  movq 0(%rbp), %rdx
  callq whnf_core⸩

/-- `whnf_core__proj_c:` (11 instructions). -/
def c30 : Program := ⸨prog|
whnf_core__proj_c:
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  movq 0(%rbp), %rcx
  callq reduce_proj
  testq %rax, %rax
  jne whnf_core__cont_key
  movl %ebx, %r13d
  cmpl $0, 8(%rbp)
  jne whnf_core__finish
  jmp whnf_core__done_push⸩

/-- `whnf_core__let:` (8 instructions). -/
def c31 : Program := ⸨prog|
whnf_core__let:
  cmpl $0, 8(%rbp)
  jne whnf_core__let_go
  movl %ebx, %edi
  callq kr_wcore_get
  testl %eax, %eax
  je whnf_core__let_go
  movl %eax, %r13d
  jmp whnf_core__finish⸩

/-- `whnf_core__let_go:` (5 instructions). -/
def c32 : Program := ⸨prog|
whnf_core__let_go:
  movl 24(%r15,%rbx,4), %edi
  movl 12(%r15,%rbx,4), %esi
  xorl %edx, %edx
  callq asks_inst1_m
  jmp whnf_core__cont_key⸩

/-- `whnf_core__finish:` (2 instructions). -/
def c33 : Program := ⸨prog|
whnf_core__finish:
  testq %r12, %r12
  je whnf_core__ret⸩

/-- `whnf_core__store:` (6 instructions). -/
def c34 : Program := ⸨prog|
whnf_core__store:
  movl (%rsp), %edi
  movl %r13d, %esi
  callq kr_wcore_put
  addq $16, %rsp
  subq $1, %r12
  jne whnf_core__store⸩

/-- `whnf_core__ret:` (7 instructions). -/
def c35 : Program := ⸨prog|
whnf_core__ret:
  movl %r13d, %eax
  addq $88, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `whnf_core__ef_a0:` (4 instructions). -/
def c36 : Program := ⸨prog|
whnf_core__ef_a0:
  callq env_find
  testq %rax, %rax
  je whnf_core__done_e
  jmp whnf_core__ef_a_k⸩

/-- `whnf_core__ef_b0:` (4 instructions). -/
def c37 : Program := ⸨prog|
whnf_core__ef_b0:
  callq env_find
  testq %rax, %rax
  je whnf_core__acc
  jmp whnf_core__ef_b_k⸩

def c38 : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

def code : Program := c0 ++ c0a ++ c0b ++ c0d ++ c0c ++ c0n ++ c0nw ++ c0nwl ++ c0nh ++ c0e ++ c0g ++ c0gw ++ c0gwl ++ c0gh ++ c0gt ++ c0h ++ c0f ++ c0fa ++ c0fk ++ c0s ++ c1 ++ c2 ++ c2t ++ c3 ++ c3a ++ c3k ++ c3c ++ c3e ++ c4 ++ c4f ++ c5 ++ c6 ++ c7 ++ c7m ++ c7c ++ c7h ++ c7t ++ c7p ++ c7th ++ c7tm ++ c8 ++ c9 ++ c9f ++ c10 ++ c11 ++ c11c ++ c11r ++ c11b ++ c11f ++ c12 ++ c13 ++ c13l ++ c14 ++ c14p ++ c15 ++ c15o ++ c16 ++ c16e ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c26c ++ c27 ++ c27m ++ c27c ++ c27h ++ c27t ++ c27p ++ c27th ++ c27tm ++ c28 ++ c29 ++ c29w ++ c29h ++ c29t ++ c30 ++ c31 ++ c32 ++ c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38

end ConLecheX86.F2.Prove.F7.WhnfCore
