import ConLecheX86Text.Version9
import Kraken.X64.Parser
import X86WP.Core
import X86WP.Policy

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode

set_option maxRecDepth 8192

/-- `unfold_def:` (10 instructions). -/
def d_entry : Program := ⸨prog|
unfold_def:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movl %edi, %edx
  xorl %r12d, %r12d
  cmpb $5, 0(%r15,%rdx,4)
  jne unfold_def__sl_done⸩

/-- `unfold_def__sl_loop:` (7 instructions). -/
def d_sl_loop : Program := ⸨prog|
unfold_def__sl_loop:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne unfold_def__sl_one
  movl 4(%r15,%rdx,4), %edx
  subq $2, %r12
  cmpb $5, 0(%r15,%rdx,4)
  je unfold_def__sl_loop⸩

/-- `unfold_def__sl_done:` (9 instructions). -/
def d_sl_done : Program := ⸨prog|
unfold_def__sl_done:
  cmpb $4, (%r15,%rdx,4)
  jne unfold_def__none
  movl %edx, %ebp
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je unfold_def__ef0
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `unfold_def__ef_k:` (12 instructions). -/
def d_ef_k : Program := ⸨prog|
unfold_def__ef_k:
  cmpb $2, 0(%rax)
  jne unfold_def__none
  movl 12(%r15,%rbp,4), %ecx
  movl 12(%rax), %esi
  movl (%rdx,%rsi,8), %esi
  cmpq %rsi, 8(%r15,%rcx,4)
  jne unfold_def__none
  movl %ebp, %edi
  movl 28(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne unfold_def__cv_k
  callq const_val_at⸩

/-- `unfold_def__cv_k:` (10 instructions). -/
def d_cv_k : Program := ⸨prog|
unfold_def__cv_k:
  testq %r12, %r12
  je unfold_def__ret
  movl %eax, %ebp
  leaq (,%r12,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  addq %rcx, %r8
  jae cl_exhausted⸩

/-- `unfold_def__buf:` (6 instructions). -/
def d_buf : Program := ⸨prog|
unfold_def__buf:
  movq %rsp, %r13
  addq %rcx, %rsp
  movl %ebx, %edi
  leaq (%r13,%r12,4), %rsi
  movq %r12, %rdx
  negq %rdx⸩

/-- `unfold_def__wm2f0l:` (7 instructions). -/
def d_wm2f0l : Program := ⸨prog|
unfold_def__wm2f0l:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne unfold_def__wm2f0l
  movl %ebp, %eax
  movq %r12, %rbx⸩

/-- `unfold_def__mk:` (7 instructions). -/
def d_mk : Program := ⸨prog|
unfold_def__mk:
  movl %eax, %edi
  movl (%r13,%rbx,4), %esi
  callq st_mk_app
  addq $1, %rbx
  jne unfold_def__mk
  movq %r13, %rsp
  jmp unfold_def__ret⸩

/-- `unfold_def__none:` (1 instructions). -/
def d_none : Program := ⸨prog|
unfold_def__none:
  xorl %eax, %eax⸩

/-- `unfold_def__ret:` (6 instructions). -/
def d_ret : Program := ⸨prog|
unfold_def__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `unfold_def__sl_one:` (2 instructions). -/
def d_sl_one : Program := ⸨prog|
unfold_def__sl_one:
  subq $1, %r12
  jmp unfold_def__sl_done⸩

/-- `unfold_def__ef0:` (4 instructions). -/
def d_ef0 : Program := ⸨prog|
unfold_def__ef0:
  callq env_find
  testq %rax, %rax
  je unfold_def__none
  jmp unfold_def__ef_k⸩

/-- `whnf_core_ua:` (15 instructions). -/
def u_entry : Program := ⸨prog|
whnf_core_ua:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $88, %rsp
  movq %rsp, %rbp
  movq %rdx, 0(%rbp)
  movq $0, 8(%rbp)
  movl %edi, %ebx
  movl %edi, %edx
  xorl %r12d, %r12d
  cmpb $5, 0(%r15,%rdx,4)
  jne whnf_core_ua__sl_done⸩

/-- `whnf_core_ua__sl_loop:` (7 instructions). -/
def u_sl_loop : Program := ⸨prog|
whnf_core_ua__sl_loop:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne whnf_core_ua__sl_one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %r12
  cmpb $5, 0(%r15,%rdx,4)
  je whnf_core_ua__sl_loop⸩

/-- `whnf_core_ua__sl_done:` (9 instructions). -/
def u_sl_done : Program := ⸨prog|
whnf_core_ua__sl_done:
  cmpb $4, (%r15,%rdx,4)
  jne whnf_core_ua__none
  movl %edx, %r13d
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je whnf_core_ua__ef0
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `whnf_core_ua__ef_k:` (12 instructions). -/
def u_ef_k : Program := ⸨prog|
whnf_core_ua__ef_k:
  cmpb $2, 0(%rax)
  jne whnf_core_ua__none
  movl 12(%r15,%r13,4), %ecx
  movl 12(%rax), %esi
  movl (%rdx,%rsi,8), %esi
  cmpq %rsi, 8(%r15,%rcx,4)
  jne whnf_core_ua__none
  movl %r13d, %edi
  movl 28(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne whnf_core_ua__cv_k
  callq const_val_at⸩

/-- `whnf_core_ua__cv_k:` (11 instructions). -/
def u_cv_k : Program := ⸨prog|
whnf_core_ua__cv_k:
  testq %r12, %r12
  je whnf_core_ua__k0
  movq %r12, 16(%rbp)
  movq %rax, 32(%rbp)
  leaq 15(,%r12,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted⸩

/-- `whnf_core_ua__buf:` (6 instructions). -/
def u_buf : Program := ⸨prog|
whnf_core_ua__buf:
  subq %rcx, %rsp
  movq %rcx, 24(%rbp)
  movq %rsp, %r13
  movl %ebx, %ecx
  movq %r13, %rsi
  movq %r12, %rdx⸩

/-- `whnf_core_ua__wm:` (7 instructions). -/
def u_wm : Program := ⸨prog|
whnf_core_ua__wm:
  movl 8(%r15,%rcx,4), %eax
  movl 4(%r15,%rcx,4), %ecx
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne whnf_core_ua__wm
  movl 32(%rbp), %eax
  xorl %ebx, %ebx⸩

/-- `whnf_core_ua__mk:` (23 instructions). -/
def u_mk : Program := ⸨prog|
whnf_core_ua__mk:
  movl %eax, %edi
  movl (%r13,%rbx,4), %esi
  callq st_mk_app
  addq $1, %rbx
  cmpq 16(%rbp), %rbx
  jb whnf_core_ua__mk
  movl %eax, %ebx
  xorl %r12d, %r12d
  movq 32(%rbp), %rdi
  cmpb $6, (%r15,%rdi,4)
  jne whnf_core_ua__nl
  subq $3, 64(%r14)
  jb cl_exhausted
  movl %ebx, %edi
  cmpb $0, 1240(%r14)
  jne whnf_core_ua__kw_call
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe whnf_core_ua__kw_t2m
  movl 20(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne whnf_core_ua__kw_hit⸩

/-- `whnf_core_ua__kw_miss:` (2 instructions). -/
def u_kw_miss : Program := ⸨prog|
whnf_core_ua__kw_miss:
  cmpq $0, 536(%r14)
  je whnf_core_ua__go⸩

/-- `whnf_core_ua__kw_call:` (3 instructions). -/
def u_kw_call : Program := ⸨prog|
whnf_core_ua__kw_call:
  callq kr_wcore_get
  testl %eax, %eax
  je whnf_core_ua__go⸩

/-- `whnf_core_ua__kw_hit:` (3 instructions). -/
def u_kw_hit : Program := ⸨prog|
whnf_core_ua__kw_hit:
  addq 24(%rbp), %rsp
  movl %eax, %r13d
  jmp whnf_core__finish⸩

/-- `whnf_core_ua__kw_t2m:` (6 instructions). -/
def u_kw_t2m : Program := ⸨prog|
whnf_core_ua__kw_t2m:
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 1512(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 1496(%r14), %rcx⸩

/-- `whnf_core_ua__kw_probe:` (8 instructions). -/
def u_kw_probe : Program := ⸨prog|
whnf_core_ua__kw_probe:
  movq (%rcx,%rax), %rdx
  testq %rdx, %rdx
  je whnf_core_ua__kw_t2miss
  cmpl %edi, %edx
  je whnf_core_ua__kw_t2hit
  addq $8, %rax
  andq 1504(%r14), %rax
  jmp whnf_core_ua__kw_probe⸩

/-- `whnf_core_ua__kw_t2hit:` (5 instructions). -/
def u_kw_t2hit : Program := ⸨prog|
whnf_core_ua__kw_t2hit:
  shrq $32, %rdx
  movl %edx, %eax
  testl %eax, %eax
  jne whnf_core_ua__kw_hit
  jmp whnf_core_ua__kw_miss⸩

/-- `whnf_core_ua__kw_t2miss:` (2 instructions). -/
def u_kw_t2miss : Program := ⸨prog|
whnf_core_ua__kw_t2miss:
  xorl %eax, %eax
  jmp whnf_core_ua__kw_miss⸩

/-- `whnf_core_ua__go:` (2 instructions). -/
def u_go : Program := ⸨prog|
whnf_core_ua__go:
  movq 32(%rbp), %rdi
  jmp whnf_core__ns_lam⸩

/-- `whnf_core_ua__k0:` (2 instructions). -/
def u_k0 : Program := ⸨prog|
whnf_core_ua__k0:
  movl %eax, %edi
  jmp whnf_core_ua__tail⸩

/-- `whnf_core_ua__nl:` (2 instructions). -/
def u_nl : Program := ⸨prog|
whnf_core_ua__nl:
  addq 24(%rbp), %rsp
  movl %ebx, %edi⸩

/-- `whnf_core_ua__tail:` (10 instructions). -/
def u_tail : Program := ⸨prog|
whnf_core_ua__tail:
  movq 0(%rbp), %rdx
  addq $88, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  subq $1, 64(%r14)
  jb cl_exhausted
  xorl %esi, %esi
  jmp whnf_core⸩

/-- `whnf_core_ua__none:` (7 instructions). -/
def u_none : Program := ⸨prog|
whnf_core_ua__none:
  xorl %eax, %eax
  addq $88, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `whnf_core_ua__sl_one:` (2 instructions). -/
def u_sl_one : Program := ⸨prog|
whnf_core_ua__sl_one:
  addq $1, %r12
  jmp whnf_core_ua__sl_done⸩

/-- `whnf_core_ua__ef0:` (4 instructions). -/
def u_ef0 : Program := ⸨prog|
whnf_core_ua__ef0:
  callq env_find
  testq %rax, %rax
  je whnf_core_ua__none
  jmp whnf_core_ua__ef_k⸩

/-- The entry of `whnf_core_ua` to the end of `whnf_core_ua__mk`'s block. -/
def uaPre : Program := u_entry ++ u_sl_loop ++ u_sl_done ++ u_ef_k ++ u_cv_k ++ u_buf ++ u_wm ++ u_mk

/-- `whnf_core_ua__kw_miss`'s and `whnf_core_ua__kw_call`'s blocks. -/
def uaKw : Program := u_kw_miss ++ u_kw_call

/-- `whnf_core_ua__kw_hit`'s block. -/
def uaHit : Program := u_kw_hit

/-- The probe of the second memo form: `whnf_core_ua__kw_t2m` to `whnf_core_ua__kw_t2miss`. -/
def uaT2 : Program := u_kw_t2m ++ u_kw_probe ++ u_kw_t2hit ++ u_kw_t2miss

def uaExits : Program := u_go ++ u_k0 ++ u_nl ++ u_tail ++ u_none

/-- The odd exit of the walk and the out-of-line call of `env_find`. -/
def uaPost : Program := u_sl_one ++ u_ef0

/-- `unfold_def`'s blocks. -/
def codeUD : Program := d_entry ++ d_sl_loop ++ d_sl_done ++ d_ef_k ++ d_cv_k ++ d_buf ++ d_wm2f0l ++ d_mk ++ d_none ++ d_ret ++ d_sl_one ++ d_ef0

/-- `whnf_core_ua`'s blocks. -/
def codeUA : Program := uaPre ++ uaKw ++ uaHit ++ uaT2 ++ uaExits ++ uaPost

end ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
