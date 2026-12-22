import ConLecheX86Text.Version9
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.UnfoldCode

set_option maxRecDepth 8192

/-- `unfold_def:` (10 instructions). -/
def d0 : Program := ⸨prog|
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
def d1 : Program := ⸨prog|
unfold_def__sl_loop:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne unfold_def__sl_one
  movl 4(%r15,%rdx,4), %edx
  subq $2, %r12
  cmpb $5, 0(%r15,%rdx,4)
  je unfold_def__sl_loop⸩

/-- `unfold_def__sl_done:` (9 instructions). -/
def d2 : Program := ⸨prog|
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
def d2k : Program := ⸨prog|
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
def d2c : Program := ⸨prog|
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
def d3 : Program := ⸨prog|
unfold_def__buf:
  movq %rsp, %r13
  addq %rcx, %rsp
  movl %ebx, %edi
  leaq (%r13,%r12,4), %rsi
  movq %r12, %rdx
  negq %rdx⸩

/-- `unfold_def__wm2f0l:` (7 instructions). -/
def d4 : Program := ⸨prog|
unfold_def__wm2f0l:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne unfold_def__wm2f0l
  movl %ebp, %eax
  movq %r12, %rbx⸩

/-- `unfold_def__mk:` (7 instructions). -/
def d5 : Program := ⸨prog|
unfold_def__mk:
  movl %eax, %edi
  movl (%r13,%rbx,4), %esi
  callq st_mk_app
  addq $1, %rbx
  jne unfold_def__mk
  movq %r13, %rsp
  jmp unfold_def__ret⸩

/-- `unfold_def__none:` (1 instructions). -/
def d6 : Program := ⸨prog|
unfold_def__none:
  xorl %eax, %eax⸩

/-- `unfold_def__ret:` (6 instructions). -/
def d7 : Program := ⸨prog|
unfold_def__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `unfold_def__sl_one:` (2 instructions). -/
def d8 : Program := ⸨prog|
unfold_def__sl_one:
  subq $1, %r12
  jmp unfold_def__sl_done⸩

/-- `unfold_def__ef0:` (4 instructions). -/
def d9 : Program := ⸨prog|
unfold_def__ef0:
  callq env_find
  testq %rax, %rax
  je unfold_def__none
  jmp unfold_def__ef_k⸩

/-- `unfold_whnf_c:` (17 instructions). -/
def w0e : Program := ⸨prog|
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
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb unfold_whnf_c__sl_loop
  cmpq $1104, %r8
  jb unfold_whnf_c__sl_loop
  subq $1104, %rsp
  leaq 1024(%rsp), %r9⸩

/-- `unfold_whnf_c__w2:` (13 instructions). -/
def w0w : Program := ⸨prog|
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
def w0n : Program := ⸨prog|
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
  je unfold_whnf_c__w_back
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
def w0o : Program := ⸨prog|
unfold_whnf_c__w_one:
  subq $4, %r9
  jmp unfold_whnf_c__w_done⸩

/-- `unfold_whnf_c__w_back:` (3 instructions). -/
def w0b : Program := ⸨prog|
unfold_whnf_c__w_back:
  addq $1104, %rsp
  movl %ebx, %edx
  xorl %r12d, %r12d⸩

/-- `unfold_whnf_c__sl_loop:` (7 instructions). -/
def w0l : Program := ⸨prog|
unfold_whnf_c__sl_loop:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne unfold_whnf_c__sl_one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %r12
  cmpb $5, 0(%r15,%rdx,4)
  je unfold_whnf_c__sl_loop⸩

/-- `unfold_whnf_c__sl_done:` (5 instructions). -/
def w0d : Program := ⸨prog|
unfold_whnf_c__sl_done:
  movl %edx, %ebp
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je unfold_whnf_c__ef0⸩

/-- `unfold_whnf_c__ef_k:` (5 instructions). -/
def w0k : Program := ⸨prog|
unfold_whnf_c__ef_k:
  movl 28(%r15,%rbp,4), %eax
  testl %eax, %eax
  jne unfold_whnf_c__cv_k
  movl %ebp, %edi
  callq const_val_at⸩

/-- `unfold_whnf_c__cv_k:` (12 instructions). -/
def w0c : Program := ⸨prog|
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
def w1 : Program := ⸨prog|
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
def w2 : Program := ⸨prog|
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
def w3 : Program := ⸨prog|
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
def w3w : Program := ⸨prog|
unfold_whnf_c__wm2f2l:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne unfold_whnf_c__wm2f2l⸩

/-- `unfold_whnf_c__lbody:` (6 instructions). -/
def w3l : Program := ⸨prog|
unfold_whnf_c__lbody:
  movl 8(%r15,%rbp,4), %edi
  movl $1, %esi
  cmpq %r12, %rsi
  je unfold_whnf_c__peel_end
  cmpb $6, (%r15,%rdi,4)
  jne unfold_whnf_c__peel_end⸩

/-- `unfold_whnf_c__peel:` (6 instructions). -/
def w4 : Program := ⸨prog|
unfold_whnf_c__peel:
  movl 8(%r15,%rdi,4), %edi
  addq $1, %rsi
  cmpq %r12, %rsi
  je unfold_whnf_c__peel_end
  cmpb $6, (%r15,%rdi,4)
  je unfold_whnf_c__peel⸩

/-- `unfold_whnf_c__peel_end:` (8 instructions). -/
def w5 : Program := ⸨prog|
unfold_whnf_c__peel_end:
  movq %rsi, %rbx
  movq %rsi, %rdx
  leaq (%r9,%rsi,4), %rsi
  xorl %ecx, %ecx
  callq inst_rev_range_m
  subq %r12, %rbx
  je unfold_whnf_c__lam_free
  leaq -80(%rsp,%r13), %rbp⸩

/-- `unfold_whnf_c__mk:` (5 instructions). -/
def w5f : Program := ⸨prog|
unfold_whnf_c__mk:
  movl %eax, %edi
  movl (%rbp,%rbx,4), %esi
  callq st_mk_app
  addq $1, %rbx
  jne unfold_whnf_c__mk⸩

/-- `unfold_whnf_c__lam_free:` (1 instructions). -/
def w6 : Program := ⸨prog|
unfold_whnf_c__lam_free:
  addq %r13, %rsp⸩

/-- `unfold_whnf_c__tail_v:` (1 instructions). -/
def w7v : Program := ⸨prog|
unfold_whnf_c__tail_v:
  movl %eax, %edi⸩

/-- `unfold_whnf_c__tail:` (7 instructions). -/
def w7t : Program := ⸨prog|
unfold_whnf_c__tail:
  movl $1, %esi
  popq %rdx
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp whnf_core⸩

/-- `unfold_whnf_c__none:` (7 instructions). -/
def w8n : Program := ⸨prog|
unfold_whnf_c__none:
  xorl %eax, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `unfold_whnf_c__sl_one:` (2 instructions). -/
def w8o : Program := ⸨prog|
unfold_whnf_c__sl_one:
  addq $1, %r12
  jmp unfold_whnf_c__sl_done⸩

/-- `unfold_whnf_c__ef0:` (4 instructions). -/
def w8e : Program := ⸨prog|
unfold_whnf_c__ef0:
  callq env_find
  testq %rax, %rax
  je unfold_whnf_c__none
  jmp unfold_whnf_c__ef_k⸩

/-- The head: the entry with the room test, the one walk (`w0w`, its odd exit `w0o`), the walk's end and its tests
(`w0n`), the give-back (`w0b`), and the inline walk, end, name word, cached value. -/
def w0 : Program := w0e ++ w0w ++ w0n ++ w0o ++ w0b ++ w0l ++ w0d ++ w0k ++ w0c

/-- The copy loop of the first lambda path and the shared `unfold_whnf_c__lbody`. -/
def w3f : Program := w3w ++ w3l

def w7 : Program := w7v ++ w7t

def w8 : Program := w8n ++ w8o ++ w8e

def codeUD : Program := d0 ++ d1 ++ d2 ++ d2k ++ d2c ++ d3 ++ d4 ++ d5 ++ d6 ++ d7 ++ d8 ++ d9

def codeUWC : Program := w0 ++ w1 ++ w2 ++ (w3 ++ w3f) ++ w4 ++ (w5 ++ w5f) ++ w6 ++ w7 ++ w8

theorem code_eq_text : ConLecheX86.Text.Version9.fn.unfold_def =
    codeUD ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA ++ codeUWC := by rfl

end ConLecheX86.F2.Prove.F7.UnfoldCode
