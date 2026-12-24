import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.WmIota

set_option maxRecDepth 8192

/-- `wm_iota:` (2 instructions). -/
def b0 : Program := ⸨prog|
wm_iota:
  movl %ecx, %r9d
  xorl %r10d, %r10d⸩

/-- `wm_iota__w:` (5 instructions). -/
def b1 : Program := ⸨prog|
wm_iota__w:
  cmpb $5, (%r15,%r9,4)
  jne wm_iota__wh
  movl 4(%r15,%r9,4), %r9d
  addq $1, %r10
  jmp wm_iota__w⸩

/-- `wm_iota__wh:` (10 instructions). -/
def b2 : Program := ⸨prog|
wm_iota__wh:
  cmpb $4, (%r15,%r9,4)
  jne wm_iota__go_p
  movl 8(%r15,%r9,4), %eax
  movl 16(%r15,%rax,4), %r11d
  testl %r11d, %r11d
  je wm_iota__go_s
  cmpb $5, (%rsi,%r11,8)
  jne wm_iota__go_p
  cmpl 8212(%r14), %eax
  je wm_iota__succ⸩

/-- `wm_iota__ask0:` (18 instructions). -/
def b3 : Program := ⸨prog|
wm_iota__ask0:
  shlq $32, %rax
  orq %rdx, %rax
  imulq $-1640531535, %rax, %r11
  shrq $44, %r11
  andl $1048560, %r11d
  cmpq 56623104(%r14,%r11), %rax
  jne wm_iota__go_h
  movq 56623112(%r14,%r11), %rax
  movq %rax, %r11
  shrq $48, %r11
  cmpq %r10, %r11
  jne wm_iota__go_h
  movl %ecx, %edx
  movq %rax, %rcx
  shrq $32, %rcx
  movzwl %cx, %ecx
  movl %eax, %eax
  retq⸩

/-- `wm_iota__succ:` (5 instructions). -/
def b4 : Program := ⸨prog|
wm_iota__succ:
  cmpq $1, %r10
  jne wm_iota__ask0
  movl 12(%r15,%r9,4), %r11d
  cmpl $0, 8(%r15,%r11,4)
  je wm_iota__go_p⸩

/-- `wm_iota__go_s:` (2 instructions). -/
def b5 : Program := ⸨prog|
wm_iota__go_s:
  movl $1, %r11d
  jmp wm_iota__go⸩

/-- `wm_iota__go_h:` (2 instructions). -/
def b6 : Program := ⸨prog|
wm_iota__go_h:
  movl $2, %r11d
  jmp wm_iota__go⸩

/-- `wm_iota__go_p:` (1 instructions). -/
def b7 : Program := ⸨prog|
wm_iota__go_p:
  xorl %r11d, %r11d⸩

/-- `wm_iota__go:` (19 instructions). -/
def b8 : Program := ⸨prog|
wm_iota__go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl %edx, %r12d
  movl %ecx, %r13d
  movq %r8, 0(%rsp)
  testl %r11d, %r11d
  jne wm_iota__peel0
  imulq $-1640531535, %r12, %rax
  shrq $44, %rax
  andl $1048560, %eax
  cmpq 56623104(%r14,%rax), %r12
  je wm_iota__short⸩

/-- `wm_iota__peel0:` (3 instructions). -/
def b9 : Program := ⸨prog|
wm_iota__peel0:
  movl 16(%rbx), %eax
  movl 24(%rbx), %ecx
  addq $1, %rcx⸩

/-- `wm_iota__peel:` (8 instructions). -/
def b10 : Program := ⸨prog|
wm_iota__peel:
  cmpb $7, (%r15,%rax,4)
  jne wm_iota__none
  movl 8(%r15,%rax,4), %eax
  subq $1, %rcx
  jne wm_iota__peel
  cmpl $1, %r11d
  je wm_iota__slow
  ja wm_iota__have0⸩

/-- `wm_iota__prep:` (26 instructions). -/
def b11 : Program := ⸨prog|
wm_iota__prep:
  testl $256, 0(%rbx)
  jne wm_iota__slow
  cmpl $2, 32(%rbx)
  jb wm_iota__slow
  movl 36(%rbx), %eax
  movl 0(%rbp,%rax,8), %eax
  movl 16(%r15,%rax,4), %eax
  movq 1248(%r14), %r8
  testl %eax, %eax
  je wm_iota__slow
  cmpb $5, 0(%r8,%rax,8)
  jne wm_iota__slow
  movl 20(%r8,%rax,8), %eax
  movl 16(%r15,%rax,4), %eax
  testl %eax, %eax
  je wm_iota__slow
  movl 0(%r8,%rax,8), %eax
  cmpb $4, %al
  jne wm_iota__slow
  testl $131072, %eax
  je wm_iota__slow
  imulq $-1640531535, %r12, %rax
  shrq $44, %rax
  andl $1048560, %eax
  movq %r12, 56623104(%r14,%rax)
  movq $1, 56623112(%r14,%rax)⸩

/-- `wm_iota__short:` (8 instructions). -/
def b12 : Program := ⸨prog|
wm_iota__short:
  movl %r13d, %edi
  movq 0(%rsp), %rsi
  callq whnf
  cmpb $9, (%r15,%rax,4)
  jne wm_iota__s
  movl %eax, %edi
  movq 0(%rsp), %rsi
  callq lit_major_to_ctor⸩

/-- `wm_iota__s:` (3 instructions). -/
def b13 : Program := ⸨prog|
wm_iota__s:
  movl %eax, %edx
  movl %eax, %r10d
  xorl %eax, %eax⸩

/-- `wm_iota__s_w:` (5 instructions). -/
def b14 : Program := ⸨prog|
wm_iota__s_w:
  cmpb $5, (%r15,%rdx,4)
  jne wm_iota__s_h
  movl 4(%r15,%rdx,4), %edx
  addq $1, %rax
  jmp wm_iota__s_w⸩

/-- `wm_iota__s_h:` (11 instructions). -/
def b15 : Program := ⸨prog|
wm_iota__s_h:
  cmpb $4, (%r15,%rdx,4)
  jne wm_iota__none
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %ecx
  testl %ecx, %ecx
  je wm_iota__s_m
  movq 1248(%r14), %r8
  leaq (%r8,%rcx,8), %r9
  cmpb $5, (%r9)
  jne wm_iota__none
  movl %r10d, %r13d⸩

/-- `wm_iota__ask1:` (18 instructions). -/
def b16 : Program := ⸨prog|
wm_iota__ask1:
  movq %rdi, %rdx
  shlq $32, %rdx
  orq %r12, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $44, %rcx
  andl $1048560, %ecx
  cmpq 56623104(%r14,%rcx), %rdx
  jne wm_iota__have
  movq 56623112(%r14,%rcx), %rcx
  movq %rcx, %rdx
  shrq $48, %rdx
  cmpq %rax, %rdx
  jne wm_iota__have
  movl %ecx, %eax
  shrq $32, %rcx
  movzwl %cx, %ecx
  movl %r13d, %edx
  jmp wm_iota__ret⸩

/-- `wm_iota__have0:` (6 instructions). -/
def b17 : Program := ⸨prog|
wm_iota__have0:
  movl 8(%r15,%r9,4), %edi
  movl 16(%r15,%rdi,4), %ecx
  movq 1248(%r14), %r8
  leaq (%r8,%rcx,8), %r9
  movq %r10, %rax
  jmp wm_iota__have⸩

/-- `wm_iota__s_m:` (6 instructions). -/
def b18 : Program := ⸨prog|
wm_iota__s_m:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movl %r10d, %edx
  movq 0(%rsp), %rcx
  callq major_to_ctor
  jmp wm_iota__back⸩

/-- `wm_iota__slow:` (5 instructions). -/
def b19 : Program := ⸨prog|
wm_iota__slow:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movl %r13d, %edx
  movq 0(%rsp), %rcx
  callq prepare_major⸩

/-- `wm_iota__back:` (7 instructions). -/
def b20 : Program := ⸨prog|
wm_iota__back:
  testq %rdx, %rdx
  je wm_iota__none
  movl %eax, %r13d
  movq %rdx, %r9
  movq %rcx, %r8
  movl %eax, %edx
  xorl %eax, %eax⸩

/-- `wm_iota__v:` (5 instructions). -/
def b21 : Program := ⸨prog|
wm_iota__v:
  cmpb $5, (%r15,%rdx,4)
  jne wm_iota__vh
  movl 4(%r15,%rdx,4), %edx
  addq $1, %rax
  jmp wm_iota__v⸩

/-- `wm_iota__vh:` (1 instructions). -/
def b22 : Program := ⸨prog|
wm_iota__vh:
  movl 8(%r15,%rdx,4), %edi⸩

/-- `wm_iota__have:` (3 instructions). -/
def b23 : Program := ⸨prog|
wm_iota__have:
  movl 32(%rbx), %ecx
  movl 36(%rbx), %esi
  leaq (%rbp,%rsi,8), %rsi⸩

/-- `wm_iota__rule:` (7 instructions). -/
def b24 : Program := ⸨prog|
wm_iota__rule:
  testl %ecx, %ecx
  je wm_iota__none
  cmpl 0(%rsi), %edi
  je wm_iota__found
  addq $16, %rsi
  subl $1, %ecx
  jmp wm_iota__rule⸩

/-- `wm_iota__found:` (15 instructions). -/
def b25 : Program := ⸨prog|
wm_iota__found:
  movl 4(%rsi), %ecx
  movq %rcx, 8(%rsp)
  movl 24(%r9), %edx
  addq %rcx, %rdx
  cmpq %rax, %rdx
  jne wm_iota__none
  movq %rdx, 24(%rsp)
  testl $256, 0(%rbx)
  jne wm_iota__ok
  movl 12(%rsi), %eax
  testl %eax, %eax
  jne wm_iota__fire
  movl 12(%r9), %eax
  movl (%r8,%rax,8), %edx
  jmp wm_iota__nocert⸩

/-- `wm_iota__fire:` (1 instructions). -/
def b26 : Program := ⸨prog|
wm_iota__fire:
  movl 4(%rbp,%rax,8), %edx⸩

/-- `wm_iota__nocert:` (13 instructions). -/
def b27 : Program := ⸨prog|
wm_iota__nocert:
  movl 20(%r9), %eax
  movl 16(%r15,%rax,4), %eax
  testl %eax, %eax
  je wm_iota__ask
  movq 1248(%r14), %r8
  leaq (%r8,%rax,8), %rax
  cmpb $4, (%rax)
  jne wm_iota__ask
  testl $131072, 0(%rax)
  je wm_iota__ask
  movl 12(%rax), %ecx
  cmpl (%r8,%rcx,8), %edx
  jne wm_iota__ask⸩

/-- `wm_iota__ok:` (22 instructions). -/
def b28 : Program := ⸨prog|
wm_iota__ok:
  movl %edi, 16(%rsp)
  movl %edi, %esi
  movl 8(%rbx), %edi
  movl 12(%r15,%r12,4), %edx
  callq rule_body_at
  movl 16(%rsp), %esi
  cmpl $0, 16(%r15,%rsi,4)
  je wm_iota__nk
  movq 24(%rsp), %rcx
  cmpq $65535, %rcx
  ja wm_iota__nk
  shlq $16, %rcx
  orq 8(%rsp), %rcx
  shlq $32, %rcx
  orq %rax, %rcx
  shlq $32, %rsi
  orq %r12, %rsi
  imulq $-1640531535, %rsi, %rdx
  shrq $44, %rdx
  andl $1048560, %edx
  movq %rsi, 56623104(%r14,%rdx)
  movq %rcx, 56623112(%r14,%rdx)⸩

/-- `wm_iota__nk:` (3 instructions). -/
def b29 : Program := ⸨prog|
wm_iota__nk:
  movl %r13d, %edx
  movq 8(%rsp), %rcx
  jmp wm_iota__ret⸩

/-- `wm_iota__ask:` (3 instructions). -/
def b30 : Program := ⸨prog|
wm_iota__ask:
  xorl %eax, %eax
  movl $1, %edx
  jmp wm_iota__ret⸩

/-- `wm_iota__none:` (2 instructions). -/
def b31 : Program := ⸨prog|
wm_iota__none:
  xorl %eax, %eax
  xorl %edx, %edx⸩

/-- `wm_iota__ret:` (6 instructions). -/
def b32 : Program := ⸨prog|
wm_iota__ret:
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32

end ConLecheX86.F2.Prove.F7.WmIota
