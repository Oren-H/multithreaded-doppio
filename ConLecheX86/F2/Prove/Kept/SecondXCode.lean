import ConLecheX86.F2.Prove.Kept.SecondXC

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.SecondX

def p0 : Program := ⸨prog|
kr_x2_put:
  cmpl $3, 3876(%r14)
  je kr_x2_put__asleep
  leaq 20992(,%rdi,4), %rax
  andq $134217696, %rax
  addq 3880(%r14), %rax
  movq 16(%rax), %rcx
  movq %rcx, 24(%rax)
  movq 8(%rax), %rcx
  movq %rcx, 16(%rax)
  movq (%rax), %rcx
  movq %rcx, 8(%rax)
  movq %rdx, %rcx
  shlq $32, %rcx
  orq %rdi, %rcx
  movq %rcx, (%rax)
  movl $2, 3876(%r14)
  movl $1, 3892(%r14)⸩

def p1 : Program := ⸨prog|
kr_x2_put__asleep:
  retq⸩

def l0 : Program := ⸨prog|
kr_x2_look:
  leaq 20992(,%rdi,4), %rax
  andq $134217696, %rax
  addq 3880(%r14), %rax
  cmpl %edi, (%rax)
  je kr_x2_look__0
  cmpl %edi, 8(%rax)
  je kr_x2_look__1
  cmpl %edi, 16(%rax)
  je kr_x2_look__2
  cmpl %edi, 24(%rax)
  je kr_x2_look__3
  xorl %eax, %eax
  retq⸩

def l1 : Program := ⸨prog|
kr_x2_look__0:
  movl 4(%rax), %eax
  retq⸩

def l2 : Program := ⸨prog|
kr_x2_look__1:
  movl 12(%rax), %eax
  retq⸩

def l3 : Program := ⸨prog|
kr_x2_look__2:
  movl 20(%rax), %eax
  retq⸩

def l4 : Program := ⸨prog|
kr_x2_look__3:
  movl 28(%rax), %eax
  retq⸩

def z0 : Program := ⸨prog|
kr_x2_clear:
  pushq %rdi
  pushq %rsi
  subq $8, %rsp
  movq 3880(%r14), %rdi
  movl $134217728, %esi
  callq cap_zero_seen
  movl $1, 3876(%r14)
  movl $0, 3892(%r14)
  addq $8, %rsp
  popq %rsi
  popq %rdi
  retq⸩

def g0 : Program := ⸨prog|
kr_x_get_more:
  cmpl $0, 3892(%r14)
  je kr_x_get_more__phase
  cmpb $0, 1240(%r14)
  jne kr_x_get_more__phase
  testl %r9d, %r9d
  jne kr_x_get_more__phase
  subq $8, %rsp
  callq kr_x2_look
  addq $8, %rsp
  testl %eax, %eax
  je kr_x_get_more__phase
  retq⸩

def g1 : Program := ⸨prog|
kr_x_get_more__phase:
  cmpq $0, 536(%r14)
  jne lm_get
  xorl %eax, %eax
  retq⸩

def codePut : Program := p0 ++ p1

def codeLook : Program := l0 ++ l1 ++ l2 ++ l3 ++ l4

def codeClear : Program := z0

def codeMore : Program := g0 ++ g1

end ConLecheX86.F2.Prove.Kept.SecondX
