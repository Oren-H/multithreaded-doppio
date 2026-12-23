import ConLecheX86Text.F9PinsC1
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F9.PinsC.NatOpGuard

def b0 : Program := ⸨prog|
nat_op_guard:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  shlq $5, %rbx
  addq 1080(%r14), %rbx
  movl 8(%rbx), %r13d
  leaq nat_op_tbl(%rip), %r12
  xorl %ebp, %ebp⸩

def b1 : Program := ⸨prog|
nat_op_guard__find:
  cmpl $15, %ebp
  jae cl_exhausted
  movl (%r12), %eax
  cmpl (%r14,%rax), %r13d
  je nat_op_guard__hit
  addq $48, %r12
  addl $1, %ebp
  jmp nat_op_guard__find⸩

def b2 : Program := ⸨prog|
nat_op_guard__hit:
  movl 8204(%r14), %edi
  movl $4, %esi
  movl 8484(%r14), %edx
  movl $1, %ecx
  callq nat_shape
  testl %eax, %eax
  je nat_op_guard__no
  movl 8208(%r14), %edi
  movl $5, %esi
  movl 8468(%r14), %edx
  movl $1, %ecx
  callq nat_shape
  testl %eax, %eax
  je nat_op_guard__no
  movl 8212(%r14), %edi
  movl $5, %esi
  movl 8488(%r14), %edx
  movl $1, %ecx
  callq nat_shape
  testl %eax, %eax
  je nat_op_guard__no
  xorl %ebp, %ebp⸩

def b3 : Program := ⸨prog|
nat_op_guard__dep:
  cmpl 16(%r12), %ebp
  jae nat_op_guard__deps_ok
  movl 20(%r12,%rbp,4), %eax
  movl (%r14,%rax), %edi
  addl $1, %ebp
  cmpl %r13d, %edi
  je nat_op_guard__dep
  callq env_find
  testq %rax, %rax
  je nat_op_guard__no
  jmp nat_op_guard__dep⸩

def b4 : Program := ⸨prog|
nat_op_guard__deps_ok:
  testl $1, 4(%r12)
  je nat_op_guard__stored
  movl 8364(%r14), %edi
  xorl %esi, %esi
  movl 8516(%r14), %edx
  movl $1, %ecx
  callq nat_shape
  testl %eax, %eax
  je nat_op_guard__no
  movl 8368(%r14), %edi
  xorl %esi, %esi
  movl 8516(%r14), %edx
  movl $1, %ecx
  callq nat_shape
  testl %eax, %eax
  je nat_op_guard__no⸩

def b5 : Program := ⸨prog|
nat_op_guard__stored:
  movl 12(%rbx), %eax
  shlq $3, %rax
  addq 1112(%r14), %rax
  cmpl $0, (%rax)
  jne nat_op_guard__no
  movl 8(%r12), %eax
  movl (%r14,%rax), %eax
  cmpl 16(%rbx), %eax
  jne nat_op_guard__no
  testl $2, 4(%r12)
  je nat_op_guard__yes
  movl 8360(%r14), %edi
  xorl %esi, %esi
  movl 8484(%r14), %edx
  movl $1, %ecx
  callq nat_shape
  testl %eax, %eax
  je nat_op_guard__no⸩

def b6 : Program := ⸨prog|
nat_op_guard__yes:
  movl $1, %eax
  jmp nat_op_guard__out⸩

def b7 : Program := ⸨prog|
nat_op_guard__no:
  xorl %eax, %eax⸩

def b8 : Program := ⸨prog|
nat_op_guard__out:
  movq %r12, %rdx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

end ConLecheX86.Prove.F9.PinsC.NatOpGuard
