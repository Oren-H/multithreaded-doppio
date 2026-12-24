import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.MentionsAnyBCode

def b0 : Program := ⸨prog|
ib_mentions_any_b:
  addl $1, 532(%r14)
  jb ib_mentions_any_b__wrap⸩

def b1 : Program := ⸨prog|
ib_mentions_any_b__run:
  pushq %rbx
  pushq %rbp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl %edx, %edi
  subq $8, %rsp
  callq ib_mentions_any_go_b
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def b2 : Program := ⸨prog|
ib_mentions_any_b__wrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp ib_mentions_any_b__run⸩

def b4 : Program := ⸨prog|
ib_mentions_any_go_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $4, %al
  je ib_mentions_any_go_b__const
  cmpb $2, %al
  je ib_mentions_any_go_b__memo
  cmpb $5, %al
  je ib_mentions_any_go_b__memo
  cmpb $6, %al
  je ib_mentions_any_go_b__memo
  cmpb $7, %al
  je ib_mentions_any_go_b__memo
  cmpb $8, %al
  je ib_mentions_any_go_b__memo
  cmpb $11, %al
  je ib_mentions_any_go_b__memo
  xorl %eax, %eax
  retq⸩

def b5 : Program := ⸨prog|
ib_mentions_any_go_b__const:
  movl 8(%r15,%rdi,4), %edx
  movq %rbx, %rdi
  movq %rbp, %rsi
  subq $8, %rsp
  callq lps_has
  addq $8, %rsp
  retq⸩

def b6 : Program := ⸨prog|
ib_mentions_any_go_b__memo:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  addq $1048576, %rcx
  cmpq %rdi, 0(%rcx)
  jne ib_mentions_any_go_b__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  jne ib_mentions_any_go_b__miss
  movl 12(%rcx), %eax
  retq⸩

def b7 : Program := ⸨prog|
ib_mentions_any_go_b__miss:
  pushq %rdi
  pushq %rcx
  pushq %r12
  cmpb $2, %al
  je ib_mentions_any_go_b__fvar
  cmpb $8, %al
  je ib_mentions_any_go_b__let
  cmpb $11, %al
  je ib_mentions_any_go_b__proj
  movl 4(%r15,%rdi,4), %edi
  callq ib_mentions_any_go_b
  movl %eax, %r12d
  movq 16(%rsp), %rdi
  movl 8(%r15,%rdi,4), %edi
  callq ib_mentions_any_go_b
  orl %r12d, %eax
  jmp ib_mentions_any_go_b__put⸩

def b8 : Program := ⸨prog|
ib_mentions_any_go_b__fvar:
  movl 12(%r15,%rdi,4), %edi
  callq ib_mentions_any_go_b
  jmp ib_mentions_any_go_b__put⸩

def b9 : Program := ⸨prog|
ib_mentions_any_go_b__let:
  movl 8(%r15,%rdi,4), %edi
  callq ib_mentions_any_go_b
  movl %eax, %r12d
  movq 16(%rsp), %rdi
  movl 12(%r15,%rdi,4), %edi
  callq ib_mentions_any_go_b
  orl %eax, %r12d
  movq 16(%rsp), %rdi
  movl 24(%r15,%rdi,4), %edi
  callq ib_mentions_any_go_b
  orl %r12d, %eax
  jmp ib_mentions_any_go_b__put⸩

def b10 : Program := ⸨prog|
ib_mentions_any_go_b__proj:
  movl 12(%r15,%rdi,4), %edi
  callq ib_mentions_any_go_b
  movl %eax, %r12d
  movq 16(%rsp), %rdi
  movl 8(%r15,%rdi,4), %edx
  movq %rbx, %rdi
  movq %rbp, %rsi
  callq lps_has
  orl %r12d, %eax⸩

def b11 : Program := ⸨prog|
ib_mentions_any_go_b__put:
  popq %r12
  popq %rcx
  popq %rdi
  movq %rdi, 0(%rcx)
  movl 532(%r14), %edx
  movl %edx, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11

end ConLecheX86.F2.Prove.F11.MentionsAnyBCode
