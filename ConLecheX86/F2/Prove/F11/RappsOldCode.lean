import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.RappsOldCode

def b0 : Program := ⸨prog|
ib_replace_apps_b:
  addl $1, 532(%r14)
  jb ib_replace_apps_b__wrap⸩

def b1 : Program := ⸨prog|
ib_replace_apps_b__run:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl %edx, %r12d
  movq %rcx, %r13
  movl %r8d, %edi
  subq $8, %rsp
  callq ib_replace_apps_go_b
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b2 : Program := ⸨prog|
ib_replace_apps_b__wrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp ib_replace_apps_b__run⸩

def b3 : Program := ⸨prog|
ib_replace_apps_go_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $4, %al
  je ib_replace_apps_go_b__const
  cmpb $5, %al
  je ib_replace_apps_go_b__memo
  cmpb $6, %al
  je ib_replace_apps_go_b__memo
  cmpb $7, %al
  je ib_replace_apps_go_b__memo
  cmpb $8, %al
  je ib_replace_apps_go_b__memo
  cmpb $11, %al
  je ib_replace_apps_go_b__memo
  movl %edi, %eax
  retq⸩

def b4 : Program := ⸨prog|
ib_replace_apps_go_b__const:
  pushq %rdi
  callq ib_ph_app
  testq %rax, %rax
  je ib_replace_apps_go_b__keep
  movq %rax, %rdi
  callq ib_canon_sub
  testl %eax, %eax
  jne ib_replace_apps_go_b__cret⸩

def b5 : Program := ⸨prog|
ib_replace_apps_go_b__keep:
  movl (%rsp), %eax⸩

def b6 : Program := ⸨prog|
ib_replace_apps_go_b__cret:
  addq $8, %rsp
  retq⸩

def b7 : Program := ⸨prog|
ib_replace_apps_go_b__memo:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  addq $11534336, %rcx
  cmpq %rdi, 0(%rcx)
  jne ib_replace_apps_go_b__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  jne ib_replace_apps_go_b__miss
  movl 12(%rcx), %eax
  retq⸩

def b8 : Program := ⸨prog|
ib_replace_apps_go_b__miss:
  pushq %rdi
  pushq %rcx
  subq $8, %rsp
  cmpb $5, %al
  je ib_replace_apps_go_b__app
  cmpb $8, %al
  je ib_replace_apps_go_b__let
  cmpb $11, %al
  je ib_replace_apps_go_b__proj
  jmp ib_replace_apps_go_b__bin⸩

def b9 : Program := ⸨prog|
ib_replace_apps_go_b__app:
  callq ib_ph_app
  testq %rax, %rax
  je ib_replace_apps_go_b__appdesc
  movq %rax, %rdi
  callq ib_canon_sub
  testl %eax, %eax
  jne ib_replace_apps_go_b__put⸩

def b10 : Program := ⸨prog|
ib_replace_apps_go_b__appdesc:
  movq 16(%rsp), %rdi⸩

def b11 : Program := ⸨prog|
ib_replace_apps_go_b__bin:
  movl 4(%r15,%rdi,4), %edi
  callq ib_replace_apps_go_b
  movl %eax, (%rsp)
  movq 16(%rsp), %rdi
  movl 8(%r15,%rdi,4), %edi
  callq ib_replace_apps_go_b
  movl %eax, %esi
  movl (%rsp), %edi
  movq 16(%rsp), %rax
  movl 0(%r15,%rax,4), %eax
  cmpb $5, %al
  je ib_replace_apps_go_b__mkapp
  cmpb $6, %al
  je ib_replace_apps_go_b__mklam
  callq st_mk_pi
  jmp ib_replace_apps_go_b__put⸩

def b12 : Program := ⸨prog|
ib_replace_apps_go_b__mkapp:
  callq st_mk_app
  jmp ib_replace_apps_go_b__put⸩

def b13 : Program := ⸨prog|
ib_replace_apps_go_b__mklam:
  callq st_mk_lam
  jmp ib_replace_apps_go_b__put⸩

def b14 : Program := ⸨prog|
ib_replace_apps_go_b__let:
  movl 8(%r15,%rdi,4), %edi
  callq ib_replace_apps_go_b
  movl %eax, (%rsp)
  movq 16(%rsp), %rdi
  movl 12(%r15,%rdi,4), %edi
  callq ib_replace_apps_go_b
  movl %eax, 4(%rsp)
  movq 16(%rsp), %rdi
  movl 24(%r15,%rdi,4), %edi
  callq ib_replace_apps_go_b
  movl %eax, %edx
  movl (%rsp), %edi
  movl 4(%rsp), %esi
  callq st_mk_let
  jmp ib_replace_apps_go_b__put⸩

def b15 : Program := ⸨prog|
ib_replace_apps_go_b__proj:
  movl 12(%r15,%rdi,4), %edi
  callq ib_replace_apps_go_b
  movl %eax, %edx
  movq 16(%rsp), %rax
  movl 8(%r15,%rax,4), %edi
  movq 24(%r15,%rax,4), %rsi
  callq st_mk_proj⸩

def b16 : Program := ⸨prog|
ib_replace_apps_go_b__put:
  addq $8, %rsp
  popq %rcx
  popq %rdi
  movq %rdi, 0(%rcx)
  movl 532(%r14), %edx
  movl %edx, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16

end ConLecheX86.F2.Prove.F11.RappsOldCode
