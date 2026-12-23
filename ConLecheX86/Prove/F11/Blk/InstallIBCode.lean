import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.F11.TierCall
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IIns

/-! ## The text -/

def b0 : Program := ⸨prog|
ib_install:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  callq ib_is_rec
  movl %eax, %eax
  movq %rax, 0(%rsp)
  movl 0(%rbx), %eax
  movl 4(%rbx), %ecx
  addq %rcx, %rax
  movl 8(%rbx), %ecx
  addq %rcx, %rax
  movq %rax, %r13
  imulq $64, %rax, %rax
  leaq 8(%rax), %rdi
  callq ib_alloc
  movq %r13, 0(%rax)
  movq %rax, 8(%rsp)
  leaq 8(%rax), %r12
  xorl %r13d, %r13d⸩

def b1 : Program := ⸨prog|
ib_install__ind:
  movl 0(%rbx), %eax
  cmpq %rax, %r13
  je ib_install__ctors
  movq %rbx, %rdi
  movq %r13, %rsi
  movq 0(%rsp), %rdx
  movq %r12, %rcx
  callq ib_caps_at
  movq %r13, %rax
  imulq $40, %rax, %rax
  addq 48(%rbx), %rax
  movl 0(%rax), %ecx
  movl %ecx, 8(%r12)
  movl 8(%rax), %ecx
  movl %ecx, 12(%r12)
  movq 24(%rax), %rcx
  movq %rcx, 16(%r12)
  movq 8(%rbp,%r13,8), %rcx
  movq %rcx, 48(%r12)
  xorl %edi, %edi
  movq %r12, %rsi
  callq ib_crec_make
  movq %rax, %rdi
  callq ovl_push
  addq $64, %r12
  incq %r13
  jmp ib_install__ind⸩

def b2 : Program := ⸨prog|
ib_install__ctors:
  movq 48(%rbx), %rbp
  movl 0(%rbx), %r13d⸩

def b3 : Program := ⸨prog|
ib_install__mem:
  testq %r13, %r13
  je ib_install__recs
  movl 16(%rbp), %eax
  imulq $24, %rax, %rax
  addq 56(%rbx), %rax
  movq %rax, 24(%rsp)
  movl 20(%rbp), %eax
  movq %rax, 16(%rsp)⸩

def b4 : Program := ⸨prog|
ib_install__ctor:
  cmpq $0, 16(%rsp)
  je ib_install__memnext
  movq 24(%rsp), %rax
  movq $5, 0(%r12)
  movl 0(%rax), %ecx
  movl %ecx, 8(%r12)
  movl 4(%rax), %ecx
  movl %ecx, 12(%r12)
  movq 16(%rax), %rcx
  movq %rcx, 16(%r12)
  movl 8(%rax), %ecx
  shlq $32, %rcx
  movl 12(%rbx), %edx
  orq %rdx, %rcx
  movq %rcx, 24(%r12)
  movl 0(%rbp), %ecx
  movq %rcx, 32(%r12)
  movq $0, 40(%r12)
  movq $0, 48(%r12)
  movq $0, 56(%r12)
  xorl %edi, %edi
  movq %r12, %rsi
  callq ib_crec_make
  movq %rax, %rdi
  callq ovl_push
  addq $64, %r12
  addq $24, 24(%rsp)
  decq 16(%rsp)
  jmp ib_install__ctor⸩

def b5 : Program := ⸨prog|
ib_install__memnext:
  addq $40, %rbp
  decq %r13
  jmp ib_install__mem⸩

def b6 : Program := ⸨prog|
ib_install__recs:
  movq 64(%rbx), %r13
  movl 8(%rbx), %eax
  movq %rax, 16(%rsp)⸩

def b7 : Program := ⸨prog|
ib_install__rec:
  cmpq $0, 16(%rsp)
  je ib_install__done
  movq %rbx, %rdi
  movq %r13, %rsi
  callq ib_rec_fire
  movq %rax, 48(%r12)
  movl $6, %ecx
  cmpl $0, 40(%r13)
  je ib_install__c0
  orl $256, %ecx⸩

def b8 : Program := ⸨prog|
ib_install__c0:
  movq %rcx, 0(%r12)
  movl 0(%r13), %ecx
  movl %ecx, 8(%r12)
  movl 4(%r13), %ecx
  movl %ecx, 12(%r12)
  movq 24(%r13), %rcx
  movq %rcx, 16(%r12)
  movl 8(%r13), %ecx
  movl 12(%r13), %edx
  shlq $32, %rdx
  orq %rdx, %rcx
  movq %rcx, 24(%r12)
  movq 32(%r13), %rcx
  movq %rcx, 32(%r12)
  movl 20(%r13), %ecx
  movq %rcx, 40(%r12)
  movq $0, 56(%r12)
  xorl %edi, %edi
  movq %r12, %rsi
  callq ib_crec_make
  movq %rax, %rdi
  callq ovl_push
  addq $64, %r12
  addq $48, %r13
  decq 16(%rsp)
  jmp ib_install__rec⸩

def b9 : Program := ⸨prog|
ib_install__done:
  movq 8(%rsp), %rax
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

theorem code_eq_text : code = ConLecheX86.Text.F11Inst1.fn.ib_install := by rfl

end ConLecheX86.Prove.F11.Blk.IIns
