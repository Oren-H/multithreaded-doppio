import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Env.InstallQuot

/-- `env_install_quot:` (11 instructions). -/
def b0 : Program := ⸨prog|
env_install_quot:
  testl %esi, %esi
  je env_install_quot__type
  cmpl $1, %esi
  je env_install_quot__ctor
  cmpl $2, %esi
  je env_install_quot__lift
  cmpl $3, %esi
  je env_install_quot__ind
  cmpl $4, %esi
  je env_install_quot__sound
  jmp cl_exhausted⸩

/-- `env_install_quot__tcopy:` (8 instructions). -/
def b4 : Program := ⸨prog|
env_install_quot__tcopy:
  movl (%rsi,%r9,4), %ecx
  movl %ecx, 48(%rax,%r9,4)
  addq $1, %r9
  cmpq %r8, %r9
  jne env_install_quot__tcopy
  testb $1, %r9b
  je env_install_quot__tdone
  movl $0, 48(%rax,%r9,4)⸩

/-- `env_install_quot__tdone:` (2 instructions). -/
def b5 : Program := ⸨prog|
env_install_quot__tdone:
  movl 8(%rdi), %edi
  jmp env_lit_res⸩

/-- `env_install_quot__lift:` (2 instructions). -/
def b6 : Program := ⸨prog|
env_install_quot__lift:
  movl $5, %esi
  jmp env_install_quot__rec⸩

/-- `env_install_quot__ind:` (1 instructions). -/
def b7 : Program := ⸨prog|
env_install_quot__ind:
  movl $4, %esi⸩

/-- `env_install_quot__rec:` (14 instructions). -/
def b8 : Program := ⸨prog|
env_install_quot__rec:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq %rdi, %r12
  movl %esi, %r13d
  movq 1112(%r14), %rax
  movl 12(%r12), %ecx
  leaq (%rax,%rcx,8), %rbx
  cmpl $0, (%rbx)
  je cl_exhausted
  movl 16(%r12), %eax
  xorl %ecx, %ecx⸩

/-- `env_install_quot__rcopy:` (8 instructions). -/
def b11 : Program := ⸨prog|
env_install_quot__rcopy:
  movl (%rsi,%r9,4), %ecx
  movl %ecx, 48(%rax,%r9,4)
  addq $1, %r9
  cmpq %r8, %r9
  jne env_install_quot__rcopy
  testb $1, %r9b
  je env_install_quot__rdone
  movl $0, 48(%rax,%r9,4)⸩

/-- `env_install_quot__rdone:` (7 instructions). -/
def b12 : Program := ⸨prog|
env_install_quot__rdone:
  movl 8(%r12), %edi
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp env_lit_res⸩

end ConLecheX86.Prove.Env.InstallQuot
