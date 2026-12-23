import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Env.InstallQuotCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Env.InstallQuot

open_if_ns ConLecheX86.Prove.Env.InstallQuot
/-- `env_install_quot__ctor:` (14 instructions). -/
def b1 : Program := ⸨prog|
env_install_quot__ctor:
  movl 8(%rdi), %eax
  cmpl $0, 16(%r15,%rax,4)
  jne cl_reject
  movl $5, %edx
  movl 16(%rdi), %ecx
  movl 8236(%r14), %r8d
  movl $1, %r9d
  shlq $32, %r9
  orq $2, %r9
  movq 1112(%r14), %rax
  movl 12(%rdi), %esi
  leaq (%rax,%rsi,8), %rsi
  movl 8(%rdi), %edi
  jmp env_install_cv⸩

/-- `env_install_quot__sound:` (12 instructions). -/
def b2 : Program := ⸨prog|
env_install_quot__sound:
  movl 8(%rdi), %eax
  cmpl $0, 16(%r15,%rax,4)
  jne cl_reject
  movl $1, %edx
  movl 16(%rdi), %ecx
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  movq 1112(%r14), %rax
  movl 12(%rdi), %esi
  leaq (%rax,%rsi,8), %rsi
  movl 8(%rdi), %edi
  jmp env_install_cv⸩

/-- `env_install_quot__type:` (49 instructions). -/
def b3 : Program := ⸨prog|
env_install_quot__type:
  movl 8(%rdi), %eax
  cmpl $0, 16(%r15,%rax,4)
  jne cl_reject
  movq 1112(%r14), %rsi
  movl 12(%rdi), %eax
  leaq (%rsi,%rax,8), %rsi
  movl (%rsi), %r11d
  addq $2, %r11
  shrq %r11
  leaq 2(%r11), %r9
  addq $6, %r9
  movq 1264(%r14), %r10
  movq 1256(%r14), %rax
  subq %rax, %r10
  shrq $3, %r10
  cmpq %r9, %r10
  jb cl_exhausted
  movq %rax, %r10
  subq 1248(%r14), %r10
  shrq $3, %r10
  movq %r9, %rcx
  shlq $32, %rcx
  orq $4, %rcx
  movq %rcx, 0(%rax)
  leaq 6(%r10), %rcx
  shlq $32, %rcx
  movl 8(%rdi), %edx
  orq %rdx, %rcx
  movq %rcx, 8(%rax)
  movl 16(%rdi), %ecx
  movq %rcx, 16(%rax)
  movq $0, 24(%rax)
  leaq 6(%r10,%r11), %rcx
  leaq 1(%rcx), %rdx
  shlq $32, %rdx
  orq %rdx, %rcx
  movq %rcx, 32(%rax)
  movq $0, 40(%rax)
  leaq (%rax,%r11,8), %rcx
  movq $0, 48(%rcx)
  addq $8, %rcx
  movq $0, 48(%rcx)
  leaq (%rax,%r9,8), %rcx
  movq %rcx, 1256(%r14)
  movl 8(%rdi), %edx
  movl %r10d, 16(%r15,%rdx,4)
  movl (%rsi), %r8d
  addq $1, %r8
  xorl %r9d, %r9d⸩

/-- `env_install_quot__dom:` (28 instructions). -/
def b9 : Program := ⸨prog|
env_install_quot__dom:
  cmpb $7, 0(%r15,%rax,4)
  jne cl_exhausted
  movl 4(%r15,%rax,4), %r8d
  movl 8(%r15,%rax,4), %edx
  movq %r8, (%rsp,%rcx,8)
  movl %edx, %eax
  addq $1, %rcx
  cmpq %r13, %rcx
  jne env_install_quot__dom
  movl 4(%rbx), %edi
  callq st_mk_lparam
  movq %rax, 40(%rsp)
  leaq -1(%r13), %rdi
  callq st_mk_bvar
  movq %rax, %rbx
  leaq -3(%r13), %rdi
  callq st_mk_bvar
  movq %rax, %rbp
  xorl %edi, %edi
  callq st_mk_bvar
  movq %rbp, %rdi
  movq %rax, %rsi
  callq st_mk_app
  movq %rbx, %rdi
  movq %rax, %rsi
  callq st_mk_lam
  movq %rax, %rbx
  movq %r13, %rbp⸩

/-- `env_install_quot__lam:` (75 instructions). -/
def b10 : Program := ⸨prog|
env_install_quot__lam:
  subq $1, %rbp
  movq (%rsp,%rbp,8), %rdi
  movq %rbx, %rsi
  callq st_mk_lam
  movq %rax, %rbx
  testq %rbp, %rbp
  jne env_install_quot__lam
  movl 8(%r12), %eax
  cmpl $0, 16(%r15,%rax,4)
  jne cl_reject
  movq 1112(%r14), %rsi
  movl 12(%r12), %eax
  leaq (%rsi,%rax,8), %rsi
  movl (%rsi), %r11d
  addq $2, %r11
  shrq %r11
  leaq 4(%r11), %r9
  addq $6, %r9
  movq 1264(%r14), %r10
  movq 1256(%r14), %rax
  subq %rax, %r10
  shrq $3, %r10
  cmpq %r9, %r10
  jb cl_exhausted
  movq %rax, %r10
  subq 1248(%r14), %r10
  shrq $3, %r10
  movq %r9, %rcx
  shlq $32, %rcx
  orq $6, %rcx
  movq %rcx, 0(%rax)
  leaq 6(%r10), %rcx
  shlq $32, %rcx
  movl 8(%r12), %edx
  orq %rdx, %rcx
  movq %rcx, 8(%rax)
  movl 16(%r12), %ecx
  movq %rcx, 16(%rax)
  movq %r13, %rcx
  shlq $32, %rcx
  orq %r13, %rcx
  movq %rcx, 24(%rax)
  leaq 6(%r10,%r11), %rdx
  movq %rdx, %rcx
  shlq $32, %rcx
  orq $1, %rcx
  movq %rcx, 32(%rax)
  movq $0, 40(%rax)
  leaq (%rax,%r11,8), %r8
  movl $1, %ecx
  shlq $32, %rcx
  movl 8240(%r14), %edi
  orq %rdi, %rcx
  movq %rcx, 48(%r8)
  addq $8, %r8
  leaq 2(%rdx), %rcx
  shlq $32, %rcx
  movl %ebx, %edi
  orq %rdi, %rcx
  movq %rcx, 48(%r8)
  addq $8, %r8
  movl $1, %ecx
  shlq $32, %rcx
  orq $2, %rcx
  movq %rcx, 48(%r8)
  addq $8, %r8
  movl 40(%rsp), %ecx
  movq %rcx, 48(%r8)
  leaq (%rax,%r9,8), %rcx
  movq %rcx, 1256(%r14)
  movl 8(%r12), %edx
  movl %r10d, 16(%r15,%rdx,4)
  movl (%rsi), %r8d
  addq $1, %r8
  xorl %r9d, %r9d⸩

def code : Program := ConLecheX86.Prove.Env.InstallQuot.b0 ++ b1 ++ b2 ++ b3 ++ ConLecheX86.Prove.Env.InstallQuot.b4 ++ ConLecheX86.Prove.Env.InstallQuot.b5 ++ ConLecheX86.Prove.Env.InstallQuot.b6 ++ ConLecheX86.Prove.Env.InstallQuot.b7 ++ ConLecheX86.Prove.Env.InstallQuot.b8 ++ b9 ++ b10 ++ ConLecheX86.Prove.Env.InstallQuot.b11 ++ ConLecheX86.Prove.Env.InstallQuot.b12

end ConLecheX86.F2.Prove.Env.InstallQuot
