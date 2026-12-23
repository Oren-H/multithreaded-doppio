import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F7.EtaCert

/-- `eta_cert:` (12 instructions). -/
def b0 : Program := ⸨prog|
eta_cert:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movl %edx, %r12d
  movq %rcx, %r13
  movl %r12d, %edx⸩

/-- `eta_cert__hd:` (5 instructions). -/
def b1 : Program := ⸨prog|
eta_cert__hd:
  movzbl 0(%r15,%rdx,8), %ecx
  cmpl $5, %ecx
  jne eta_cert__hd_end
  movl 8(%r15,%rdx,8), %edx
  jmp eta_cert__hd⸩

/-- `eta_cert__hd_end:` (56 instructions). -/
def b2 : Program := ⸨prog|
eta_cert__hd_end:
  cmpl $6, %ecx
  je eta_cert__false
  cmpl $8, %ecx
  je eta_cert__false
  cmpl $1, %ecx
  je eta_cert__false
  movl %r12d, %edi
  movl $1, %esi
  movq %r13, %rdx
  callq infer
  movl %eax, %edi
  movq %r13, %rsi
  callq whnf
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $7, %ecx
  jne eta_cert__false
  movl 12(%r15,%rax,8), %ecx
  movq %rcx, 0(%rsp)
  movl 8(%r15,%rax,8), %edi
  movl %ebx, %esi
  movq %r13, %rdx
  callq defeq
  testl %eax, %eax
  je eta_cert__false
  movq %r13, %rdi
  movl %ebx, %esi
  callq st_mk_fvar
  movq %rax, 8(%rsp)
  movl %ebp, %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebp
  movl %r12d, %edi
  movq 8(%rsp), %rsi
  callq st_mk_app
  movl %ebp, %edi
  movl %eax, %esi
  leaq 1(%r13), %rdx
  callq defeq
  testl %eax, %eax
  je eta_cert__false
  movl %ebp, %edi
  xorl %esi, %esi
  leaq 1(%r13), %rdx
  callq infer
  movl %eax, %ebx
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  xorl %edx, %edx
  callq inst1_m
  movl %ebx, %edi
  movl %eax, %esi
  leaq 1(%r13), %rdx
  callq defeq
  jmp eta_cert__out⸩

/-- `eta_cert__false:` (1 instructions). -/
def b3 : Program := ⸨prog|
eta_cert__false:
  xorl %eax, %eax⸩

/-- `eta_cert__out:` (6 instructions). -/
def b4 : Program := ⸨prog|
eta_cert__out:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.Prove.F7.EtaCert

namespace ConLecheX86.Prove.F7.StructEtaFull

end ConLecheX86.Prove.F7.StructEtaFull

namespace ConLecheX86.Prove.F7.StructEtaExpand

end ConLecheX86.Prove.F7.StructEtaExpand

namespace ConLecheX86.Prove.F7.StructEtaCert

end ConLecheX86.Prove.F7.StructEtaCert
