import ConLecheX86Text.Version26
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Env.OvlPush
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

def b0 : Program := ⸨prog|
ovl_push:
  movq %rdi, %r10
  movq %rdi, %r11
  subq 1392(%r14), %r11
  cmpq $201326592, %r11
  jae cl_exhausted
  testl $7, %r11d
  jne cl_exhausted
  shrq $3, %r11
  movl 8(%r10), %edi
  testl %edi, %edi
  je cl_exhausted
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne cl_exhausted
  movq 536(%r14), %r9
  cmpq $1048576, %r9
  jae cl_exhausted
  cmpl $268435456, 528(%r14)
  jae cl_exhausted
  movq 1448(%r14), %rsi
  movl %edi, %ecx
  andl $2097151, %ecx⸩

/-- `ovl_push__probe:` (10 instructions): the probe loop over OVLMAP, one fuel unit per back-edge. -/
def b1 : Program := ⸨prog|
ovl_push__probe:
  movq (%rsi,%rcx,8), %r8
  testq %r8, %r8
  je ovl_push__put
  cmpl %edi, %r8d
  je ovl_push__put
  addl $1, %ecx
  andl $2097151, %ecx
  subq $1, 64(%r14)
  jb cl_exhausted
  jmp ovl_push__probe⸩

/-- `ovl_push__put:` (18 instructions): the entry, the slot, `S_OVL_N`, the generation, the pairs' number and room. -/
def b2 : Program := ⸨prog|
ovl_push__put:
  movq %r9, %rax
  shlq $4, %rax
  addq 1400(%r14), %rax
  shlq $32, %r11
  movq %r11, %rdx
  orq %rcx, %rdx
  orq %rdi, %r11
  movq %r8, (%rax)
  movq %rdx, 8(%rax)
  movq %r11, (%rsi,%rcx,8)
  addq $1, %r9
  movq %r9, 536(%r14)
  addl $1, 528(%r14)
  cmpl $2147483648, 3860(%r14)
  jae cl_exhausted
  addl $1, 3860(%r14)
  movl $0, 3856(%r14)
  retq⸩

def code : Program := b0 ++ b1 ++ b2

end ConLecheX86.F2.Prove.Env.OvlPush
