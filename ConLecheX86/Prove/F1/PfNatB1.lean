import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PfNat

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.PfNatB1

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsNat

def b0 : Program := ⸨prog|
pf_nat:
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je pf_nat__long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je pf_nat__nodigit
  testb %al, %al
  je pf_nat__zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  retq⸩

def b1 : Program := ⸨prog|
pf_nat__zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  retq⸩

def b2 : Program := ⸨prog|
pf_nat__nodigit:
  cmpb $29, %al
  jne pf_nat__none
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  retq⸩

def b3 : Program := ⸨prog|
pf_nat__long:
  testb %al, %al
  je cl_reject
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  jmp pf_nat__test⸩

def b4 : Program := ⸨prog|
pf_nat__body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

def b5 : Program := ⸨prog|
pf_nat__test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe pf_nat__body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  retq⸩

def b6 : Program := ⸨prog|
pf_nat__none:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

end ConLecheX86.Prove.F1.PfNatB1
