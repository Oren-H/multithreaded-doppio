import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.Lpu.Code

set_option maxRecDepth 8192

/-- `lpu_go:` (5 instructions). -/
def k0 : Program := ⸨prog|
lpu_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  testl $512, %eax
  je lpu_go__zero⸩

/-- `lpu_go__t:` (6 instructions). -/
def k1 : Program := ⸨prog|
lpu_go__t:
  movl %edi, %ecx
  andl $0x1ffffe, %ecx
  cmpq %rdi, 4194304(%rbx,%rcx,8)
  jne lpu_go_m__miss
  movq 4194312(%rbx,%rcx,8), %rax
  retq⸩

/-- `lpu_go__zero:` (2 instructions). -/
def k2 : Program := ⸨prog|
lpu_go__zero:
  xorl %eax, %eax
  retq⸩

/-- `lpu_go__other:` (4 instructions). -/
def k3 : Program := ⸨prog|
lpu_go__other:
  movabsq $9223372036854775808, %rax
  movq %rdi, 4194304(%rbx,%rcx,8)
  movq %rax, 4194312(%rbx,%rcx,8)
  retq⸩

/-- `lpu_go__param:` (5 instructions). -/
def k4 : Program := ⸨prog|
lpu_go__param:
  movl 8(%r15,%rdi,4), %edx
  movl 256(%rbx), %r8d
  cmpl $63, %r8d
  jbe lpu_go__pc
  movl $63, %r8d⸩

/-- `lpu_go__pc:` (1 instructions). -/
def k5 : Program := ⸨prog|
lpu_go__pc:
  xorl %r9d, %r9d⸩

/-- `lpu_go__scan:` (6 instructions). -/
def k6 : Program := ⸨prog|
lpu_go__scan:
  cmpq %r8, %r9
  je lpu_go__new
  cmpl %edx, 0(%rbx,%r9,4)
  je lpu_go__bit
  addq $1, %r9
  jmp lpu_go__scan⸩

/-- `lpu_go__new:` (5 instructions). -/
def k7 : Program := ⸨prog|
lpu_go__new:
  cmpl $63, %r9d
  jae lpu_go__other
  movl %edx, 0(%rbx,%r9,4)
  leal 1(%r9), %r8d
  movl %r8d, 256(%rbx)⸩

/-- `lpu_go__bit:` (7 instructions). -/
def k8 : Program := ⸨prog|
lpu_go__bit:
  movq %rcx, %r8
  movl %r9d, %ecx
  movl $1, %eax
  shlq %cl, %rax
  movq %rdi, 4194304(%rbx,%r8,8)
  movq %rax, 4194312(%rbx,%r8,8)
  retq⸩

/-- `lpu_go_m__miss:` (2 instructions): an app node falls into `lpu_go_m__fr`. -/
def k9a : Program := ⸨prog|
lpu_go_m__miss:
  cmpb $5, %al
  jne lpu_go__miss2⸩

/-- `lpu_go_m__fr:` (9 instructions): a node with two children (`app`, `lam`, `forallE`): the handle pushed, the first child's slot. -/
def k9b : Program := ⸨prog|
lpu_go_m__fr:
  pushq %rdi
  movl 4(%r15,%rdi,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je lpu_go_m__c3z
  movl %edi, %ecx
  andl $0x1ffffe, %ecx
  cmpq %rdi, 4194304(%rbx,%rcx,8)
  jne lpu_go_m__c1m
  movq 4194312(%rbx,%rcx,8), %rax⸩

/-- `lpu_go__miss2:` (39 instructions). -/
def k9 : Program := ⸨prog|
lpu_go__miss2:
  cmpb $6, %al
  je lpu_go_m__fr
  cmpb $7, %al
  je lpu_go_m__fr
  cmpb $20, %al
  je lpu_go__param
  cmpb $11, %al
  je lpu_go__down
  cmpb $2, %al
  je lpu_go__down
  cmpb $8, %al
  je lpu_go__let
  pushq %rbp
  pushq %r13
  pushq %r12
  movq %rdi, %rbp
  movq %rcx, %r12
  xorl %r13d, %r13d
  cmpb $4, %al
  je lpu_go__w1h
  cmpb $3, %al
  je lpu_go__w1l
  cmpb $21, %al
  je lpu_go__list
  cmpb $17, %al
  je lpu_go__w1l
  cmpb $18, %al
  je lpu_go__two
  cmpb $19, %al
  je lpu_go__two
  cmpb $1, %al
  je lpu_go_m__mark
  cmpb $9, %al
  je lpu_go_m__mark
  cmpb $10, %al
  je lpu_go_m__mark
  cmpb $16, %al
  je lpu_go_m__mark
  jmp cl_exhausted⸩

/-- `lpu_go__down:` (4 instructions): the handle alone pushed, the child at unit `h + 3`. -/
def k9c : Program := ⸨prog|
lpu_go__down:
  pushq %rdi
  movl 12(%r15,%rdi,4), %edi
  callq lpu_go
  jmp lpu_go_m__put⸩

/-- `lpu_go__w1h:` (4 instructions). -/
def k10 : Program := ⸨prog|
lpu_go__w1h:
  movl 12(%r15,%rbp,4), %edi
  callq lpu_go
  movq %rax, %r13
  jmp lpu_go_m__mark⸩

/-- `lpu_go__w1l:` (4 instructions). -/
def k11 : Program := ⸨prog|
lpu_go__w1l:
  movl 8(%r15,%rbp,4), %edi
  callq lpu_go
  movq %rax, %r13
  jmp lpu_go_m__mark⸩

/-- `lpu_go__two:` (7 instructions). -/
def k12 : Program := ⸨prog|
lpu_go__two:
  movl 8(%r15,%rbp,4), %edi
  callq lpu_go
  movq %rax, %r13
  movl 12(%r15,%rbp,4), %edi
  callq lpu_go
  orq %rax, %r13
  jmp lpu_go_m__mark⸩

/-- `lpu_go__let:` (17 instructions). -/
def k13 : Program := ⸨prog|
lpu_go__let:
  pushq %rdi
  movl 8(%r15,%rdi,4), %edi
  callq lpu_go
  pushq %rax
  subq $8, %rsp
  movq 16(%rsp), %rdi
  movl 12(%r15,%rdi,4), %edi
  callq lpu_go
  orq %rax, 8(%rsp)
  movq 16(%rsp), %rdi
  movl 24(%r15,%rdi,4), %edi
  callq lpu_go
  addq $8, %rsp
  popq %rcx
  orq %rcx, %rax
  jmp lpu_go_m__put⸩

/-- `lpu_go__list:` (1 instructions). -/
def k14 : Program := ⸨prog|
lpu_go__list:
  xorl %r12d, %r12d⸩

/-- `lpu_go__lloop:` (8 instructions). -/
def k15 : Program := ⸨prog|
lpu_go__lloop:
  cmpq 8(%r15,%rbp,4), %r12
  je lpu_go__lend
  leaq (%r15,%rbp,4), %rcx
  movl 16(%rcx,%r12,4), %edi
  callq lpu_go
  orq %rax, %r13
  addq $1, %r12
  jmp lpu_go__lloop⸩

/-- `lpu_go__lend:` (3 instructions). -/
def k16 : Program := ⸨prog|
lpu_go__lend:
  movl %ebp, %r12d
  andl $0x1ffffe, %r12d
  jmp lpu_go_m__mark⸩

/-- `lpu_go_m__k1:` (9 instructions): the second child's slot. -/
def k17 : Program := ⸨prog|
lpu_go_m__k1:
  movq 0(%rsp), %rdi
  movl 8(%r15,%rdi,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je lpu_go_m__put
  movl %edi, %ecx
  andl $0x1ffffe, %ecx
  cmpq %rdi, 4194304(%rbx,%rcx,8)
  jne lpu_go_m__c2m
  orq 4194312(%rbx,%rcx,8), %rax⸩

/-- `lpu_go_m__put:` (6 instructions): the node's slot. -/
def k18 : Program := ⸨prog|
lpu_go_m__put:
  popq %rdi
  movl %edi, %ecx
  andl $0x1ffffe, %ecx
  movq %rdi, 4194304(%rbx,%rcx,8)
  movq %rax, 4194312(%rbx,%rcx,8)
  retq⸩

/-- `lpu_go_m__c1m:` (2 instructions). -/
def k19 : Program := ⸨prog|
lpu_go_m__c1m:
  callq lpu_go_m
  jmp lpu_go_m__k1⸩

/-- `lpu_go_m__c2m:` (7 instructions). -/
def k20 : Program := ⸨prog|
lpu_go_m__c2m:
  pushq %rax
  subq $8, %rsp
  callq lpu_go_m
  addq $8, %rsp
  popq %rcx
  orq %rcx, %rax
  jmp lpu_go_m__put⸩

/-- `lpu_go_m__mark:` (7 instructions). -/
def k21 : Program := ⸨prog|
lpu_go_m__mark:
  movq %rbp, 4194304(%rbx,%r12,8)
  movq %r13, 4194312(%rbx,%r12,8)
  movq %r13, %rax
  popq %r12
  popq %r13
  popq %rbp
  retq⸩

/-- `lpu_go_m__c3z:` (2 instructions). -/
def k21a : Program := ⸨prog|
lpu_go_m__c3z:
  xorl %eax, %eax
  jmp lpu_go_m__k1⸩

/-- `lpu_go_set:` (4 instructions). -/
def k22 : Program := ⸨prog|
lpu_go_set:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  jmp lpu_go__t⸩

/-- `lpu_go_m:` (3 instructions): falls into `lpu_go_m__miss`. -/
def k23 : Program := ⸨prog|
lpu_go_m:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax⸩

/-- `lpu_subset:` (5 instructions). -/
def k24 : Program := ⸨prog|
lpu_subset:
  movl 0(%rdi), %r8d
  movl 256(%rbx), %r10d
  cmpl $63, %r10d
  jbe lpu_subset__c
  movl $63, %r10d⸩

/-- `lpu_subset__c:` (2 instructions). -/
def k25 : Program := ⸨prog|
lpu_subset__c:
  testq %rsi, %rsi
  je lpu_subset__yes⸩

/-- `lpu_subset__b:` (5 instructions). -/
def k26 : Program := ⸨prog|
lpu_subset__b:
  bsrq %rsi, %rcx
  cmpq %r10, %rcx
  jae lpu_subset__no
  movl 0(%rbx,%rcx,4), %edx
  xorl %r9d, %r9d⸩

/-- `lpu_subset__s:` (6 instructions). -/
def k27 : Program := ⸨prog|
lpu_subset__s:
  cmpq %r8, %r9
  je lpu_subset__no
  cmpl %edx, 4(%rdi,%r9,4)
  je lpu_subset__f
  addq $1, %r9
  jmp lpu_subset__s⸩

/-- `lpu_subset__f:` (4 instructions). -/
def k28 : Program := ⸨prog|
lpu_subset__f:
  movl $1, %r11d
  shlq %cl, %r11
  xorq %r11, %rsi
  jne lpu_subset__b⸩

/-- `lpu_subset__yes:` (2 instructions). -/
def k29 : Program := ⸨prog|
lpu_subset__yes:
  movl $1, %eax
  retq⸩

/-- `lpu_subset__no:` (2 instructions). -/
def k30 : Program := ⸨prog|
lpu_subset__no:
  xorl %eax, %eax
  retq⸩

def codeGo : Program := k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ k9c ++ k10 ++ k11 ++ k12 ++ k13 ++ k14 ++ k15 ++ k16
def codeSet : Program := k22
def codeM : Program := k23 ++ k9a ++ k9b ++ k17 ++ k18 ++ k19 ++ k20 ++ k21a ++ k21
def codeSub : Program := k24 ++ k25 ++ k26 ++ k27 ++ k28 ++ k29 ++ k30

end ConLecheX86.Hand.Prove.Lpu.Code
