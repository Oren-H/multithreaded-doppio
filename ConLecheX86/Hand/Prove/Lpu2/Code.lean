import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.Version14

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.Lpu2.Code

set_option maxRecDepth 8192

/-- `lpu2_go:` (13 instructions). -/
def j0 : Program := ⸨prog|
lpu2_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  movl %edi, %ecx
  andl $0x1ffffe, %ecx
  cmpq %rdi, 4194304(%rbx,%rcx,8)
  jne lpu2_go__side
  movq 4194312(%rbx,%rcx,8), %rdx
  testq %rdx, %rdx
  js lpu2_go__side
  movq %rdx, %rax
  xorl %edx, %edx
  retq⸩

/-- `lpu2_go__side:` (8 instructions). -/
def j1 : Program := ⸨prog|
lpu2_go__side:
  movl %edi, %ecx
  andl $262142, %ecx
  addq %rcx, %rcx
  cmpq %rdi, 20971520(%rbx,%rcx,8)
  jne lpu2_go__miss
  movq 20971528(%rbx,%rcx,8), %rax
  movq 20971536(%rbx,%rcx,8), %rdx
  retq⸩

/-- `lpu2_go__miss:` (41 instructions). -/
def j2 : Program := ⸨prog|
lpu2_go__miss:
  cmpb $20, %al
  je lpu2_go__param
  pushq %rbp
  pushq %r13
  pushq %r12
  movq %rdi, %rbp
  xorl %r13d, %r13d
  xorl %r12d, %r12d
  cmpb $5, %al
  je lpu2_go__c3
  cmpb $4, %al
  je lpu2_go__w1h
  cmpb $7, %al
  je lpu2_go__c3
  cmpb $6, %al
  je lpu2_go__c3
  cmpb $3, %al
  je lpu2_go__w1l
  cmpb $21, %al
  je lpu2_go__list
  cmpb $17, %al
  je lpu2_go__w1l
  cmpb $18, %al
  je lpu2_go__two
  cmpb $19, %al
  je lpu2_go__two
  cmpb $2, %al
  je lpu2_go__w1h
  cmpb $11, %al
  je lpu2_go__w1h
  cmpb $8, %al
  je lpu2_go__let
  cmpb $1, %al
  je lpu2_go__mark
  cmpb $9, %al
  je lpu2_go__mark
  cmpb $10, %al
  je lpu2_go__mark
  cmpb $16, %al
  je lpu2_go__mark
  jmp cl_exhausted⸩

/-- `lpu2_go__c3:` (6 instructions). -/
def j3 : Program := ⸨prog|
lpu2_go__c3:
  movl 4(%r15,%rbp,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je lpu2_go__c3b
  callq lpu2_go
  movq %rax, %r13
  movq %rdx, %r12⸩

/-- `lpu2_go__c3b:` (2 instructions). -/
def j4 : Program := ⸨prog|
lpu2_go__c3b:
  movl 8(%r15,%rbp,4), %edi
  jmp lpu2_go__last⸩

/-- `lpu2_go__w1h:` (2 instructions). -/
def j5 : Program := ⸨prog|
lpu2_go__w1h:
  movl 12(%r15,%rbp,4), %edi
  jmp lpu2_go__last⸩

/-- `lpu2_go__w1l:` (2 instructions). -/
def j6 : Program := ⸨prog|
lpu2_go__w1l:
  movl 8(%r15,%rbp,4), %edi
  jmp lpu2_go__last⸩

/-- `lpu2_go__two:` (6 instructions). -/
def j7 : Program := ⸨prog|
lpu2_go__two:
  movl 8(%r15,%rbp,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je lpu2_go__twob
  callq lpu2_go
  movq %rax, %r13
  movq %rdx, %r12⸩

/-- `lpu2_go__twob:` (2 instructions). -/
def j8 : Program := ⸨prog|
lpu2_go__twob:
  movl 12(%r15,%rbp,4), %edi
  jmp lpu2_go__last⸩

/-- `lpu2_go__let:` (6 instructions). -/
def j9 : Program := ⸨prog|
lpu2_go__let:
  movl 8(%r15,%rbp,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je lpu2_go__letv
  callq lpu2_go
  movq %rax, %r13
  movq %rdx, %r12⸩

/-- `lpu2_go__letv:` (6 instructions). -/
def j10 : Program := ⸨prog|
lpu2_go__letv:
  movl 12(%r15,%rbp,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je lpu2_go__letb
  callq lpu2_go
  orq %rax, %r13
  orq %rdx, %r12⸩

/-- `lpu2_go__letb:` (1 instructions). -/
def j11 : Program := ⸨prog|
lpu2_go__letb:
  movl 24(%r15,%rbp,4), %edi⸩

/-- `lpu2_go__last:` (5 instructions). -/
def j12 : Program := ⸨prog|
lpu2_go__last:
  testl $512, 0(%r15,%rdi,4)
  je lpu2_go__mark
  callq lpu2_go
  orq %rax, %r13
  orq %rdx, %r12⸩

/-- `lpu2_go__mark:` (12 instructions). -/
def j13 : Program := ⸨prog|
lpu2_go__mark:
  movl %ebp, %ecx
  andl $262142, %ecx
  addq %rcx, %rcx
  movq %rbp, 20971520(%rbx,%rcx,8)
  movq %r13, 20971528(%rbx,%rcx,8)
  movq %r12, 20971536(%rbx,%rcx,8)
  movq %r13, %rax
  movq %r12, %rdx
  popq %r12
  popq %r13
  popq %rbp
  retq⸩

/-- `lpu2_go__list:` (2 instructions). -/
def j14 : Program := ⸨prog|
lpu2_go__list:
  subq $16, %rsp
  xorl %ecx, %ecx⸩

/-- `lpu2_go__lloop:` (13 instructions). -/
def j15 : Program := ⸨prog|
lpu2_go__lloop:
  cmpq 8(%r15,%rbp,4), %rcx
  je lpu2_go__lend
  leaq (%r15,%rbp,4), %rdx
  movl 16(%rdx,%rcx,4), %edi
  addq $1, %rcx
  testl $512, 0(%r15,%rdi,4)
  je lpu2_go__lloop
  movq %rcx, 0(%rsp)
  callq lpu2_go
  orq %rax, %r13
  orq %rdx, %r12
  movq 0(%rsp), %rcx
  jmp lpu2_go__lloop⸩

/-- `lpu2_go__lend:` (2 instructions). -/
def j16 : Program := ⸨prog|
lpu2_go__lend:
  addq $16, %rsp
  jmp lpu2_go__mark⸩

/-- `lpu2_go__param:` (6 instructions). -/
def j17 : Program := ⸨prog|
lpu2_go__param:
  movq %rcx, %r11
  movl 8(%r15,%rdi,4), %edx
  movl 256(%rbx), %r8d
  cmpl $63, %r8d
  jbe lpu2_go__pc
  movl $63, %r8d⸩

/-- `lpu2_go__pc:` (1 instructions). -/
def j18 : Program := ⸨prog|
lpu2_go__pc:
  xorl %ecx, %ecx⸩

/-- `lpu2_go__scan:` (6 instructions). -/
def j19 : Program := ⸨prog|
lpu2_go__scan:
  cmpq %r8, %rcx
  je lpu2_go__d2
  cmpl %edx, 0(%rbx,%rcx,4)
  je lpu2_go__b1
  addq $1, %rcx
  jmp lpu2_go__scan⸩

/-- `lpu2_go__b1:` (4 instructions). -/
def j20 : Program := ⸨prog|
lpu2_go__b1:
  movl $1, %eax
  shlq %cl, %rax
  xorl %edx, %edx
  jmp lpu2_go__keep⸩

/-- `lpu2_go__d2:` (4 instructions). -/
def j21 : Program := ⸨prog|
lpu2_go__d2:
  movl 768(%rbx), %r8d
  cmpl $63, %r8d
  jbe lpu2_go__pc2
  movl $63, %r8d⸩

/-- `lpu2_go__pc2:` (1 instructions). -/
def j22 : Program := ⸨prog|
lpu2_go__pc2:
  xorl %ecx, %ecx⸩

/-- `lpu2_go__scan2:` (6 instructions). -/
def j23 : Program := ⸨prog|
lpu2_go__scan2:
  cmpq %r8, %rcx
  je lpu2_go__new2
  cmpl %edx, 512(%rbx,%rcx,4)
  je lpu2_go__b2
  addq $1, %rcx
  jmp lpu2_go__scan2⸩

/-- `lpu2_go__new2:` (5 instructions). -/
def j24 : Program := ⸨prog|
lpu2_go__new2:
  cmpl $63, %ecx
  jae lpu2_go__other2
  movl %edx, 512(%rbx,%rcx,4)
  leal 1(%rcx), %r8d
  movl %r8d, 768(%rbx)⸩

/-- `lpu2_go__b2:` (3 instructions). -/
def j25 : Program := ⸨prog|
lpu2_go__b2:
  movl $1, %edx
  shlq %cl, %rdx
  xorl %eax, %eax⸩

/-- `lpu2_go__keep:` (4 instructions). -/
def j26 : Program := ⸨prog|
lpu2_go__keep:
  movq %rdi, 20971520(%rbx,%r11,8)
  movq %rax, 20971528(%rbx,%r11,8)
  movq %rdx, 20971536(%rbx,%r11,8)
  retq⸩

/-- `lpu2_go__other2:` (3 instructions). -/
def j27 : Program := ⸨prog|
lpu2_go__other2:
  xorl %eax, %eax
  movabsq $9223372036854775808, %rdx
  retq⸩

/-- `lpu2_subset:` (2 instructions). -/
def j28 : Program := ⸨prog|
lpu2_subset:
  movl 0(%rdi), %r8d
  movq %rsi, %r10⸩

/-- `lpu2_subset__b1:` (8 instructions). -/
def j29 : Program := ⸨prog|
lpu2_subset__b1:
  testq %r10, %r10
  je lpu2_subset__m2
  bsrq %r10, %rcx
  movl $1, %eax
  shlq %cl, %rax
  xorq %rax, %r10
  movl 0(%rbx,%rcx,4), %eax
  xorl %r9d, %r9d⸩

/-- `lpu2_subset__p1:` (6 instructions). -/
def j30 : Program := ⸨prog|
lpu2_subset__p1:
  cmpq %r8, %r9
  je lpu2_subset__no
  cmpl %eax, 4(%rdi,%r9,4)
  je lpu2_subset__b1
  addq $1, %r9
  jmp lpu2_subset__p1⸩

/-- `lpu2_subset__m2:` (1 instructions). -/
def j31 : Program := ⸨prog|
lpu2_subset__m2:
  movq %rdx, %r10⸩

/-- `lpu2_subset__b2:` (8 instructions). -/
def j32 : Program := ⸨prog|
lpu2_subset__b2:
  testq %r10, %r10
  je lpu2_subset__yes
  bsrq %r10, %rcx
  movl $1, %eax
  shlq %cl, %rax
  xorq %rax, %r10
  movl 512(%rbx,%rcx,4), %eax
  xorl %r9d, %r9d⸩

/-- `lpu2_subset__p2:` (6 instructions). -/
def j33 : Program := ⸨prog|
lpu2_subset__p2:
  cmpq %r8, %r9
  je lpu2_subset__no
  cmpl %eax, 4(%rdi,%r9,4)
  je lpu2_subset__b2
  addq $1, %r9
  jmp lpu2_subset__p2⸩

/-- `lpu2_subset__yes:` (2 instructions). -/
def j34 : Program := ⸨prog|
lpu2_subset__yes:
  movl $1, %eax
  retq⸩

/-- `lpu2_subset__no:` (2 instructions). -/
def j35 : Program := ⸨prog|
lpu2_subset__no:
  xorl %eax, %eax
  retq⸩

def codeGo : Program := j0 ++ j1 ++ j2 ++ j3 ++ j4 ++ j5 ++ j6 ++ j7 ++ j8 ++ j9 ++ j10 ++ j11 ++ j12 ++ j13 ++ j14 ++ j15 ++ j16 ++ j17 ++ j18 ++ j19 ++ j20 ++ j21 ++ j22 ++ j23 ++ j24 ++ j25 ++ j26 ++ j27
def codeSub : Program := j28 ++ j29 ++ j30 ++ j31 ++ j32 ++ j33 ++ j34 ++ j35

theorem code_eq_text : ConLecheX86.Text.Version14.fn.lpu2 = codeGo ++ codeSub := by rfl

end ConLecheX86.Hand.Prove.Lpu2.Code
