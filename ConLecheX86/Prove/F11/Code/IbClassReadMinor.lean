import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Class1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Code.IbClassReadMinor

/-- `ib_class_of_motive_var:` (5 instructions). -/
def b0 : Program := ⸨prog|
ib_class_of_motive_var:
  cmpq %rdi, %rcx
  jb ib_class_of_motive_var__no
  movq %rcx, %r11
  subq %rdi, %r11
  xorl %eax, %eax⸩

/-- `ib_class_of_motive_var__loop:` (7 instructions). -/
def b1 : Program := ⸨prog|
ib_class_of_motive_var__loop:
  cmpq %rdx, %rax
  je ib_class_of_motive_var__no
  movl 0(%rsi,%rax,4), %r10d
  cmpq %r11, %r10
  je ib_class_of_motive_var__ret
  addq $1, %rax
  jmp ib_class_of_motive_var__loop⸩

/-- `ib_class_of_motive_var__no:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_class_of_motive_var__no:
  movq $-1, %rax⸩

/-- `ib_class_of_motive_var__ret:` (1 instructions). -/
def b3 : Program := ⸨prog|
ib_class_of_motive_var__ret:
  retq⸩

/-- `ib_class_read_minor:` (14 instructions). -/
def b4 : Program := ⸨prog|
ib_class_read_minor:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rdi, 8(%rsp)
  movq %rsi, 16(%rsp)
  movq %rdx, 24(%rsp)
  movq %rcx, 32(%rsp)
  movq %r9, 40(%rsp)
  movl %r8d, %eax
  xorl %ebx, %ebx⸩

/-- `ib_class_read_minor__cnt:` (6 instructions). -/
def b5 : Program := ⸨prog|
ib_class_read_minor__cnt:
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $7, %ecx
  jne ib_class_read_minor__cnt_done
  movl 12(%r15,%rax,8), %eax
  addq $1, %rbx
  jmp ib_class_read_minor__cnt⸩

/-- `ib_class_read_minor__cnt_done:` (9 instructions). -/
def b6 : Program := ⸨prog|
ib_class_read_minor__cnt_done:
  movq %rbx, %rdi
  movl %r8d, %esi
  movq 32(%rsp), %rdx
  callq ib_open_pis
  testq %rax, %rax
  je ib_class_read_minor__none
  movq %rdx, %rbp
  movl %eax, %r12d
  movl %eax, %ecx⸩

/-- `ib_class_read_minor__hd1:` (5 instructions). -/
def b7 : Program := ⸨prog|
ib_class_read_minor__hd1:
  movzbl 0(%r15,%rcx,8), %edx
  cmpl $5, %edx
  jne ib_class_read_minor__hd1_done
  movl 8(%r15,%rcx,8), %ecx
  jmp ib_class_read_minor__hd1⸩

/-- `ib_class_read_minor__hd1_done:` (14 instructions). -/
def b8 : Program := ⸨prog|
ib_class_read_minor__hd1_done:
  cmpl $2, %edx
  jne ib_class_read_minor__none
  movl 8(%r15,%rcx,8), %ecx
  movq 8(%rsp), %rdi
  movq 16(%rsp), %rsi
  movq 24(%rsp), %rdx
  callq ib_class_of_motive_var
  testq %rax, %rax
  js ib_class_read_minor__none
  movq %rax, %r13
  movzbl 0(%r15,%r12,8), %edx
  cmpl $5, %edx
  jne ib_class_read_minor__none
  movl 12(%r15,%r12,8), %ecx⸩

/-- `ib_class_read_minor__hd2:` (5 instructions). -/
def b9 : Program := ⸨prog|
ib_class_read_minor__hd2:
  movzbl 0(%r15,%rcx,8), %edx
  cmpl $5, %edx
  jne ib_class_read_minor__hd2_done
  movl 8(%r15,%rcx,8), %ecx
  jmp ib_class_read_minor__hd2⸩

/-- `ib_class_read_minor__hd2_done:` (11 instructions). -/
def b10 : Program := ⸨prog|
ib_class_read_minor__hd2_done:
  cmpl $4, %edx
  jne ib_class_read_minor__none
  movl 8(%r15,%rcx,8), %eax
  movq %rax, 48(%rsp)
  leaq 0(,%rbx,8), %rdi
  callq ib_alloc
  movq %rax, %r12
  movq 8(%rsp), %rdi
  movq 16(%rsp), %rsi
  movq 24(%rsp), %rdx
  xorl %r8d, %r8d⸩

/-- `ib_class_read_minor__ih:` (4 instructions). -/
def b11 : Program := ⸨prog|
ib_class_read_minor__ih:
  testq %rbx, %rbx
  je ib_class_read_minor__ih_done
  movl 0(%rbp), %eax
  movl 12(%r15,%rax,8), %eax⸩

/-- `ib_class_read_minor__pr:` (5 instructions). -/
def b12 : Program := ⸨prog|
ib_class_read_minor__pr:
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $7, %ecx
  jne ib_class_read_minor__pr_done
  movl 12(%r15,%rax,8), %eax
  jmp ib_class_read_minor__pr⸩

/-- `ib_class_read_minor__pr_done:` (1 instructions). -/
def b13 : Program := ⸨prog|
ib_class_read_minor__pr_done:
  movl %eax, %r9d⸩

/-- `ib_class_read_minor__h3:` (5 instructions). -/
def b14 : Program := ⸨prog|
ib_class_read_minor__h3:
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $5, %ecx
  jne ib_class_read_minor__h3_done
  movl 8(%r15,%rax,8), %eax
  jmp ib_class_read_minor__h3⸩

/-- `ib_class_read_minor__h3_done:` (10 instructions). -/
def b15 : Program := ⸨prog|
ib_class_read_minor__h3_done:
  cmpl $2, %ecx
  jne ib_class_read_minor__ih_next
  movl 8(%r15,%rax,8), %ecx
  callq ib_class_of_motive_var
  testq %rax, %rax
  js ib_class_read_minor__ih_next
  movzbl 0(%r15,%r9,8), %ecx
  cmpl $5, %ecx
  jne ib_class_read_minor__ih_next
  movl 12(%r15,%r9,8), %ecx⸩

/-- `ib_class_read_minor__h4:` (5 instructions). -/
def b16 : Program := ⸨prog|
ib_class_read_minor__h4:
  movzbl 0(%r15,%rcx,8), %r10d
  cmpl $5, %r10d
  jne ib_class_read_minor__h4_done
  movl 8(%r15,%rcx,8), %ecx
  jmp ib_class_read_minor__h4⸩

/-- `ib_class_read_minor__h4_done:` (10 instructions). -/
def b17 : Program := ⸨prog|
ib_class_read_minor__h4_done:
  cmpl $2, %r10d
  jne ib_class_read_minor__ih_next
  movl 8(%r15,%rcx,8), %ecx
  movq 32(%rsp), %r10
  cmpq %r10, %rcx
  jb ib_class_read_minor__ih_next
  subq %r10, %rcx
  movl %ecx, 0(%r12,%r8,8)
  movl %eax, 4(%r12,%r8,8)
  addq $1, %r8⸩

/-- `ib_class_read_minor__ih_next:` (3 instructions). -/
def b18 : Program := ⸨prog|
ib_class_read_minor__ih_next:
  addq $4, %rbp
  subq $1, %rbx
  jmp ib_class_read_minor__ih⸩

/-- `ib_class_read_minor__ih_done:` (9 instructions). -/
def b19 : Program := ⸨prog|
ib_class_read_minor__ih_done:
  movq 40(%rsp), %rax
  movq 48(%rsp), %rcx
  movl $1, 0(%rax)
  movl %r8d, 4(%rax)
  movl %ecx, 8(%rax)
  movl %r13d, 12(%rax)
  movq %r12, 16(%rax)
  movl $1, %eax
  jmp ib_class_read_minor__ret⸩

/-- `ib_class_read_minor__none:` (3 instructions). -/
def b20 : Program := ⸨prog|
ib_class_read_minor__none:
  movq 0(%rsp), %rax
  movq %rax, 944(%r14)
  xorl %eax, %eax⸩

/-- `ib_class_read_minor__ret:` (6 instructions). -/
def b21 : Program := ⸨prog|
ib_class_read_minor__ret:
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Class1.fn.ib_class_read_minor := by rfl

end ConLecheX86.Prove.F11.Code.IbClassReadMinor
