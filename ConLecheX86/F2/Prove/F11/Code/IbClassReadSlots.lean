import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots

/-- `ib_class_read_slots:` (23 instructions). -/
def b0 : Program := ⸨prog|
ib_class_read_slots:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $104, %rsp
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rdi, 8(%rsp)
  movq %rsi, 40(%rsp)
  movl %edx, %ebp
  movl 12(%rdi), %eax
  movq %rax, 16(%rsp)
  leaq 0(%rsi,%rsi,2), %rdi
  shlq $3, %rdi
  callq ib_alloc
  movq %rax, 24(%rsp)
  movq %rax, %r13
  movq 40(%rsp), %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 32(%rsp)
  xorl %ebx, %ebx
  xorl %r12d, %r12d⸩

/-- `ib_class_read_slots__loop:` (10 instructions). -/
def b1 : Program := ⸨prog|
ib_class_read_slots__loop:
  cmpq 40(%rsp), %rbx
  je ib_class_read_slots__some
  movzbl 0(%r15,%rbp,4), %eax
  cmpl $7, %eax
  jne ib_class_read_slots__none
  movl 4(%r15,%rbp,4), %eax
  movl 8(%r15,%rbp,4), %ecx
  movq %rax, 48(%rsp)
  movq %rcx, 56(%rsp)
  movl %eax, %ecx⸩

/-- `ib_class_read_slots__pr:` (5 instructions). -/
def b2 : Program := ⸨prog|
ib_class_read_slots__pr:
  movzbl 0(%r15,%rcx,4), %edx
  cmpl $7, %edx
  jne ib_class_read_slots__pr_done
  movl 8(%r15,%rcx,4), %ecx
  jmp ib_class_read_slots__pr⸩

/-- `ib_class_read_slots__pr_done:` (6 instructions). -/
def b3 : Program := ⸨prog|
ib_class_read_slots__pr_done:
  cmpl $3, %edx
  jne ib_class_read_slots__minor
  movzbl 0(%r15,%rax,4), %edx
  cmpl $7, %edx
  jne ib_class_read_slots__none
  movl %eax, %ecx⸩

/-- `ib_class_read_slots__lb:` (18 instructions). -/
def b4 : Program := ⸨prog|
ib_class_read_slots__lb:
  movl 4(%r15,%rcx,4), %r8d
  movl 8(%r15,%rcx,4), %ecx
  movzbl 0(%r15,%rcx,4), %edx
  cmpl $7, %edx
  je ib_class_read_slots__lb
  movq %r8, 64(%rsp)
  movl %r8d, %edi
  callq spine_len
  movq %rax, 72(%rsp)
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $4, %ecx
  jne ib_class_read_slots__none
  movq 8(%r15,%rdx,4), %rax
  movq %rax, 80(%rsp)
  movl %eax, %edi
  movq 8(%rsp), %rsi
  movl 0(%rsi), %ecx
  movq 48(%rsi), %r8⸩

/-- `ib_class_read_slots__ms:` (7 instructions). -/
def b5 : Program := ⸨prog|
ib_class_read_slots__ms:
  testq %rcx, %rcx
  je ib_class_read_slots__outside
  cmpl 0(%r8), %edi
  je ib_class_read_slots__member
  addq $40, %r8
  subq $1, %rcx
  jmp ib_class_read_slots__ms⸩

/-- `ib_class_read_slots__member:` (2 instructions). -/
def b6 : Program := ⸨prog|
ib_class_read_slots__member:
  movq 16(%rsp), %rax
  jmp ib_class_read_slots__npc⸩

/-- `ib_class_read_slots__outside:` (8 instructions). -/
def b7 : Program := ⸨prog|
ib_class_read_slots__outside:
  callq env_find
  testq %rax, %rax
  je ib_class_read_slots__zero
  movzbl 0(%rax), %ecx
  cmpl $4, %ecx
  jne ib_class_read_slots__zero
  movl 24(%rax), %eax
  jmp ib_class_read_slots__npc⸩

/-- `ib_class_read_slots__zero:` (1 instructions). -/
def b8 : Program := ⸨prog|
ib_class_read_slots__zero:
  xorl %eax, %eax⸩

/-- `ib_class_read_slots__npc:` (11 instructions). -/
def b9 : Program := ⸨prog|
ib_class_read_slots__npc:
  movq %rax, 88(%rsp)
  movq 72(%rsp), %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 96(%rsp)
  movq 72(%rsp), %rdx
  testq %rdx, %rdx
  je ib_class_read_slots__filled
  movq 64(%rsp), %rdi
  movq %rax, %rsi
  callq spine_fill⸩

/-- `ib_class_read_slots__filled:` (8 instructions). -/
def b10 : Program := ⸨prog|
ib_class_read_slots__filled:
  movq 96(%rsp), %rax
  movq 88(%rsp), %rcx
  movq 72(%rsp), %rdx
  movq 80(%rsp), %rsi
  movq 32(%rsp), %rdi
  cmpq %rdx, %rcx
  jbe ib_class_read_slots__cnt
  movq %rdx, %rcx⸩

/-- `ib_class_read_slots__cnt:` (10 instructions). -/
def b11 : Program := ⸨prog|
ib_class_read_slots__cnt:
  movq %rsi, %rdx
  shrq $32, %rdx
  movl $0, 0(%r13)
  movl %ecx, 4(%r13)
  movl %esi, 8(%r13)
  movl %edx, 12(%r13)
  movq %rax, 16(%r13)
  movl %ebx, 0(%rdi,%r12,4)
  addq $1, %r12
  jmp ib_class_read_slots__next⸩

/-- `ib_class_read_slots__minor:` (9 instructions). -/
def b12 : Program := ⸨prog|
ib_class_read_slots__minor:
  movq 16(%rsp), %rdi
  movq 32(%rsp), %rsi
  movq %r12, %rdx
  leaq 0(%rdi,%rbx), %rcx
  movq 48(%rsp), %r8
  movq %r13, %r9
  callq ib_class_read_minor
  testl %eax, %eax
  je ib_class_read_slots__none⸩

/-- `ib_class_read_slots__next:` (12 instructions). -/
def b13 : Program := ⸨prog|
ib_class_read_slots__next:
  movq 16(%rsp), %rdi
  addq %rbx, %rdi
  movq 48(%rsp), %rsi
  callq st_mk_fvar
  movq 56(%rsp), %rdi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebp
  addq $1, %rbx
  addq $24, %r13
  jmp ib_class_read_slots__loop⸩

/-- `ib_class_read_slots__some:` (4 instructions). -/
def b14 : Program := ⸨prog|
ib_class_read_slots__some:
  movq 24(%rsp), %rax
  movq 32(%rsp), %rdx
  movq %r12, %rcx
  jmp ib_class_read_slots__ret⸩

/-- `ib_class_read_slots__none:` (5 instructions). -/
def b15 : Program := ⸨prog|
ib_class_read_slots__none:
  movq 0(%rsp), %rax
  movq %rax, 944(%r14)
  xorl %eax, %eax
  xorl %edx, %edx
  xorl %ecx, %ecx⸩

/-- `ib_class_read_slots__ret:` (6 instructions). -/
def b16 : Program := ⸨prog|
ib_class_read_slots__ret:
  addq $104, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.ib_class_read_slots := by rfl

end ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots
