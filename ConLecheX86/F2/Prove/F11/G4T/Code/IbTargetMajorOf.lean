import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf

/-- `ib_target_major_of:` (32 instructions). -/
def b0 : Program := ⸨prog|
ib_target_major_of:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movq %rdi, %rbx
  movq %rsi, 0(%rsp)
  movq %rdx, 8(%rsp)
  movq %rcx, 16(%rsp)
  movq %r9, 48(%rsp)
  movl $64, %edi
  callq ib_alloc
  movq %rax, %rbp
  movq 48(%rsp), %rdi
  callq spine_len
  movq %rdx, 24(%rsp)
  movq %rax, %r13
  leaq 0(,%rax,4), %rdi
  callq ib_alloc
  movq %rax, %r12
  movq 48(%rsp), %rdi
  movq %r12, %rsi
  movq %r13, %rdx
  callq spine_fill
  movq 24(%rsp), %rax
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $4, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %ecx
  movq 48(%rbx), %rsi
  movl 0(%rbx), %edi
  xorl %edx, %edx⸩

/-- `ib_target_major_of__find:` (7 instructions). -/
def b1 : Program := ⸨prog|
ib_target_major_of__find:
  cmpq %rdi, %rdx
  je ib_target_major_of__outside
  cmpl 0(%rsi), %ecx
  je ib_target_major_of__member
  addq $40, %rsi
  addq $1, %rdx
  jmp ib_target_major_of__find⸩

/-- `ib_target_major_of__member:` (8 instructions). -/
def b2 : Program := ⸨prog|
ib_target_major_of__member:
  movl 12(%r15,%rax,4), %r8d
  cmpl 28(%rbx), %r8d
  jne cl_reject
  movl 12(%rbx), %r9d
  cmpq %r9, %r13
  jb cl_reject
  movq 16(%rsp), %r10
  xorl %r11d, %r11d⸩

/-- `ib_target_major_of__cmp:` (7 instructions). -/
def b3 : Program := ⸨prog|
ib_target_major_of__cmp:
  cmpq %r9, %r11
  je ib_target_major_of__memok
  movl 0(%r12,%r11,4), %eax
  cmpl 0(%r10,%r11,4), %eax
  jne cl_reject
  addq $1, %r11
  jmp ib_target_major_of__cmp⸩

/-- `ib_target_major_of__memok:` (15 instructions). -/
def b4 : Program := ⸨prog|
ib_target_major_of__memok:
  movq %r12, 944(%r14)
  movl %ecx, 0(%rbp)
  movl %r8d, 4(%rbp)
  movq %r10, 24(%rbp)
  movl %r9d, 8(%rbp)
  movl 12(%rsi), %eax
  movl %eax, 12(%rbp)
  movl 16(%rsi), %eax
  imulq $24, %rax, %rax
  addq 56(%rbx), %rax
  movq %rax, 32(%rbp)
  movl 20(%rsi), %eax
  movl %eax, 56(%rbp)
  movl %edx, 16(%rbp)
  jmp ib_target_major_of__common⸩

/-- `ib_target_major_of__outside:` (11 instructions). -/
def b5 : Program := ⸨prog|
ib_target_major_of__outside:
  cmpl 8236(%r14), %ecx
  je cl_reject
  movl %ecx, %edi
  callq ib_nest_container
  cmpq $-1, %rax
  je cl_reject
  movq %rax, 40(%rsp)
  movq %rdx, 56(%rsp)
  cmpq %rax, %r13
  jb cl_reject
  xorl %r13d, %r13d⸩

/-- `ib_target_major_of__closed:` (15 instructions). -/
def b6 : Program := ⸨prog|
ib_target_major_of__closed:
  cmpq 40(%rsp), %r13
  je ib_target_major_of__nest
  xorl %edi, %edi
  movl $4294967295, %esi
  movl 0(%r12,%r13,4), %edx
  callq has_loose_bvar_in
  testl %eax, %eax
  jne cl_reject
  movl 0(%r12,%r13,4), %edi
  callq ib_fvar_range
  movl 12(%rbx), %ecx
  cmpq %rcx, %rax
  ja cl_reject
  addq $1, %r13
  jmp ib_target_major_of__closed⸩

/-- `ib_target_major_of__nest:` (7 instructions). -/
def b7 : Program := ⸨prog|
ib_target_major_of__nest:
  movl 0(%rbx), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 32(%rsp)
  movq 48(%rbx), %rsi
  movl 0(%rbx), %edi
  xorl %ecx, %ecx⸩

/-- `ib_target_major_of__names:` (7 instructions). -/
def b8 : Program := ⸨prog|
ib_target_major_of__names:
  cmpq %rdi, %rcx
  je ib_target_major_of__named
  movl 0(%rsi), %edx
  movl %edx, 0(%rax,%rcx,4)
  addq $40, %rsi
  addq $1, %rcx
  jmp ib_target_major_of__names⸩

/-- `ib_target_major_of__named:` (1 instructions). -/
def b9 : Program := ⸨prog|
ib_target_major_of__named:
  xorl %r13d, %r13d⸩

/-- `ib_target_major_of__any:` (12 instructions). -/
def b10 : Program := ⸨prog|
ib_target_major_of__any:
  cmpq 40(%rsp), %r13
  je cl_reject
  movq 32(%rsp), %rdi
  movl 0(%rbx), %esi
  xorl %edx, %edx
  xorl %ecx, %ecx
  movl 0(%r12,%r13,4), %r8d
  callq ib_nest_occ
  testl %eax, %eax
  jne ib_target_major_of__anyok
  addq $1, %r13
  jmp ib_target_major_of__any⸩

/-- `ib_target_major_of__anyok:` (17 instructions). -/
def b11 : Program := ⸨prog|
ib_target_major_of__anyok:
  movq 32(%rsp), %rax
  movq %rax, 944(%r14)
  movq 24(%rsp), %rax
  movl 8(%r15,%rax,4), %edi
  movl 12(%r15,%rax,4), %esi
  movq %r12, %rdx
  movq 40(%rsp), %rcx
  callq ib_target_outside_inst
  movq %rax, 48(%rsp)
  movl %edx, %edi
  movl 20(%rbx), %esi
  callq lvl_equiv
  cmpl $1, %eax
  je ib_target_major_of__outok
  testl %eax, %eax
  je cl_reject
  jmp cl_decline⸩

/-- `ib_target_major_of__outok:` (16 instructions). -/
def b12 : Program := ⸨prog|
ib_target_major_of__outok:
  movq 24(%rsp), %rax
  movl 8(%r15,%rax,4), %ecx
  movl %ecx, 0(%rbp)
  movl 12(%r15,%rax,4), %ecx
  movl %ecx, 4(%rbp)
  movq %r12, 24(%rbp)
  movq 40(%rsp), %rax
  movl %eax, 8(%rbp)
  movq 48(%rsp), %rax
  movl %eax, 12(%rbp)
  movq 56(%rsp), %rax
  leaq 8(%rax), %rcx
  movq %rcx, 32(%rbp)
  movq 0(%rax), %rcx
  movl %ecx, 56(%rbp)
  movl $4294967295, 16(%rbp)⸩

/-- `ib_target_major_of__common:` (13 instructions). -/
def b13 : Program := ⸨prog|
ib_target_major_of__common:
  movq 0(%rsp), %rax
  movq %rax, 48(%rbp)
  movq 8(%rsp), %rax
  movl %eax, 20(%rbp)
  movq $0, 40(%rbp)
  movl $0, 60(%rbp)
  movq %rbp, %rax
  addq $72, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_target_major_of := by rfl

end ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
