import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.LeafGuardBCode

def g0 : Program := ⸨prog|
leaf_guard_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  testl $256, 0(%r15,%rdi,4)
  jne leaf_guard_b__walk
  movl $1, %eax
  retq⸩

def g1 : Program := ⸨prog|
leaf_guard_b__walk:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted⸩

def g2 : Program := ⸨prog|
leaf_guard_b__room:
  cmpq $4128, %rax
  jb cl_exhausted
  subq $4128, %rsp
  movl %edi, %ebp
  movl %esi, %ebx
  movq $0, 4096(%rsp)
  addl $1, 532(%r14)
  jb leaf_guard_b__wrap1⸩

def g3 : Program := ⸨prog|
leaf_guard_b__run1:
  movq 928(%r14), %r10
  movl 532(%r14), %r11d
  movabsq $11400714819323198485, %r9
  xorl %esi, %esi
  xorl %edx, %edx
  xorl %edi, %edi
  movl %ebx, %r8d⸩

def g4 : Program := ⸨prog|
leaf_guard_b__put:
  testl $256, 0(%r15,%r8,4)
  je leaf_guard_b__second
  movq %r9, %rcx
  imulq %r8, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  cmpq %r8, 12582912(%r10,%rcx)
  jne leaf_guard_b__new
  cmpl %r11d, 12582920(%r10,%rcx)
  je leaf_guard_b__second⸩

def g5 : Program := ⸨prog|
leaf_guard_b__new:
  movq %r8, 12582912(%r10,%rcx)
  movl %r11d, 12582920(%r10,%rcx)
  movl %r8d, (%rsp,%rdx,4)
  addq $1, %rdx
  cmpq $16, %rdx
  jae leaf_guard_b__walk1⸩

def g6 : Program := ⸨prog|
leaf_guard_b__second:
  movl %edi, %r8d
  xorl %edi, %edi
  testl %r8d, %r8d
  jne leaf_guard_b__put⸩

def g7 : Program := ⸨prog|
leaf_guard_b__look:
  cmpq %rdx, %rsi
  jae leaf_guard_b__walk1
  movl (%rsp,%rsi,4), %ecx
  addq $1, %rsi
  movzbl 0(%r15,%rcx,4), %eax
  cmpl $5, %eax
  jb leaf_guard_b__fvar
  cmpl $7, %eax
  ja leaf_guard_b__more
  movl 8(%r15,%rcx,4), %r8d
  movl 4(%r15,%rcx,4), %edi
  jmp leaf_guard_b__put⸩

def g8 : Program := ⸨prog|
leaf_guard_b__more:
  cmpl $8, %eax
  jne leaf_guard_b__fvar
  movl 24(%r15,%rcx,4), %edi⸩

def g9 : Program := ⸨prog|
leaf_guard_b__fvar:
  movl 12(%r15,%rcx,4), %r8d
  jmp leaf_guard_b__put⸩

def g10 : Program := ⸨prog|
leaf_guard_b__walk1:
  movl %ebp, %edi
  movq %rsp, %rbp
  callq leaf_go_b
  movl $1, %eax
  cmpq $0, 4096(%rsp)
  je leaf_guard_b__out
  addl $1, 532(%r14)
  jb leaf_guard_b__wrap2⸩

def g11 : Program := ⸨prog|
leaf_guard_b__run2:
  movq 928(%r14), %r10
  movl 532(%r14), %r11d
  movq 4096(%rsp), %r8
  movl %ebx, %edi
  movq %rsp, %rbp
  callq leaf_mark_b
  xorl %eax, %eax
  testq %r8, %r8
  sete %al⸩

def g12 : Program := ⸨prog|
leaf_guard_b__out:
  addq $4128, %rsp
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def g13 : Program := ⸨prog|
leaf_guard_b__wrap1:
  callq walk_wrap
  jmp leaf_guard_b__run1⸩

def g14 : Program := ⸨prog|
leaf_guard_b__wrap2:
  callq walk_wrap
  jmp leaf_guard_b__run2⸩

def l0 : Program := ⸨prog|
leaf_go_b:
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je leaf_go_b__ret
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  cmpq %rdi, 12582912(%r10,%rcx)
  jne leaf_go_b__enter
  cmpl %r11d, 12582920(%r10,%rcx)
  je leaf_go_b__ret⸩

def l1 : Program := ⸨prog|
leaf_go_b__enter:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %rdi, 12582912(%r10,%rcx)
  movl %r11d, 12582920(%r10,%rcx)
  pushq %rbx
  movq %rdi, %rbx
  cmpb $5, %al
  je leaf_go_b__two
  cmpb $2, %al
  je leaf_go_b__fvar
  cmpb $6, %al
  je leaf_go_b__two
  cmpb $7, %al
  je leaf_go_b__two
  cmpb $8, %al
  je leaf_go_b__let
  cmpb $11, %al
  je leaf_go_b__proj
  jmp leaf_go_b__out⸩

def l2 : Program := ⸨prog|
leaf_go_b__two:
  movl 4(%r15,%rbx,4), %edi
  callq leaf_go_b
  movl 8(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_go_b⸩

def l3 : Program := ⸨prog|
leaf_go_b__let:
  movl 8(%r15,%rbx,4), %edi
  callq leaf_go_b
  movl 12(%r15,%rbx,4), %edi
  callq leaf_go_b
  movl 24(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_go_b⸩

def l4 : Program := ⸨prog|
leaf_go_b__proj:
  movl 12(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_go_b⸩

def l5 : Program := ⸨prog|
leaf_go_b__fvar:
  movq 4096(%rbp), %r8
  xorl %ecx, %ecx
  cmpq %r8, %rcx
  je leaf_go_b__append⸩

def l6 : Program := ⸨prog|
leaf_go_b__scan0:
  cmpl %ebx, (%rbp,%rcx,4)
  je leaf_go_b__type
  addq $1, %rcx
  cmpq %r8, %rcx
  jne leaf_go_b__scan0⸩

def l7 : Program := ⸨prog|
leaf_go_b__append:
  cmpq $1024, %r8
  je cl_exhausted
  movl %ebx, (%rbp,%r8,4)
  addq $1, %r8
  movq %r8, 4096(%rbp)⸩

def l8 : Program := ⸨prog|
leaf_go_b__type:
  movl 12(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_go_b⸩

def l9 : Program := ⸨prog|
leaf_go_b__out:
  popq %rbx⸩

def l10 : Program := ⸨prog|
leaf_go_b__ret:
  retq⸩

def k0 : Program := ⸨prog|
leaf_mark_b:
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je leaf_mark_b__ret
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  cmpq %rdi, 12582912(%r10,%rcx)
  jne leaf_mark_b__enter
  cmpl %r11d, 12582920(%r10,%rcx)
  je leaf_mark_b__ret⸩

def k1 : Program := ⸨prog|
leaf_mark_b__enter:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %rdi, 12582912(%r10,%rcx)
  movl %r11d, 12582920(%r10,%rcx)
  pushq %rbx
  movq %rdi, %rbx
  cmpb $5, %al
  je leaf_mark_b__two
  cmpb $2, %al
  je leaf_mark_b__fvar
  cmpb $6, %al
  je leaf_mark_b__two
  cmpb $7, %al
  je leaf_mark_b__two
  cmpb $8, %al
  je leaf_mark_b__let
  cmpb $11, %al
  je leaf_mark_b__type
  jmp leaf_mark_b__out⸩

def k2 : Program := ⸨prog|
leaf_mark_b__two:
  movl 4(%r15,%rbx,4), %edi
  callq leaf_mark_b
  testq %r8, %r8
  je leaf_mark_b__out
  movl 8(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_mark_b⸩

def k3 : Program := ⸨prog|
leaf_mark_b__let:
  movl 8(%r15,%rbx,4), %edi
  callq leaf_mark_b
  testq %r8, %r8
  je leaf_mark_b__out
  movl 12(%r15,%rbx,4), %edi
  callq leaf_mark_b
  testq %r8, %r8
  je leaf_mark_b__out
  movl 24(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_mark_b⸩

def k4 : Program := ⸨prog|
leaf_mark_b__fvar:
  xorl %ecx, %ecx⸩

def k5 : Program := ⸨prog|
leaf_mark_b__scan:
  cmpl %ebx, (%rbp,%rcx,4)
  je leaf_mark_b__hit
  addq $1, %rcx
  cmpq %r8, %rcx
  jne leaf_mark_b__scan
  jmp leaf_mark_b__type⸩

def k6 : Program := ⸨prog|
leaf_mark_b__hit:
  subq $1, %r8
  je leaf_mark_b__out
  movl (%rbp,%r8,4), %edx
  movl %edx, (%rbp,%rcx,4)⸩

def k7 : Program := ⸨prog|
leaf_mark_b__type:
  movl 12(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_mark_b⸩

def k8 : Program := ⸨prog|
leaf_mark_b__out:
  popq %rbx⸩

def k9 : Program := ⸨prog|
leaf_mark_b__ret:
  retq⸩

def code : Program :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++
  l9 ++ l10 ++ k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9

end ConLecheX86.F2.Prove.F7.LeafGuardBCode
