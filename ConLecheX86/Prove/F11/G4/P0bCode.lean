import ConLecheX86Text.F11Gen1
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.Prove.F11.G4.P0bCode

def c0 : Program := ⸨prog|
ib_close_lams:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movl %ecx, 16(%rsp)
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rbp, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 8(%rsp)
  xorl %r13d, %r13d⸩

def c1 : Program := ⸨prog|
ib_close_lams__dom:
  cmpq %rbp, %r13
  je ib_close_lams__body
  movl 0(%rbx,%r13,4), %edi
  movq %r12, %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq abs_range
  movq 8(%rsp), %rdx
  movl %eax, 0(%rdx,%r13,4)
  addq $1, %r13
  jmp ib_close_lams__dom⸩

def c2 : Program := ⸨prog|
ib_close_lams__body:
  movl 16(%rsp), %edi
  movq %r12, %rsi
  movq %rbp, %rdx
  xorl %ecx, %ecx
  callq abs_range⸩

def c3 : Program := ⸨prog|
ib_close_lams__lams:
  testq %r13, %r13
  je ib_close_lams__done
  subq $1, %r13
  movq 8(%rsp), %rdx
  movl 0(%rdx,%r13,4), %edi
  movl %eax, %esi
  callq st_mk_lam
  jmp ib_close_lams__lams⸩

def c4 : Program := ⸨prog|
ib_close_lams__done:
  movq 0(%rsp), %rcx
  movq %rcx, 944(%r14)
  movl %eax, %eax
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def ccode : Program := c0 ++ c1 ++ c2 ++ c3 ++ c4

def g0 : Program := ⸨prog|
ib_class_gen_rule:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $120, %rsp
  movq %rdi, %rbx
  movq %r9, %rbp
  movq %rsi, %r12
  movq %rdx, %r13
  movq %rcx, 0(%rsp)
  movq 32(%rbx), %rax
  movl 0(%rax), %r10d
  movq 8(%rax), %r9
  movl 0(%rbp), %r11d
  xorl %ecx, %ecx⸩

def g1 : Program := ⸨prog|
ib_class_gen_rule__hit:
  cmpq %r10, %rcx
  je ib_class_gen_rule__none
  cmpl $1, 0(%r9)
  jne ib_class_gen_rule__hitn
  movl 12(%r9), %eax
  cmpq %r8, %rax
  jne ib_class_gen_rule__hitn
  cmpl %r11d, 8(%r9)
  je ib_class_gen_rule__hitd⸩

def g2 : Program := ⸨prog|
ib_class_gen_rule__hitn:
  addq $24, %r9
  addq $1, %rcx
  jmp ib_class_gen_rule__hit⸩

def g3 : Program := ⸨prog|
ib_class_gen_rule__hitd:
  movq %rcx, 8(%rsp)
  movl 4(%rbp), %edi
  movl 8(%rbp), %esi
  movl 52(%rbx), %edx
  callq ib_open_pis
  testq %rax, %rax
  je ib_class_gen_rule__none
  movq %rdx, 16(%rsp)
  movq %rdx, %rdi
  movl 4(%rbp), %esi
  movl 12(%rbp), %edx
  callq ib_target_pi_doms_with
  testl %eax, %eax
  je ib_class_gen_rule__none
  movq %rdx, 24(%rsp)
  movl 52(%rbx), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 32(%rsp)
  movq $0, 56(%rsp)⸩

def g4 : Program := ⸨prog|
ib_class_gen_rule__pv:
  movq 56(%rsp), %rcx
  movl 52(%rbx), %eax
  cmpq %rax, %rcx
  je ib_class_gen_rule__pvd
  movl 0(%rbx), %eax
  cmpq %rax, %rcx
  jae ib_class_gen_rule__pvs
  movq 8(%rbx), %rdx
  movl 0(%rdx,%rcx,4), %eax
  jmp ib_class_gen_rule__pvk⸩

def g5 : Program := ⸨prog|
ib_class_gen_rule__pvs:
  movq %rbx, %rdi
  movq %rcx, %rsi
  subq %rax, %rsi
  callq ib_gen_slot_var
  movq 56(%rsp), %rcx⸩

def g6 : Program := ⸨prog|
ib_class_gen_rule__pvk:
  movq 32(%rsp), %rdx
  movl %eax, 0(%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 56(%rsp)
  jmp ib_class_gen_rule__pv⸩

def g7 : Program := ⸨prog|
ib_class_gen_rule__pvd:
  movl 4(%rbp), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 40(%rsp)
  movq $0, 48(%rsp)
  movq $0, 56(%rsp)⸩

def g8 : Program := ⸨prog|
ib_class_gen_rule__calls:
  movq 56(%rsp), %rcx
  movl 4(%rbp), %eax
  cmpq %rax, %rcx
  je ib_class_gen_rule__body
  imulq $8, %rcx, %r9
  addq 16(%rbp), %r9
  movl 0(%r9), %esi
  testl %esi, %esi
  je ib_class_gen_rule__next
  subl $1, %esi
  movq %rsi, 104(%rsp)
  movl 4(%r9), %edx
  movq %rdx, 96(%rsp)
  movq 24(%rsp), %rax
  movl 0(%rax,%rcx,4), %ecx
  movl 52(%rbx), %r8d
  movl 4(%rbp), %eax
  addq %rax, %r8
  movq %rbx, %rdi
  callq ib_gen_ih_parts
  testq %rax, %rax
  je ib_class_gen_rule__none
  movq %rax, 64(%rsp)
  movq 32(%rbx), %rdx
  movq 16(%rdx), %rdx
  movq 104(%rsp), %rax
  xorl %ecx, %ecx⸩

def g9 : Program := ⸨prog|
ib_class_gen_rule__rof:
  cmpq %r13, %rcx
  je ib_class_gen_rule__none
  cmpl %eax, 0(%rdx,%rcx,4)
  je ib_class_gen_rule__rofd
  addq $1, %rcx
  jmp ib_class_gen_rule__rof⸩

def g10 : Program := ⸨prog|
ib_class_gen_rule__rofd:
  movq %rcx, 80(%rsp)
  movq 56(%rsp), %rcx
  movq 16(%rsp), %rdx
  movl 0(%rdx,%rcx,4), %edi
  movq 64(%rsp), %rax
  movq 0(%rax), %rsi
  xorl %edx, %edx
  movq 96(%rsp), %rcx
  callq mk_app_n
  movl %eax, 72(%rsp)
  movq 80(%rsp), %rcx
  movl 0(%r12,%rcx,4), %edi
  movl 0(%rsp), %esi
  callq st_mk_const
  movl %eax, %edi
  movq 32(%rsp), %rsi
  xorl %edx, %edx
  movl 52(%rbx), %ecx
  callq mk_app_n
  movl %eax, %edi
  movq 64(%rsp), %r8
  movq 8(%r8), %rsi
  xorl %edx, %edx
  movq 16(%r8), %rcx
  callq mk_app_n
  movl %eax, %edi
  movl 72(%rsp), %esi
  callq st_mk_app
  movl %eax, 88(%rsp)
  movq 64(%rsp), %rax
  movq 0(%rax), %rdi
  movq 96(%rsp), %rsi
  callq ib_gen_binders
  movq %rax, %rdi
  movq 96(%rsp), %rsi
  movl 52(%rbx), %edx
  movl 4(%rbp), %eax
  addq %rax, %rdx
  movl 88(%rsp), %ecx
  callq ib_close_lams
  movq 40(%rsp), %rdx
  movq 48(%rsp), %rcx
  movl %eax, 0(%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 48(%rsp)⸩

def g11 : Program := ⸨prog|
ib_class_gen_rule__next:
  movq 56(%rsp), %rcx
  addq $1, %rcx
  movq %rcx, 56(%rsp)
  jmp ib_class_gen_rule__calls⸩

def g12 : Program := ⸨prog|
ib_class_gen_rule__body:
  movq %rbx, %rdi
  movq 8(%rsp), %rsi
  callq ib_gen_slot_var
  movl %eax, %edi
  movq 16(%rsp), %rsi
  xorl %edx, %edx
  movl 4(%rbp), %ecx
  callq mk_app_n
  movl %eax, %edi
  movq 40(%rsp), %rsi
  xorl %edx, %edx
  movq 48(%rsp), %rcx
  callq mk_app_n
  movl %eax, 88(%rsp)
  movl 52(%rbx), %edi
  movl 4(%rbp), %eax
  addq %rax, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 72(%rsp)
  movq 56(%rbx), %r8
  xorl %ecx, %ecx⸩

def g13 : Program := ⸨prog|
ib_class_gen_rule__cp1:
  movl 52(%rbx), %edx
  cmpq %rdx, %rcx
  je ib_class_gen_rule__cp1d
  movl 0(%r8,%rcx,4), %edx
  movl %edx, 0(%rax,%rcx,4)
  addq $1, %rcx
  jmp ib_class_gen_rule__cp1⸩

def g14 : Program := ⸨prog|
ib_class_gen_rule__cp1d:
  leaq 0(%rax,%rcx,4), %r8
  movq 16(%rsp), %r9
  xorl %ecx, %ecx⸩

def g15 : Program := ⸨prog|
ib_class_gen_rule__cp2:
  movl 4(%rbp), %edx
  cmpq %rdx, %rcx
  je ib_class_gen_rule__cp2d
  movl 0(%r9,%rcx,4), %edx
  movzbl 0(%r15,%rdx,8), %esi
  cmpl $2, %esi
  jne ib_class_gen_rule__cp2k
  movl 12(%r15,%rdx,8), %edx⸩

def g16 : Program := ⸨prog|
ib_class_gen_rule__cp2k:
  movl %edx, 0(%r8,%rcx,4)
  addq $1, %rcx
  jmp ib_class_gen_rule__cp2⸩

def g17 : Program := ⸨prog|
ib_class_gen_rule__cp2d:
  movq 72(%rsp), %rdi
  movl 52(%rbx), %esi
  movl 4(%rbp), %eax
  addq %rax, %rsi
  xorl %edx, %edx
  movl 88(%rsp), %ecx
  callq ib_close_lams
  movl %eax, %eax
  jmp ib_class_gen_rule__ret⸩

def g18 : Program := ⸨prog|
ib_class_gen_rule__none:
  xorl %eax, %eax⸩

def g19 : Program := ⸨prog|
ib_class_gen_rule__ret:
  addq $120, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def gcode : Program := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19

def code : Program := ccode ++ gcode

set_option maxRecDepth 100000 in
theorem code_eq_text : code = ConLecheX86.Text.F11Gen1.fn.ib_class_gen_rule := by rfl

end ConLecheX86.Prove.F11.G4.P0bCode
