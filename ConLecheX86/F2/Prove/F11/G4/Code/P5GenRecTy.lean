import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4.P5.CodeGrt

/-- `ib_class_gen_rec_ty:` (36 instructions). -/
def b0 : Program := ⸨prog|
ib_class_gen_rec_ty:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rsi, %r12
  movq 16(%rbx), %rdi
  movl 4(%rbx), %esi
  movq %r12, %rdx
  callq ib_tmaj_at
  movq %rax, %rbp
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  movl 52(%rbx), %ecx
  callq ib_gen_major
  testl %eax, %eax
  je ib_class_gen_rec_ty__ret
  movq %rdx, %r13
  movl %eax, 0(%rsp)
  movl 52(%rbx), %edi
  movl 12(%rbp), %ecx
  addq %rcx, %rdi
  movl %eax, %esi
  callq st_mk_fvar
  movl %eax, 8(%rsp)
  movl 52(%rbx), %edi
  movl 12(%rbp), %ecx
  addq %rcx, %rdi
  addq $1, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 16(%rsp)
  movq 56(%rbx), %r8
  xorl %ecx, %ecx⸩

/-- `ib_class_gen_rec_ty__cp1:` (7 instructions). -/
def b1 : Program := ⸨prog|
ib_class_gen_rec_ty__cp1:
  movl 52(%rbx), %edx
  cmpq %rdx, %rcx
  je ib_class_gen_rec_ty__cp1d
  movl 0(%r8,%rcx,4), %edx
  movl %edx, 0(%rax,%rcx,4)
  addq $1, %rcx
  jmp ib_class_gen_rec_ty__cp1⸩

/-- `ib_class_gen_rec_ty__cp1d:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_class_gen_rec_ty__cp1d:
  leaq 0(%rax,%rcx,4), %r8
  xorl %ecx, %ecx⸩

/-- `ib_class_gen_rec_ty__cp2:` (8 instructions). -/
def b3 : Program := ⸨prog|
ib_class_gen_rec_ty__cp2:
  movl 12(%rbp), %edx
  cmpq %rdx, %rcx
  je ib_class_gen_rec_ty__cp2d
  movl 0(%r13,%rcx,4), %edx
  movzbl 0(%r15,%rdx,4), %esi
  cmpl $2, %esi
  jne ib_class_gen_rec_ty__cp2k
  movl 12(%r15,%rdx,4), %edx⸩

/-- `ib_class_gen_rec_ty__cp2k:` (3 instructions). -/
def b4 : Program := ⸨prog|
ib_class_gen_rec_ty__cp2k:
  movl %edx, 0(%r8,%rcx,4)
  addq $1, %rcx
  jmp ib_class_gen_rec_ty__cp2⸩

/-- `ib_class_gen_rec_ty__cp2d:` (22 instructions). -/
def b5 : Program := ⸨prog|
ib_class_gen_rec_ty__cp2d:
  movl 0(%rsp), %edx
  movl %edx, 0(%r8,%rcx,4)
  movq %rbx, %rdi
  movq %r12, %rsi
  callq ib_gen_mot_var
  movl %eax, %edi
  movq %r13, %rsi
  xorl %edx, %edx
  movl 12(%rbp), %ecx
  callq mk_app_n
  movl %eax, %edi
  movl 8(%rsp), %esi
  callq st_mk_app
  movl %eax, %ecx
  movq 16(%rsp), %rdi
  movl 52(%rbx), %esi
  movl 12(%rbp), %edx
  addq %rdx, %rsi
  addq $1, %rsi
  xorl %edx, %edx
  callq ib_close_tele
  movl %eax, %eax⸩

/-- `ib_class_gen_rec_ty__ret:` (6 instructions). -/
def b6 : Program := ⸨prog|
ib_class_gen_rec_ty__ret:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_gen_rec_ty := by rfl

end ConLecheX86.F2.Prove.F11.G4.P5.CodeGrt
