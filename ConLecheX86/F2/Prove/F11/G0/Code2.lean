import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G0.DropVarsCode

def b0 : Program := ⸨prog|
ib_drop_vars:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movq %rdi, %rbx
  movl %esi, %ebp⸩

def b1 : Program := ⸨prog|
ib_drop_vars__loop:
  testq %rbx, %rbx
  je ib_drop_vars__done
  callq st_mk_lzero
  movl %eax, %edi
  callq st_mk_sort
  movl %ebp, %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebp
  subq $1, %rbx
  jmp ib_drop_vars__loop⸩

def b2 : Program := ⸨prog|
ib_drop_vars__done:
  movl %ebp, %eax
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-- The blocks are the reader's reading of `ib_drop_vars.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.ib_drop_vars := by rfl

end ConLecheX86.F2.Prove.F11.G0.DropVarsCode

namespace ConLecheX86.F2.Prove.F11.G0.RecTargetCode

def b0 : Program := ⸨prog|
ib_rec_target:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %rdi
  movl %ecx, %esi
  callq ib_strip_pis_body
  testq %rax, %rax
  je ib_rec_target__none
  cmpb $7, (%r15,%rax,4)
  jne ib_rec_target__none
  movl 4(%r15,%rax,4), %eax⸩

def b1 : Program := ⸨prog|
ib_rec_target__head:
  cmpb $5, (%r15,%rax,4)
  jne ib_rec_target__headed
  movl 4(%r15,%rax,4), %eax
  jmp ib_rec_target__head⸩

def b2 : Program := ⸨prog|
ib_rec_target__headed:
  cmpb $4, (%r15,%rax,4)
  jne ib_rec_target__none
  movl 8(%r15,%rax,4), %ecx
  xorl %eax, %eax⸩

def b3 : Program := ⸨prog|
ib_rec_target__scan:
  cmpq %rbp, %rax
  jae ib_rec_target__none
  cmpl %ecx, (%rbx,%rax,4)
  je ib_rec_target__done
  addq $1, %rax
  jmp ib_rec_target__scan⸩

def b4 : Program := ⸨prog|
ib_rec_target__none:
  movq %rbp, %rax⸩

def b5 : Program := ⸨prog|
ib_rec_target__done:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_rec_target := by rfl

end ConLecheX86.F2.Prove.F11.G0.RecTargetCode
