import ConLecheX86Text.F2
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Iota.LvlEq

/-- `ib_lvl_eq:` (7 instructions). -/
def b0 : Program := ⸨prog|
ib_lvl_eq:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp⸩

/-- `ib_lvl_eq__top:` (20 instructions). -/
def b1 : Program := ⸨prog|
ib_lvl_eq__top:
  cmpl %ebp, %ebx
  je ib_lvl_eq__yes
  movzbl (%r15,%rbx,4), %eax
  cmpb %al, (%r15,%rbp,4)
  jne ib_lvl_eq__no
  cmpl $5, %eax
  je ib_lvl_eq__bin
  cmpl $7, %eax
  je ib_lvl_eq__bin
  cmpl $6, %eax
  je ib_lvl_eq__bin
  cmpl $4, %eax
  je ib_lvl_eq__const
  cmpl $3, %eax
  je ib_lvl_eq__sort
  cmpl $8, %eax
  je ib_lvl_eq__let
  cmpl $11, %eax
  je ib_lvl_eq__proj
  jmp ib_lvl_eq__no⸩

/-- `ib_lvl_eq__bin:` (8 instructions). -/
def b2 : Program := ⸨prog|
ib_lvl_eq__bin:
  movl 4(%r15,%rbx,4), %edi
  movl 4(%r15,%rbp,4), %esi
  movl 8(%r15,%rbx,4), %ebx
  movl 8(%r15,%rbp,4), %ebp
  callq ib_lvl_eq
  testl %eax, %eax
  je ib_lvl_eq__no
  jmp ib_lvl_eq__top⸩

/-- `ib_lvl_eq__let:` (13 instructions). -/
def b3 : Program := ⸨prog|
ib_lvl_eq__let:
  movl 8(%r15,%rbx,4), %edi
  movl 8(%r15,%rbp,4), %esi
  callq ib_lvl_eq
  testl %eax, %eax
  je ib_lvl_eq__no
  movl 12(%r15,%rbx,4), %edi
  movl 12(%r15,%rbp,4), %esi
  callq ib_lvl_eq
  testl %eax, %eax
  je ib_lvl_eq__no
  movl 24(%r15,%rbx,4), %ebx
  movl 24(%r15,%rbp,4), %ebp
  jmp ib_lvl_eq__top⸩

/-- `ib_lvl_eq__proj:` (9 instructions). -/
def b4 : Program := ⸨prog|
ib_lvl_eq__proj:
  movl 8(%r15,%rbx,4), %eax
  cmpl 8(%r15,%rbp,4), %eax
  jne ib_lvl_eq__no
  movq 24(%r15,%rbx,4), %rax
  cmpq 24(%r15,%rbp,4), %rax
  jne ib_lvl_eq__no
  movl 12(%r15,%rbx,4), %ebx
  movl 12(%r15,%rbp,4), %ebp
  jmp ib_lvl_eq__top⸩

/-- `ib_lvl_eq__sort:` (6 instructions). -/
def b5 : Program := ⸨prog|
ib_lvl_eq__sort:
  movl 8(%r15,%rbx,4), %edi
  movl 8(%r15,%rbp,4), %esi
  callq lvl_equiv
  cmpl $1, %eax
  je ib_lvl_eq__yes
  jmp ib_lvl_eq__no⸩

/-- `ib_lvl_eq__const:` (9 instructions). -/
def b6 : Program := ⸨prog|
ib_lvl_eq__const:
  movl 8(%r15,%rbx,4), %eax
  cmpl 8(%r15,%rbp,4), %eax
  jne ib_lvl_eq__no
  movl 12(%r15,%rbx,4), %edi
  movl 12(%r15,%rbp,4), %esi
  callq lvl_equiv_list
  cmpl $1, %eax
  je ib_lvl_eq__yes
  jmp ib_lvl_eq__no⸩

/-- `ib_lvl_eq__yes:` (2 instructions). -/
def b7 : Program := ⸨prog|
ib_lvl_eq__yes:
  movl $1, %eax
  jmp ib_lvl_eq__ret⸩

/-- `ib_lvl_eq__no:` (1 instructions). -/
def b8 : Program := ⸨prog|
ib_lvl_eq__no:
  xorl %eax, %eax⸩

/-- `ib_lvl_eq__ret:` (4 instructions). -/
def b9 : Program := ⸨prog|
ib_lvl_eq__ret:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

end ConLecheX86.F2.Prove.F11.Iota.LvlEq

namespace ConLecheX86.F2.Prove.F11.Iota.AnnEq

/-- `ib_ann_eq:` (5 instructions). -/
def b0 : Program := ⸨prog|
ib_ann_eq:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp⸩

/-- `ib_ann_eq__top:` (20 instructions). -/
def b1 : Program := ⸨prog|
ib_ann_eq__top:
  movl %ebx, %edi
  movl %ebp, %esi
  callq ib_lvl_eq
  testl %eax, %eax
  jne ib_ann_eq__yes
  cmpb $5, (%r15,%rbp,4)
  jne ib_ann_eq__no
  movl 4(%r15,%rbp,4), %eax
  cmpb $5, (%r15,%rax,4)
  je ib_ann_eq__two
  cmpb $4, (%r15,%rax,4)
  jne ib_ann_eq__no
  movl 12(%r15,%rax,4), %ecx
  cmpq $1, 8(%r15,%rcx,4)
  jne ib_ann_eq__no
  movl 8(%r15,%rax,4), %edi
  cmpl 8444(%r14), %edi
  je ib_ann_eq__one
  cmpl 8448(%r14), %edi
  jne ib_ann_eq__no⸩

/-- `ib_ann_eq__one:` (6 instructions). -/
def b2 : Program := ⸨prog|
ib_ann_eq__one:
  movl $1, %esi
  callq ib_ann_ident
  testl %eax, %eax
  je ib_ann_eq__no
  movl 8(%r15,%rbp,4), %ebp
  jmp ib_ann_eq__top⸩

/-- `ib_ann_eq__two:` (11 instructions). -/
def b3 : Program := ⸨prog|
ib_ann_eq__two:
  movl 4(%r15,%rax,4), %edx
  cmpb $4, (%r15,%rdx,4)
  jne ib_ann_eq__no
  movl 12(%r15,%rdx,4), %ecx
  cmpq $1, 8(%r15,%rcx,4)
  jne ib_ann_eq__no
  movl 8(%r15,%rdx,4), %edi
  cmpl 8436(%r14), %edi
  je ib_ann_eq__two_ok
  cmpl 8440(%r14), %edi
  jne ib_ann_eq__no⸩

/-- `ib_ann_eq__two_ok:` (7 instructions). -/
def b4 : Program := ⸨prog|
ib_ann_eq__two_ok:
  movl $2, %esi
  callq ib_ann_ident
  testl %eax, %eax
  je ib_ann_eq__no
  movl 4(%r15,%rbp,4), %eax
  movl 8(%r15,%rax,4), %ebp
  jmp ib_ann_eq__top⸩

/-- `ib_ann_eq__yes:` (2 instructions). -/
def b5 : Program := ⸨prog|
ib_ann_eq__yes:
  movl $1, %eax
  jmp ib_ann_eq__ret⸩

/-- `ib_ann_eq__no:` (1 instructions). -/
def b6 : Program := ⸨prog|
ib_ann_eq__no:
  xorl %eax, %eax⸩

/-- `ib_ann_eq__ret:` (4 instructions). -/
def b7 : Program := ⸨prog|
ib_ann_eq__ret:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

end ConLecheX86.F2.Prove.F11.Iota.AnnEq

namespace ConLecheX86.F2.Prove.F11.Iota.MinorsFrom

/-- `ib_minors_from:` (13 instructions). -/
def b0 : Program := ⸨prog|
ib_minors_from:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %r12
  movq %rsi, %r13
  movq %rdx, %rbp
  leaq (,%rsi,4), %rdi
  callq ib_alloc
  movq %rax, 0(%rsp)
  movq $0, 8(%rsp)
  xorl %ebx, %ebx⸩

/-- `ib_minors_from__loop:` (22 instructions). -/
def b1 : Program := ⸨prog|
ib_minors_from__loop:
  cmpq %r13, %rbx
  jae ib_minors_from__done
  movl (%r12,%rbx,4), %edi
  callq ib_pi_tele
  movq %rax, 16(%rsp)
  movl %edx, %edi
  callq spine_len
  cmpb $1, (%r15,%rdx,4)
  jne ib_minors_from__next
  cmpq %rbx, %rbp
  jae ib_minors_from__next
  movq %rbx, %rax
  subq %rbp, %rax
  subq $1, %rax
  addq 16(%rsp), %rax
  cmpq 8(%r15,%rdx,4), %rax
  jne ib_minors_from__next
  movq 0(%rsp), %rcx
  movq 8(%rsp), %rax
  movl %ebx, (%rcx,%rax,4)
  addq $1, %rax
  movq %rax, 8(%rsp)⸩

/-- `ib_minors_from__next:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_minors_from__next:
  addq $1, %rbx
  jmp ib_minors_from__loop⸩

/-- `ib_minors_from__done:` (8 instructions). -/
def b3 : Program := ⸨prog|
ib_minors_from__done:
  movq 0(%rsp), %rax
  movq 8(%rsp), %rdx
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

end ConLecheX86.F2.Prove.F11.Iota.MinorsFrom

theorem ConLecheX86.F2.Prove.F11.Iota.MinorsFrom.code_eq_text :
    ConLecheX86.F2.Prove.F11.Iota.MinorsFrom.code = ConLecheX86.Text.F2.fn.ib_minors_from := by rfl

namespace ConLecheX86.F2.Prove.F11.Iota.IotaRecOf

/-- `ib_iota_rec_of:` (17 instructions). -/
def b0 : Program := ⸨prog|
ib_iota_rec_of:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rdi, 8(%rsp)
  movl $56, %edi
  callq ib_alloc
  movq %rax, %rbx
  movq 8(%rsp), %rcx
  movl 28(%rcx), %r12d
  movl 24(%rcx), %r13d
  subq %r12, %r13
  jae ib_iota_rec_of__nidx
  xorl %r13d, %r13d⸩

/-- `ib_iota_rec_of__nidx:` (21 instructions). -/
def b1 : Program := ⸨prog|
ib_iota_rec_of__nidx:
  movq %r12, 8(%rbx)
  movq %r12, %rdi
  movl 16(%rcx), %esi
  callq ib_strip_pis
  testq %rax, %rax
  je ib_iota_rec_of__none
  movq %rdx, 0(%rbx)
  leaq 1(%r13), %rdi
  movl %eax, %esi
  callq ib_strip_pis
  testq %rax, %rax
  je ib_iota_rec_of__none
  movq %rdx, 8(%rsp)
  movl %eax, %edi
  callq spine_len
  cmpb $1, (%r15,%rdx,4)
  jne ib_iota_rec_of__none
  leaq (%r12,%r13), %rax
  subq 8(%r15,%rdx,4), %rax
  jae ib_iota_rec_of__mot
  xorl %eax, %eax⸩

/-- `ib_iota_rec_of__mot:` (26 instructions). -/
def b2 : Program := ⸨prog|
ib_iota_rec_of__mot:
  movq 0(%rbx), %rdi
  movq %r12, %rsi
  movq %rax, %rdx
  callq ib_minors_from
  movq %rax, 16(%rbx)
  movq %rdx, 24(%rbx)
  movq 8(%rsp), %rcx
  movl (%rcx,%r13,4), %ebp
  movl %ebp, %edi
  callq spine_len
  cmpb $4, (%r15,%rdx,4)
  jne ib_iota_rec_of__none
  movl 12(%r15,%rdx,4), %ecx
  movq %rcx, 32(%rbx)
  movq %rax, 16(%rsp)
  leaq (,%rax,4), %rdi
  callq ib_alloc
  movq %rax, 40(%rbx)
  movl %ebp, %edi
  movq %rax, %rsi
  movq 16(%rsp), %rdx
  callq spine_fill
  movq 16(%rsp), %rax
  subq %r13, %rax
  jae ib_iota_rec_of__np
  xorl %eax, %eax⸩

/-- `ib_iota_rec_of__np:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_iota_rec_of__np:
  movq %rax, 48(%rbx)
  xorl %ebp, %ebp⸩

/-- `ib_iota_rec_of__loop:` (10 instructions). -/
def b4 : Program := ⸨prog|
ib_iota_rec_of__loop:
  cmpq 48(%rbx), %rbp
  jae ib_iota_rec_of__done
  movq 40(%rbx), %rcx
  movl (%rcx,%rbp,4), %esi
  movq %r13, %rdi
  callq ib_drop_vars
  movq 40(%rbx), %rcx
  movl %eax, (%rcx,%rbp,4)
  addq $1, %rbp
  jmp ib_iota_rec_of__loop⸩

/-- `ib_iota_rec_of__done:` (2 instructions). -/
def b5 : Program := ⸨prog|
ib_iota_rec_of__done:
  movq %rbx, %rax
  jmp ib_iota_rec_of__ret⸩

/-- `ib_iota_rec_of__none:` (3 instructions). -/
def b6 : Program := ⸨prog|
ib_iota_rec_of__none:
  movq 0(%rsp), %rax
  movq %rax, 944(%r14)
  xorl %eax, %eax⸩

/-- `ib_iota_rec_of__ret:` (6 instructions). -/
def b7 : Program := ⸨prog|
ib_iota_rec_of__ret:
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

end ConLecheX86.F2.Prove.F11.Iota.IotaRecOf

namespace ConLecheX86.F2.Prove.F11.Iota.PiTele

/-- `ib_pi_tele:` (2 instructions). -/
def b0 : Program := ⸨prog|
ib_pi_tele:
  xorl %eax, %eax
  movl %edi, %edx⸩

/-- `ib_pi_tele__loop:` (5 instructions). -/
def b1 : Program := ⸨prog|
ib_pi_tele__loop:
  cmpb $7, (%r15,%rdx,4)
  jne ib_pi_tele__done
  movl 8(%r15,%rdx,4), %edx
  addq $1, %rax
  jmp ib_pi_tele__loop⸩

/-- `ib_pi_tele__done:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_pi_tele__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2

end ConLecheX86.F2.Prove.F11.Iota.PiTele
