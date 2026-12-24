import Kraken.X64.Parser
import X86WP.Policy
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

set_option maxRecDepth 8192

/-- `lp_mark:` -/
def l_entry : Program := ⸨prog|
lp_mark:
  movq %rsp, %rdx
  cmpq 56(%r14), %rsp
  jb lp_mark__no
  movq %rdi, %rsi
  movl 532(%r14), %r8d
  pushq %rdi⸩

/-- `lp_mark__node:` -/
def l_node : Program := ⸨prog|
lp_mark__node:
  leal (%rdi,%rdi), %ecx
  andl $131070, %ecx
  cmpl %r8d, 8(%rbx,%rcx,8)
  je lp_mark__same⸩

/-- `lp_mark__new:` -/
def l_new : Program := ⸨prog|
lp_mark__new:
  subq $1, %r10
  jb lp_mark__no
  movl %r8d, 8(%rbx,%rcx,8)
  movl %edi, 12(%rbx,%rcx,8)
  cmpb $5, (%r15,%rdi,4)
  jne lp_mark__t⸩

/-- `lp_mark__two:` -/
def l_two : Program := ⸨prog|
lp_mark__two:
  movl 8(%r15,%rdi,4), %ecx
  movl 4(%r15,%rdi,4), %edi⸩

/-- `lp_mark__both:` -/
def l_both : Program := ⸨prog|
lp_mark__both:
  testl $512, (%r15,%rcx,4)
  jne lp_mark__second⸩

/-- `lp_mark__one:` -/
def l_one : Program := ⸨prog|
lp_mark__one:
  testl $512, (%r15,%rdi,4)
  jne lp_mark__node⸩

/-- `lp_mark__pop:` -/
def l_pop : Program := ⸨prog|
lp_mark__pop:
  popq %rdi
  cmpq %rsi, %rdi
  jne lp_mark__node
  movl $1, %eax
  retq⸩

/-- `lp_mark__same:` -/
def l_same : Program := ⸨prog|
lp_mark__same:
  cmpl %edi, 12(%rbx,%rcx,8)
  jne lp_mark__new
  jmp lp_mark__pop⸩

/-- `lp_mark__second:` -/
def l_second : Program := ⸨prog|
lp_mark__second:
  testl $512, (%r15,%rdi,4)
  je lp_mark__only
  cmpq 56(%r14), %rsp
  jb lp_mark__no
  pushq %rcx
  jmp lp_mark__node⸩

/-- `lp_mark__only:` -/
def l_only : Program := ⸨prog|
lp_mark__only:
  movl %ecx, %edi
  jmp lp_mark__node⸩

/-- `lp_mark__t:` -/
def l_t : Program := ⸨prog|
lp_mark__t:
  movzbl (%r15,%rdi,4), %eax
  cmpl $6, %eax
  je lp_mark__two
  cmpl $7, %eax
  je lp_mark__two
  cmpl $4, %eax
  je lp_mark__hi
  cmpl $21, %eax
  je lp_mark__list
  cmpl $20, %eax
  je lp_mark__param
  cmpl $18, %eax
  je lp_mark__max
  cmpl $19, %eax
  je lp_mark__max
  cmpl $17, %eax
  je lp_mark__lo
  cmpl $3, %eax
  je lp_mark__lo
  cmpl $11, %eax
  je lp_mark__hi
  cmpl $8, %eax
  je lp_mark__let
  cmpl $2, %eax
  jne cl_exhausted⸩

/-- `lp_mark__hi:` -/
def l_hi : Program := ⸨prog|
lp_mark__hi:
  movl 12(%r15,%rdi,4), %edi
  jmp lp_mark__one⸩

/-- `lp_mark__lo:` -/
def l_lo : Program := ⸨prog|
lp_mark__lo:
  movl 8(%r15,%rdi,4), %edi
  jmp lp_mark__one⸩

/-- `lp_mark__max:` -/
def l_max : Program := ⸨prog|
lp_mark__max:
  movl 12(%r15,%rdi,4), %ecx
  movl 8(%r15,%rdi,4), %edi
  jmp lp_mark__both⸩

/-- `lp_mark__let:` -/
def l_let : Program := ⸨prog|
lp_mark__let:
  movl 24(%r15,%rdi,4), %ecx
  testl $512, (%r15,%rcx,4)
  je lp_mark__max
  cmpq 56(%r14), %rsp
  jb lp_mark__no
  pushq %rcx
  jmp lp_mark__max⸩

/-- `lp_mark__param:` -/
def l_param : Program := ⸨prog|
lp_mark__param:
  movl 8(%r15,%rdi,4), %eax
  movl (%r12), %ecx
  subq %rcx, %r10
  jb lp_mark__no⸩

/-- `lp_mark__scan:` -/
def l_scan : Program := ⸨prog|
lp_mark__scan:
  subq $1, %rcx
  jb lp_mark__no
  cmpl %eax, 4(%r12,%rcx,4)
  jne lp_mark__scan
  jmp lp_mark__pop⸩

/-- `lp_mark__list:` -/
def l_list : Program := ⸨prog|
lp_mark__list:
  movq 8(%r15,%rdi,4), %rcx
  subq %rcx, %r10
  jb lp_mark__no
  leaq 16(%r15,%rdi,4), %r9⸩

/-- `lp_mark__item:` -/
def l_item : Program := ⸨prog|
lp_mark__item:
  subq $1, %rcx
  jb lp_mark__pop
  movl (%r9,%rcx,4), %edi
  testl $512, (%r15,%rdi,4)
  je lp_mark__item
  cmpq 56(%r14), %rsp
  jb lp_mark__no
  pushq %rdi
  jmp lp_mark__item⸩

/-- `lp_mark__no:` -/
def l_no : Program := ⸨prog|
lp_mark__no:
  movq %rdx, %rsp
  xorl %eax, %eax
  retq⸩

/-- **The code of `lp_mark`.** -/
def code : Program := l_entry ++ l_node ++ l_new ++ l_two ++ l_both ++ l_one ++ l_pop ++ l_same ++ l_second ++ l_only ++ l_t ++ l_hi ++ l_lo ++ l_max ++ l_let ++ l_param ++ l_scan ++ l_list ++ l_item ++ l_no

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
