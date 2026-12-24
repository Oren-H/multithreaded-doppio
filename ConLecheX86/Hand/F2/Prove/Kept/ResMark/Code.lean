import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.F2.Prove.Kept.ResMark

set_option maxRecDepth 8192

/-- `res_mark:` (7 instructions). -/
def m_entry : Program := ⸨prog|
res_mark:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  testl $1024, (%r15,%rdi,4)
  je res_mark__yes
  movq %rsp, %rdx
  movq %rdi, %rsi
  pushq %rdi⸩

/-- `res_mark__node:` (3 instructions). -/
def m_node : Program := ⸨prog|
res_mark__node:
  andb $-5, 1(%r15,%rdi,4)
  cmpb $5, (%r15,%rdi,4)
  jne res_mark__t⸩

/-- `res_mark__two:` (2 instructions). -/
def m_two : Program := ⸨prog|
res_mark__two:
  movl 8(%r15,%rdi,4), %ecx
  movl 4(%r15,%rdi,4), %edi⸩

/-- `res_mark__both:` (2 instructions). -/
def m_both : Program := ⸨prog|
res_mark__both:
  testl $1024, (%r15,%rcx,4)
  jne res_mark__second⸩

/-- `res_mark__one:` (2 instructions). -/
def m_one : Program := ⸨prog|
res_mark__one:
  testl $1024, (%r15,%rdi,4)
  jne res_mark__node⸩

/-- `res_mark__pop:` (5 instructions). -/
def m_pop : Program := ⸨prog|
res_mark__pop:
  popq %rdi
  testl $1024, (%r15,%rdi,4)
  jne res_mark__node
  cmpq %rsi, %rdi
  jne res_mark__pop⸩

/-- `res_mark__yes:` (2 instructions). -/
def m_yes : Program := ⸨prog|
res_mark__yes:
  movl $1, %eax
  retq⸩

/-- `res_mark__second:` (6 instructions). -/
def m_second : Program := ⸨prog|
res_mark__second:
  testl $1024, (%r15,%rdi,4)
  je res_mark__only
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rcx
  jmp res_mark__node⸩

/-- `res_mark__only:` (2 instructions). -/
def m_only : Program := ⸨prog|
res_mark__only:
  movl %ecx, %edi
  jmp res_mark__node⸩

/-- `res_mark__t:` (23 instructions). -/
def m_t : Program := ⸨prog|
res_mark__t:
  movzbl (%r15,%rdi,4), %eax
  cmpl $6, %eax
  je res_mark__two
  cmpl $7, %eax
  je res_mark__two
  cmpl $4, %eax
  je res_mark__const
  cmpl $11, %eax
  je res_mark__proj
  cmpl $8, %eax
  je res_mark__let
  cmpl $9, %eax
  je res_mark__nat
  cmpl $10, %eax
  je res_mark__str
  cmpl $1, %eax
  je res_mark__pop
  cmpl $3, %eax
  je res_mark__pop
  cmpl $2, %eax
  jne cl_exhausted
  movl 12(%r15,%rdi,4), %edi
  jmp res_mark__one⸩

/-- `res_mark__const:` (3 instructions). -/
def m_const : Program := ⸨prog|
res_mark__const:
  movl 8(%r15,%rdi,4), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  jne res_mark__pop⸩

/-- `res_mark__no:` (3 instructions). -/
def m_no : Program := ⸨prog|
res_mark__no:
  movq %rdx, %rsp
  xorl %eax, %eax
  retq⸩

/-- `res_mark__proj:` (5 instructions). -/
def m_proj : Program := ⸨prog|
res_mark__proj:
  movl 8(%r15,%rdi,4), %ecx
  movl 12(%r15,%rdi,4), %edi
  cmpl $0, 16(%r15,%rcx,4)
  jne res_mark__one
  jmp res_mark__no⸩

/-- `res_mark__let:` (6 instructions). -/
def m_let : Program := ⸨prog|
res_mark__let:
  movl 24(%r15,%rdi,4), %ecx
  testl $1024, (%r15,%rcx,4)
  je res_mark__let2
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rcx⸩

/-- `res_mark__let2:` (3 instructions). -/
def m_let2 : Program := ⸨prog|
res_mark__let2:
  movl 12(%r15,%rdi,4), %ecx
  movl 8(%r15,%rdi,4), %edi
  jmp res_mark__both⸩

/-- `res_mark__nat:` (3 instructions). -/
def m_nat : Program := ⸨prog|
res_mark__nat:
  testl $1, 704(%r14)
  je res_mark__no
  jmp res_mark__pop⸩

/-- `res_mark__str:` (5 instructions). -/
def m_str : Program := ⸨prog|
res_mark__str:
  movl 12(%r15,%rdi,4), %ecx
  leal 2(%rcx,%rcx), %ecx
  testl %ecx, 704(%r14)
  je res_mark__no
  jmp res_mark__pop⸩

/-- The file. -/
def code : Program := m_entry ++ m_node ++ m_two ++ m_both ++ m_one ++ m_pop ++ m_yes ++ m_second ++ m_only ++ m_t ++ m_const ++ m_no ++ m_proj ++ m_let ++ m_let2 ++ m_nat ++ m_str

end ConLecheX86.Hand.F2.Prove.Kept.ResMark
