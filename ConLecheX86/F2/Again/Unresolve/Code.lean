import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Again.Unresolve

def b_entry : Program := ⸨prog|
cap_unresolve:
  movq 2104(%r14), %r8
  movl $2, %edi
  jmp cap_unresolve__test⸩

def b_node : Program := ⸨prog|
cap_unresolve__node:
  movzbl (%r15,%rdi,4), %ecx
  testl %ecx, %ecx
  je cap_unresolve__pad
  cmpl $11, %ecx
  ja cap_unresolve__other
  movl %ecx, %edx
  subl $5, %edx
  cmpl $2, %edx
  jbe cap_unresolve__bin
  movq $0, 16(%r15,%rdi,4)
  movl $6, %esi
  movl $16, %eax
  cmpl $4, %ecx
  je cap_unresolve__const
  ja cap_unresolve__lit
  cmpl $2, %ecx
  jb cap_unresolve__bvar
  je cap_unresolve__fvar
  movl 8(%r15,%rdi,4), %edx
  movl (%r15,%rdx,4), %edx
  shrl $8, %edx
  andl $2, %edx
  orl %edx, %eax
  jmp cap_unresolve__put⸩

def b_bvar : Program := ⸨prog|
cap_unresolve__bvar:
  movq 8(%r15,%rdi,4), %rdx
  cmpq $65536, %rdx
  jae cap_unresolve__put
  movq 384(%r14), %rcx
  movl %edi, (%rcx,%rdx,4)
  jmp cap_unresolve__put⸩

def b_fvar : Program := ⸨prog|
cap_unresolve__fvar:
  movl 12(%r15,%rdi,4), %edx
  movl (%r15,%rdx,4), %edx
  shrl $8, %edx
  andl $6, %edx
  orl %edx, %eax
  orl $1, %eax
  cmpl $8, 8(%r15,%rdi,4)
  jb cap_unresolve__put
  orl $8, %eax
  jmp cap_unresolve__put⸩

def b_const : Program := ⸨prog|
cap_unresolve__const:
  movq $0, 24(%r15,%rdi,4)
  movl $8, %esi
  movl 12(%r15,%rdi,4), %edx
  movl (%r15,%rdx,4), %edx
  shrl $8, %edx
  andl $2, %edx
  orl %edx, %eax
  orl $4, %eax
  jmp cap_unresolve__put⸩

def b_lit : Program := ⸨prog|
cap_unresolve__lit:
  cmpl $8, %ecx
  je cap_unresolve__let
  cmpl $11, %ecx
  je cap_unresolve__proj
  orl $4, %eax
  cmpl $9, %ecx
  jne cap_unresolve__put
  leaq 6(%rdi), %rdx
  cmpq %rdx, 8(%r15,%rdi,4)
  jne cap_unresolve__put
  cmpq %r8, %rdx
  jae cap_unresolve__put
  cmpb $29, (%r15,%rdx,4)
  jne cap_unresolve__put
  orl $8, %eax
  movq 32(%r15,%rdi,4), %rsi
  leaq 10(%rsi,%rsi), %rsi
  jmp cap_unresolve__put⸩

def b_proj : Program := ⸨prog|
cap_unresolve__proj:
  movl $8, %esi
  movl 12(%r15,%rdi,4), %edx
  movl (%r15,%rdx,4), %eax
  orl $1024, %eax
  movl %eax, %edx
  movl $4096, %r9d
  jmp cap_unresolve__two⸩

def b_let : Program := ⸨prog|
cap_unresolve__let:
  movl $8, %esi
  movl 8(%r15,%rdi,4), %ecx
  movl 12(%r15,%rdi,4), %edx
  movl (%r15,%rcx,4), %eax
  movl (%r15,%rdx,4), %edx
  movl %eax, %ecx
  orl %edx, %ecx
  andl $3840, %ecx
  andl $61440, %eax
  andl $61440, %edx
  cmpl %edx, %eax
  cmovbl %edx, %eax
  orl %ecx, %eax
  movl 24(%r15,%rdi,4), %edx
  movl (%r15,%rdx,4), %edx
  movl $8192, %r9d
  jmp cap_unresolve__two⸩

def b_bin : Program := ⸨prog|
cap_unresolve__bin:
  movl $3, %esi
  movl 4(%r15,%rdi,4), %ecx
  movl 8(%r15,%rdi,4), %edx
  movl (%r15,%rcx,4), %eax
  movl (%r15,%rdx,4), %edx
  movl $4096, %r9d⸩

def b_two : Program := ⸨prog|
cap_unresolve__two:
  movl %eax, %ecx
  orl %edx, %ecx
  andl $3840, %ecx
  andl $61440, %eax
  andl $61440, %edx
  cmpl %edx, %eax
  cmovbl %edx, %eax
  addl %r9d, %eax
  movl $61440, %edx
  cmpl %edx, %eax
  cmoval %edx, %eax
  orl %ecx, %eax
  shrl $8, %eax⸩

def b_put : Program := ⸨prog|
cap_unresolve__put:
  movb %al, 1(%r15,%rdi,4)
  jmp cap_unresolve__next⸩

def b_other : Program := ⸨prog|
cap_unresolve__other:
  movl $6, %esi
  cmpl $21, %ecx
  je cap_unresolve__list
  cmpl $28, %ecx
  je cap_unresolve__str
  movl $0, 16(%r15,%rdi,4)
  cmpl $26, %ecx
  jne cap_unresolve__next
  movl $8, %esi
  jmp cap_unresolve__next⸩

def b_list : Program := ⸨prog|
cap_unresolve__list:
  movq 8(%r15,%rdi,4), %rsi
  addq $1, %rsi
  shrq %rsi
  leaq 4(%rsi,%rsi), %rsi
  jmp cap_unresolve__next⸩

def b_str : Program := ⸨prog|
cap_unresolve__str:
  movq 8(%r15,%rdi,4), %rsi
  addq $7, %rsi
  shrq $3, %rsi
  leaq 4(%rsi,%rsi), %rsi
  jmp cap_unresolve__next⸩

def b_pad : Program := ⸨prog|
cap_unresolve__pad:
  movl $1, %esi⸩

def b_next : Program := ⸨prog|
cap_unresolve__next:
  addq %rsi, %rdi⸩

def b_test : Program := ⸨prog|
cap_unresolve__test:
  cmpq %r8, %rdi
  jb cap_unresolve__node
  retq⸩

/-- The whole routine. -/
def codeUnresolve : Program :=
  b_entry ++ b_node ++ b_bvar ++ b_fvar ++ b_const ++ b_lit ++ b_proj ++ b_let ++ b_bin ++ b_two ++ b_put ++ b_other ++ b_list ++ b_str ++ b_pad ++ b_next ++ b_test

end ConLecheX86.F2.Again.Unresolve
