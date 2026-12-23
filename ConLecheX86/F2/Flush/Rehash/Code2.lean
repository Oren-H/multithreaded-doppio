import ConLecheX86Text.Version14
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Flush.Rehash

/-- Block `cap_rehash`. -/
def c0 : Program := ⸨prog|
cap_rehash:
  subq $8, %rsp
  movq 128(%r14), %rdi
  movq 136(%r14), %rsi
  addq $4, %rsi
  callq cap_zero_words
  movq 192(%r14), %rdi
  movq 200(%r14), %rsi
  addq $4, %rsi
  callq cap_zero_words
  movq 256(%r14), %rdi
  movq 264(%r14), %rsi
  addq $4, %rsi
  callq cap_zero_words
  movq 320(%r14), %rdi
  movq 328(%r14), %rsi
  addq $8, %rsi
  callq cap_zero_words
  movq 160(%r14), %rax
  movq %rax, 152(%r14)
  movq 224(%r14), %rax
  movq %rax, 216(%r14)
  movq 288(%r14), %rax
  movq %rax, 280(%r14)
  movq $0, 344(%r14)
  movq 2104(%r14), %r8
  movq 2048(%r14), %r9
  movl $2, %edi
  jmp cap_rehash__test⸩

/-- Block `cap_rehash__node`. -/
def c1 : Program := ⸨prog|
cap_rehash__node:
  movl 0(%r15,%rdi,4), %eax
  movzbl %al, %ecx
  testl %ecx, %ecx
  je cap_rehash__pad
  cmpl $1, %ecx
  jb cl_exhausted
  cmpl $11, %ecx
  ja cap_rehash__notexpr
  movl %ecx, %edx
  subl $5, %edx
  cmpl $2, %edx
  jbe cap_rehash__bin
  movl 16(%r15,%rdi,4), %edx
  cmpq %r9, %rdx
  jb cap_rehash__e2hi
  movl $0, 16(%r15,%rdi,4)⸩

/-- Block `cap_rehash__e2hi`. -/
def c2 : Program := ⸨prog|
cap_rehash__e2hi:
  movl 20(%r15,%rdi,4), %edx
  cmpq %r9, %rdx
  jb cap_rehash__edisp
  movl $0, 20(%r15,%rdi,4)⸩

/-- Block `cap_rehash__edisp`. -/
def c3 : Program := ⸨prog|
cap_rehash__edisp:
  movl $6, %esi
  cmpl $1, %ecx
  je cap_rehash__next
  xorl %edx, %edx
  cmpl $9, %ecx
  je cap_rehash__natlit
  cmpl $4, %ecx
  je cap_rehash__const
  cmpl $8, %ecx
  je cap_rehash__let
  cmpl $11, %ecx
  je cap_rehash__w3key
  jmp cap_rehash__fix⸩

/-- Block `cap_rehash__natlit`. -/
def c4 : Program := ⸨prog|
cap_rehash__natlit:
  testl $2048, %eax
  je cap_rehash__fix
  movq 32(%r15,%rdi,4), %rsi
  leaq 10(%rsi,%rsi), %rsi
  leaq 6(%rdi), %rdx
  jmp cap_rehash__var⸩

/-- Block `cap_rehash__const`. -/
def c5 : Program := ⸨prog|
cap_rehash__const:
  movl 24(%r15,%rdi,4), %edx
  cmpq %r9, %rdx
  jb cap_rehash__c3hi
  movl $0, 24(%r15,%rdi,4)⸩

/-- Block `cap_rehash__c3hi`. -/
def c6 : Program := ⸨prog|
cap_rehash__c3hi:
  movl 28(%r15,%rdi,4), %edx
  cmpq %r9, %rdx
  jb cap_rehash__c4
  movl $0, 28(%r15,%rdi,4)⸩

/-- Block `cap_rehash__c4`. -/
def c7 : Program := ⸨prog|
cap_rehash__c4:
  movl $8, %esi
  xorl %edx, %edx
  jmp cap_rehash__fix⸩

/-- Block `cap_rehash__w3key`. -/
def c8 : Program := ⸨prog|
cap_rehash__w3key:
  movl $8, %esi
  movq 24(%r15,%rdi,4), %rdx
  jmp cap_rehash__fix⸩

/-- Block `cap_rehash__let`. -/
def c8l : Program := ⸨prog|
cap_rehash__let:
  movl $8, %esi
  movq 24(%r15,%rdi,4), %rdx
  movl 8(%r15,%rdi,4), %eax
  movl 12(%r15,%rdi,4), %r10d
  cmpl %r10d, %eax
  cmovbl %r10d, %eax
  cmpl %edx, %eax
  cmovbl %edx, %eax
  movzbl 0(%r15,%rax,4), %r10d
  addl $8, %eax
  cmpl $8, %r10d
  je cap_rehash__letp
  subl $5, %r10d
  cmpl $2, %r10d
  ja cap_rehash__fix
  subl $4, %eax
  andl $-2, %eax⸩

/-- Block `cap_rehash__letp`. -/
def c8p : Program := ⸨prog|
cap_rehash__letp:
  cmpl %edi, %eax
  je cap_rehash__next
  jmp cap_rehash__fix⸩

/-- Block `cap_rehash__notexpr`. -/
def c9 : Program := ⸨prog|
cap_rehash__notexpr:
  cmpl $16, %ecx
  jb cl_exhausted
  cmpl $20, %ecx
  ja cap_rehash__notlevel
  movl 16(%r15,%rdi,4), %edx
  cmpq %r9, %rdx
  jb cap_rehash__l3
  movl $0, 16(%r15,%rdi,4)⸩

/-- Block `cap_rehash__l3`. -/
def c10 : Program := ⸨prog|
cap_rehash__l3:
  movl $6, %esi
  xorl %edx, %edx
  jmp cap_rehash__fix⸩

/-- Block `cap_rehash__notlevel`. -/
def c11 : Program := ⸨prog|
cap_rehash__notlevel:
  cmpl $21, %ecx
  je cap_rehash__llist
  cmpl $28, %ecx
  je cap_rehash__tstr
  cmpl $26, %ecx
  je cap_rehash__w3key
  movl $6, %esi
  xorl %edx, %edx
  cmpl $24, %ecx
  je cap_rehash__fix
  cmpl $25, %ecx
  je cap_rehash__fix
  jmp cl_exhausted⸩

/-- Block `cap_rehash__pad`. -/
def c12 : Program := ⸨prog|
cap_rehash__pad:
  movl $1, %esi
  jmp cap_rehash__next⸩

/-- Block `cap_rehash__llist`. -/
def c13 : Program := ⸨prog|
cap_rehash__llist:
  movq 8(%r15,%rdi,4), %rsi
  addq $1, %rsi
  shrq %rsi
  leaq 4(%rsi,%rsi), %rsi
  movq %rdi, %rdx
  jmp cap_rehash__var⸩

/-- Block `cap_rehash__tstr`. -/
def c14 : Program := ⸨prog|
cap_rehash__tstr:
  movq 8(%r15,%rdi,4), %rsi
  addq $7, %rsi
  shrq $3, %rsi
  leaq 4(%rsi,%rsi), %rsi
  movq %rdi, %rdx
  jmp cap_rehash__var⸩

/-- Block `cap_rehash__fix`. -/
def c15 : Program := ⸨prog|
cap_rehash__fix:
  movabsq $11400714819323198485, %r10
  movq %rdx, %rax
  imulq %r10, %rax
  xorq 8(%r15,%rdi,4), %rax
  xorq %rcx, %rax
  imulq %r10, %rax
  movq %rax, %rdx
  shrq $32, %rdx
  andl $2147483647, %edx
  jmp cap_rehash__gen⸩

/-- Block `cap_rehash__var`. -/
def c16 : Program := ⸨prog|
cap_rehash__var:
  leaq (%rdi,%rsi), %r11
  movabsq $11400714819323198485, %r10
  movzbl 0(%r15,%rdx,4), %eax
  imulq %r10, %rax
  addq $2, %rdx⸩

/-- Block `cap_rehash__vhash`. -/
def c17 : Program := ⸨prog|
cap_rehash__vhash:
  xorq 0(%r15,%rdx,4), %rax
  imulq %r10, %rax
  addq $2, %rdx
  cmpq %r11, %rdx
  jne cap_rehash__vhash
  movq %rax, %rdx
  shrq $32, %rdx
  orl $-2147483648, %edx⸩

/-- Block `cap_rehash__gen`. -/
def c18 : Program := ⸨prog|
cap_rehash__gen:
  movzbl 336(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 320(%r14), %r11⸩

/-- Block `cap_rehash__gprobe`. -/
def c19 : Program := ⸨prog|
cap_rehash__gprobe:
  movq (%r11,%rax), %r10
  testq %r10, %r10
  je cap_rehash__gput
  addq $8, %rax
  andq 328(%r14), %rax
  jmp cap_rehash__gprobe⸩

/-- Block `cap_rehash__gput`. -/
def c20 : Program := ⸨prog|
cap_rehash__gput:
  movq %rdi, %r10
  shlq $32, %r10
  orq %rdx, %r10
  movq %r10, (%r11,%rax)
  addq $1, 344(%r14)
  jmp cap_rehash__next⸩

/-- Block `cap_rehash__bin`, `cap_rehash__bdisp`. -/
def c21 : Program := ⸨prog|
cap_rehash__bin:
cap_rehash__bdisp:
  movl $3, %esi
  movl 4(%r15,%rdi,4), %eax
  movl 8(%r15,%rdi,4), %edx
  cmpl %eax, %edx
  cmovbl %eax, %edx
  leal 3(%rdx), %edx
  cmpl %edi, %edx
  je cap_rehash__next
  cmpl $6, %ecx
  je cap_rehash__lam
  cmpl $7, %ecx
  je cap_rehash__pi⸩

/-- Block `cap_rehash__app`. -/
def c22 : Program := ⸨prog|
cap_rehash__app:
  movl 8(%r15,%rdi,4), %edx
  shlq $32, %rdx
  movl 4(%r15,%rdi,4), %eax
  orq %rax, %rdx
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  mulq 2320(%r14)
  leaq 0(,%rdx,4), %rax
  movq 128(%r14), %r11⸩

/-- Block `cap_rehash__aprobe`. -/
def c23 : Program := ⸨prog|
cap_rehash__aprobe:
  movl (%r11,%rax), %edx
  testl %edx, %edx
  je cap_rehash__aput
  addq $4, %rax
  andq 136(%r14), %rax
  jmp cap_rehash__aprobe⸩

/-- Block `cap_rehash__aput`. -/
def c24 : Program := ⸨prog|
cap_rehash__aput:
  movl %edi, (%r11,%rax)
  subq $1, 152(%r14)
  jmp cap_rehash__next⸩

/-- Block `cap_rehash__lam`. -/
def c25 : Program := ⸨prog|
cap_rehash__lam:
  movl 8(%r15,%rdi,4), %edx
  shlq $32, %rdx
  movl 4(%r15,%rdi,4), %eax
  orq %rax, %rdx
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  movzbl 208(%r14), %ecx
  shrq %cl, %rax
  andq $-4, %rax
  movq 192(%r14), %r11⸩

/-- Block `cap_rehash__lprobe`. -/
def c26 : Program := ⸨prog|
cap_rehash__lprobe:
  movl (%r11,%rax), %edx
  testl %edx, %edx
  je cap_rehash__lput
  addq $4, %rax
  andq 200(%r14), %rax
  jmp cap_rehash__lprobe⸩

/-- Block `cap_rehash__lput`. -/
def c27 : Program := ⸨prog|
cap_rehash__lput:
  movl %edi, (%r11,%rax)
  subq $1, 216(%r14)
  jmp cap_rehash__next⸩

/-- Block `cap_rehash__pi`. -/
def c28 : Program := ⸨prog|
cap_rehash__pi:
  movl 8(%r15,%rdi,4), %edx
  shlq $32, %rdx
  movl 4(%r15,%rdi,4), %eax
  orq %rax, %rdx
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  movzbl 272(%r14), %ecx
  shrq %cl, %rax
  andq $-4, %rax
  movq 256(%r14), %r11⸩

/-- Block `cap_rehash__pprobe`. -/
def c29 : Program := ⸨prog|
cap_rehash__pprobe:
  movl (%r11,%rax), %edx
  testl %edx, %edx
  je cap_rehash__pput
  addq $4, %rax
  andq 264(%r14), %rax
  jmp cap_rehash__pprobe⸩

/-- Block `cap_rehash__pput`. -/
def c30 : Program := ⸨prog|
cap_rehash__pput:
  movl %edi, (%r11,%rax)
  subq $1, 280(%r14)⸩

/-- Block `cap_rehash__next`. -/
def c31 : Program := ⸨prog|
cap_rehash__next:
  addq %rsi, %rdi⸩

/-- Block `cap_rehash__test`. -/
def c32 : Program := ⸨prog|
cap_rehash__test:
  cmpq %r8, %rdi
  jb cap_rehash__node
  addq $8, %rsp
  retq⸩

def code2 : Program := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c8l ++ c8p ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32

set_option maxRecDepth 20000 in
/-- **The tie**: this reading IS the text's `cap_rehash`. -/
theorem code2_eq_text : code2 = ConLecheX86.Text.Version14.fn.cap_rehash := by rfl

end ConLecheX86.F2.Flush.Rehash
