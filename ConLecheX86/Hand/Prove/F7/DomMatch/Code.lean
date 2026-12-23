import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Code

/-- `dom_match_go:` (2 instructions). -/
def g0 : Program := ⸨prog|
dom_match_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted⸩

/-- `dom_match_go__top:` (8 instructions). -/
def g1 : Program := ⸨prog|
dom_match_go__top:
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rdx, %rax
  jbe dom_match_go__same
  movzbl 0(%r15,%rdi,4), %eax
  cmpb %al, 0(%r15,%rsi,4)
  jne dom_match_go__ntag
  cmpl $5, %eax
  jne dom_match_go__notapp⸩

/-- `dom_match_go__app:` (5 instructions). -/
def g2 : Program := ⸨prog|
dom_match_go__app:
  movl 8(%r15,%rdi,4), %ecx
  movl 8(%r15,%rsi,4), %r8d
  movzwl 2(%r15,%rcx,4), %eax
  cmpq %rdx, %rax
  jbe dom_match_go__app_cut⸩

/-- `dom_match_go__app_open:` (12 instructions). -/
def g3 : Program := ⸨prog|
dom_match_go__app_open:
  cmpb $1, 0(%r15,%rcx,4)
  jne dom_match_go__app_call
  movq 8(%r15,%rcx,4), %rax
  subq %rdx, %rax
  cmpq %r11, %rax
  jae dom_match_go__no
  negq %rax
  movl -4(%r10,%rax,4), %r9d
  je dom_match_go__app_w
  movzwl 2(%r15,%r9,4), %eax
  cmpq %rdx, %rax
  ja dom_match_go__no⸩

/-- `dom_match_go__app_w:` (2 instructions). -/
def g4 : Program := ⸨prog|
dom_match_go__app_w:
  cmpl %r8d, %r9d
  jne dom_match_go__no⸩

/-- `dom_match_go__app_f:` (11 instructions). -/
def g5 : Program := ⸨prog|
dom_match_go__app_f:
  movl 4(%r15,%rdi,4), %edi
  movl 4(%r15,%rsi,4), %esi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rdx, %rax
  jbe dom_match_go__same
  movzbl 0(%r15,%rdi,4), %eax
  cmpb %al, 0(%r15,%rsi,4)
  jne dom_match_go__ntag
  cmpl $5, %eax
  je dom_match_go__app
  jmp dom_match_go__notapp⸩

/-- `dom_match_go__app_cut:` (4 instructions). -/
def g6 : Program := ⸨prog|
dom_match_go__app_cut:
  cmpl %r8d, %ecx
  je dom_match_go__app_f
  xorl %eax, %eax
  retq⸩

/-- `dom_match_go__app_call:` (12 instructions). -/
def g7 : Program := ⸨prog|
dom_match_go__app_call:
  pushq %rdi
  pushq %rsi
  pushq %rdx
  movl %ecx, %edi
  movl %r8d, %esi
  callq dom_match_go
  popq %rdx
  popq %rsi
  popq %rdi
  testl %eax, %eax
  jne dom_match_go__app_f
  retq⸩

/-- `dom_match_go__ntag:` (2 instructions). -/
def g8 : Program := ⸨prog|
dom_match_go__ntag:
  cmpl $1, %eax
  jne dom_match_go__no⸩

/-- `dom_match_go__bvar:` (10 instructions). -/
def g9 : Program := ⸨prog|
dom_match_go__bvar:
  movq 8(%r15,%rdi,4), %rcx
  subq %rdx, %rcx
  cmpq %r11, %rcx
  jae dom_match_go__no
  negq %rcx
  movl -4(%r10,%rcx,4), %eax
  je dom_match_go__w
  movzwl 2(%r15,%rax,4), %r8d
  cmpq %rdx, %r8
  ja dom_match_go__no⸩

/-- `dom_match_go__w:` (4 instructions). -/
def g10 : Program := ⸨prog|
dom_match_go__w:
  cmpl %esi, %eax
  movl $0, %eax
  sete %al
  retq⸩

/-- `dom_match_go__notapp:` (10 instructions). -/
def g11 : Program := ⸨prog|
dom_match_go__notapp:
  cmpl $1, %eax
  je dom_match_go__bvar
  cmpl $7, %eax
  je dom_match_go__bin
  cmpl $6, %eax
  je dom_match_go__bin
  cmpl $8, %eax
  je dom_match_go__let
  cmpl $11, %eax
  je dom_match_go__proj⸩

/-- `dom_match_go__same:` (4 instructions). -/
def g12 : Program := ⸨prog|
dom_match_go__same:
  xorl %eax, %eax
  cmpl %esi, %edi
  sete %al
  retq⸩

/-- `dom_match_go__no:` (2 instructions). -/
def g13 : Program := ⸨prog|
dom_match_go__no:
  xorl %eax, %eax
  retq⸩

/-- `dom_match_go__bin:` (7 instructions). -/
def g14 : Program := ⸨prog|
dom_match_go__bin:
  movl 4(%r15,%rdi,4), %ecx
  movl 4(%r15,%rsi,4), %r8d
  movzwl 2(%r15,%rcx,4), %eax
  cmpq %rdx, %rax
  ja dom_match_go__bin_open
  cmpl %r8d, %ecx
  jne dom_match_go__no⸩

/-- `dom_match_go__bin_b:` (6 instructions). -/
def g15 : Program := ⸨prog|
dom_match_go__bin_b:
  addq $1, %rdx
  cmpq $65535, %rdx
  jae dom_match_go__no
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  jmp dom_match_go__top⸩

/-- `dom_match_go__bin_open:` (12 instructions). -/
def g16 : Program := ⸨prog|
dom_match_go__bin_open:
  cmpb $1, 0(%r15,%rcx,4)
  jne dom_match_go__bin_call
  movq 8(%r15,%rcx,4), %rax
  subq %rdx, %rax
  cmpq %r11, %rax
  jae dom_match_go__no
  negq %rax
  movl -4(%r10,%rax,4), %r9d
  je dom_match_go__bin_w
  movzwl 2(%r15,%r9,4), %eax
  cmpq %rdx, %rax
  ja dom_match_go__no⸩

/-- `dom_match_go__bin_w:` (8 instructions). -/
def g17 : Program := ⸨prog|
dom_match_go__bin_w:
  cmpl %r8d, %r9d
  jne dom_match_go__no
  addq $1, %rdx
  cmpq $65535, %rdx
  jae dom_match_go__no
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  jmp dom_match_go__top⸩

/-- `dom_match_go__bin_call:` (12 instructions). -/
def g18 : Program := ⸨prog|
dom_match_go__bin_call:
  pushq %rdi
  pushq %rsi
  pushq %rdx
  movl %ecx, %edi
  movl %r8d, %esi
  callq dom_match_go
  popq %rdx
  popq %rsi
  popq %rdi
  testl %eax, %eax
  jne dom_match_go__bin_b
  retq⸩

/-- `dom_match_go__let:` (25 instructions). -/
def g19 : Program := ⸨prog|
dom_match_go__let:
  pushq %rdi
  pushq %rsi
  pushq %rdx
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  callq dom_match_go
  testl %eax, %eax
  je dom_match_go__drop
  movq 16(%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 0(%rsp), %rdx
  movl 12(%r15,%rdi,4), %edi
  movl 12(%r15,%rsi,4), %esi
  callq dom_match_go
  popq %rdx
  popq %rsi
  popq %rdi
  testl %eax, %eax
  je dom_match_go__no
  addq $1, %rdx
  cmpq $65535, %rdx
  jae dom_match_go__no
  movl 24(%r15,%rdi,4), %edi
  movl 24(%r15,%rsi,4), %esi
  jmp dom_match_go__top⸩

/-- `dom_match_go__drop:` (2 instructions). -/
def g20 : Program := ⸨prog|
dom_match_go__drop:
  addq $24, %rsp
  retq⸩

/-- `dom_match_go__proj:` (9 instructions). -/
def g21 : Program := ⸨prog|
dom_match_go__proj:
  movl 8(%r15,%rdi,4), %eax
  cmpl %eax, 8(%r15,%rsi,4)
  jne dom_match_go__no
  movq 24(%r15,%rdi,4), %rax
  cmpq %rax, 24(%r15,%rsi,4)
  jne dom_match_go__no
  movl 12(%r15,%rdi,4), %edi
  movl 12(%r15,%rsi,4), %esi
  jmp dom_match_go__top⸩

/-- `dom_match_go` (22 blocks). -/
def codeG : Program := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++
  g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21

/-- The whole file. -/
def code : Program := codeG

/-- The blocks are the reader's reading of the pinned text's `dom_match.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.dom_match := by rfl

end ConLecheX86.Hand.Prove.F7.DomMatch.Code
