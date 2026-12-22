import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import Kraken.X64.Parser

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Code0

/-- `dom_match_go0:` (8 instructions). -/
def z0 : Program := ⸨prog|
dom_match_go0:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  cmpw $0, 2(%r15,%rdi,4)
  je dom_match_go0__same
  cmpb $5, 0(%r15,%rdi,4)
  jne dom_match_go
  cmpb $5, 0(%r15,%rsi,4)
  jne dom_match_go0__no⸩

/-- `dom_match_go0__app:` (12 instructions). -/
def z1 : Program := ⸨prog|
dom_match_go0__app:
  movl 8(%r15,%rdi,4), %ecx
  movl 8(%r15,%rsi,4), %r8d
  cmpb $1, 0(%r15,%rcx,4)
  jne dom_match_go0__app_nb
  movq 8(%r15,%rcx,4), %rax
  cmpq %r11, %rax
  jae dom_match_go0__no
  negq %rax
  movl -4(%r10,%rax,4), %r9d
  je dom_match_go0__app_w
  cmpw $0, 2(%r15,%r9,4)
  jne dom_match_go0__no⸩

/-- `dom_match_go0__app_w:` (2 instructions). -/
def z2 : Program := ⸨prog|
dom_match_go0__app_w:
  cmpl %r8d, %r9d
  jne dom_match_go0__no⸩

/-- `dom_match_go0__app_f:` (8 instructions). -/
def z3 : Program := ⸨prog|
dom_match_go0__app_f:
  movl 4(%r15,%rdi,4), %edi
  movl 4(%r15,%rsi,4), %esi
  cmpw $0, 2(%r15,%rdi,4)
  je dom_match_go0__same
  cmpb $5, 0(%r15,%rdi,4)
  jne dom_match_go
  cmpb $5, 0(%r15,%rsi,4)
  je dom_match_go0__app⸩

/-- `dom_match_go0__no:` (2 instructions). -/
def z4 : Program := ⸨prog|
dom_match_go0__no:
  xorl %eax, %eax
  retq⸩

/-- `dom_match_go0__same:` (4 instructions). -/
def z5 : Program := ⸨prog|
dom_match_go0__same:
  xorl %eax, %eax
  cmpl %esi, %edi
  sete %al
  retq⸩

/-- `dom_match_go0__app_cut:` (4 instructions). -/
def z6 : Program := ⸨prog|
dom_match_go0__app_cut:
  cmpl %r8d, %ecx
  je dom_match_go0__app_f
  xorl %eax, %eax
  retq⸩

/-- `dom_match_go0__app_nb:` (2 instructions). -/
def z7 : Program := ⸨prog|
dom_match_go0__app_nb:
  cmpw $0, 2(%r15,%rcx,4)
  je dom_match_go0__app_cut⸩

/-- `dom_match_go0__app_call:` (12 instructions). -/
def z8 : Program := ⸨prog|
dom_match_go0__app_call:
  pushq %rdi
  pushq %rsi
  pushq %rdx
  movl %ecx, %edi
  movl %r8d, %esi
  callq dom_match_go0
  popq %rdx
  popq %rsi
  popq %rdi
  testl %eax, %eax
  jne dom_match_go0__app_f
  retq⸩

/-- `dom_match_go0` (9 blocks). -/
def code0 : Program := z0 ++ z1 ++ z2 ++ z3 ++ z4 ++ z5 ++ z6 ++ z7 ++ z8

/-- The blocks are the reader's reading of the pinned text's `dom_match_go0.s`. -/
theorem code0_eq_text : code0 = ConLecheX86.Text.Version9.fn.dom_match_go0 := by rfl

end ConLecheX86.Hand.Prove.F7.DomMatch.Code0
