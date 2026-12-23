import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.Nat4

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.Shr

/-- `nat_shr:` (17 instructions). -/
def b0 : Program := ⸨prog|
nat_shr:
  cmpq %rsi, %r8
  jb nat_shr__nofit
  movq %rdx, %r9
  shrq $6, %r9
  cmpq %rsi, %r9
  jae nat_shr__zero
  movq %rcx, %r10
  leaq (%rdi,%r9,8), %rdi
  subq %r9, %rsi
  movl %edx, %ecx
  andl $63, %ecx
  je nat_shr__k0
  movl %ecx, %r8d
  movl $64, %r11d
  subl %ecx, %r11d
  xorl %r9d, %r9d
  decq %rsi⸩

/-- `nat_shr__loop:` (12 instructions). -/
def b1 : Program := ⸨prog|
nat_shr__loop:
  cmpq %rsi, %r9
  jae nat_shr__top
  movq (%rdi,%r9,8), %rax
  movl %r8d, %ecx
  shrq %cl, %rax
  movq 8(%rdi,%r9,8), %rdx
  movl %r11d, %ecx
  shlq %cl, %rdx
  orq %rdx, %rax
  movq %rax, (%r10,%r9,8)
  incq %r9
  jmp nat_shr__loop⸩

/-- `nat_shr__top:` (6 instructions). -/
def b2 : Program := ⸨prog|
nat_shr__top:
  movq (%rdi,%rsi,8), %rax
  movl %r8d, %ecx
  shrq %cl, %rax
  movq %rax, (%r10,%rsi,8)
  incq %rsi
  jmp nat_shr__strip⸩

/-- `nat_shr__k0:` (1 instructions). -/
def b3 : Program := ⸨prog|
nat_shr__k0:
  xorl %r9d, %r9d⸩

/-- `nat_shr__k0_loop:` (6 instructions). -/
def b4 : Program := ⸨prog|
nat_shr__k0_loop:
  cmpq %rsi, %r9
  jae nat_shr__strip
  movq (%rdi,%r9,8), %rax
  movq %rax, (%r10,%r9,8)
  incq %r9
  jmp nat_shr__k0_loop⸩

/-- `nat_shr__strip:` (1 instructions). -/
def b5 : Program := ⸨prog|
nat_shr__strip:
  movq %rsi, %rax⸩

/-- `nat_shr__strip_loop:` (6 instructions). -/
def b6 : Program := ⸨prog|
nat_shr__strip_loop:
  testq %rax, %rax
  je nat_shr__done
  cmpq $0, -8(%r10,%rax,8)
  jne nat_shr__done
  decq %rax
  jmp nat_shr__strip_loop⸩

/-- `nat_shr__done:` (1 instructions). -/
def b7 : Program := ⸨prog|
nat_shr__done:
  retq⸩

/-- `nat_shr__zero:` (2 instructions). -/
def b8 : Program := ⸨prog|
nat_shr__zero:
  xorl %eax, %eax
  retq⸩

/-- `nat_shr__nofit:` (2 instructions). -/
def b9 : Program := ⸨prog|
nat_shr__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Nat4.fn.nat_shr := by rfl

end ConLecheX86.Prove.Nat.Shr
