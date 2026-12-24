import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.DivWords

set_option maxRecDepth 8192

/-- `nat_divmod:` (7 instructions). -/
def d0 : Program := ⸨prog|
nat_divmod:
  cmpq %rcx, %rsi
  jb nat_divmod__small
  cmpq $1, %rcx
  jne nat_divmod__long
  movq (%rdx), %r10
  xorl %edx, %edx
  movq %rsi, %rcx⸩

/-- `nat_divmod__w_loop:` (7 instructions). -/
def d1 : Program := ⸨prog|
nat_divmod__w_loop:
  testq %rcx, %rcx
  je nat_divmod__w_end
  decq %rcx
  movq (%rdi,%rcx,8), %rax
  divq %r10
  movq %rax, (%r8,%rcx,8)
  jmp nat_divmod__w_loop⸩

/-- `nat_divmod__w_end:` (5 instructions). -/
def d2 : Program := ⸨prog|
nat_divmod__w_end:
  movq %rdx, (%r9)
  negq %rdx
  sbbq %rdx, %rdx
  negq %rdx
  jmp nat_divmod__strip_q⸩

/-- `nat_divmod__small:` (1 instructions). -/
def d3 : Program := ⸨prog|
nat_divmod__small:
  xorl %r10d, %r10d⸩

/-- `nat_divmod__s_loop:` (6 instructions). -/
def d4 : Program := ⸨prog|
nat_divmod__s_loop:
  cmpq %rsi, %r10
  jae nat_divmod__s_end
  movq (%rdi,%r10,8), %r11
  movq %r11, (%r9,%r10,8)
  incq %r10
  jmp nat_divmod__s_loop⸩

/-- `nat_divmod__s_end:` (3 instructions). -/
def d5 : Program := ⸨prog|
nat_divmod__s_end:
  xorl %eax, %eax
  movq %rsi, %rdx
  retq⸩

/-- `nat_divmod__long:` (1 instructions). -/
def d6 : Program := ⸨prog|
nat_divmod__long:
  xorl %r11d, %r11d⸩

/-- `nat_divmod__c_loop:` (14 instructions). -/
def d7 : Program := ⸨prog|
nat_divmod__c_loop:
  movq (%rdi,%r11,8), %rax
  movq %rax, (%r8,%r11,8)
  incq %r11
  cmpq %rsi, %r11
  jb nat_divmod__c_loop
  leaq (%r8,%r11,8), %r8
  leaq (%rdx,%rcx,8), %rdi
  subq %rcx, %rsi
  incq %rsi
  movq %rcx, (%r9)
  movq %rsi, 8(%r9)
  movq %rsi, 16(%r9)
  movq %r9, %rsi
  xorl %r10d, %r10d⸩

/-- `nat_divmod__digit:` (37 instructions). -/
def d8 : Program := ⸨prog|
nat_divmod__digit:
  movq -8(%rdi), %rax
  bsrq %rax, %rcx
  movq -16(%rdi), %r11
  shrq %r11
  shrq %cl, %r11
  movq -8(%r8), %r9
  shrq %r9
  shrq %cl, %r9
  movq -16(%r8), %rdx
  shrq %rdx
  shrq %cl, %rdx
  xorl $63, %ecx
  shlq %cl, %rax
  orq %rax, %r11
  movq -8(%r8), %rax
  shlq %cl, %rax
  orq %rdx, %rax
  movq %r10, %rdx
  shlq %cl, %rdx
  orq %r9, %rdx
  pushq %r10
  movq -16(%rdi), %r9
  shlq %cl, %r9
  movq -16(%r8), %r10
  shlq %cl, %r10
  movq $-1, %rcx
  cmpq %r11, %rdx
  jae nat_divmod__guess
  divq %r11
  movq %rax, %rcx
  movq %rdx, %r11
  mulq %r9
  cmpq %r11, %rdx
  jb nat_divmod__guess
  jne nat_divmod__less
  cmpq %r10, %rax
  jbe nat_divmod__guess⸩

/-- `nat_divmod__less:` (1 instructions). -/
def d9 : Program := ⸨prog|
nat_divmod__less:
  decq %rcx⸩

/-- `nat_divmod__guess:` (6 instructions). -/
def d10 : Program := ⸨prog|
nat_divmod__guess:
  popq %r10
  xorl %r11d, %r11d
  xorl %r9d, %r9d
  subq (%rsi), %r9
  cmpq $-4, %r9
  ja nat_divmod__sub⸩

/-- `nat_divmod__sub4:` (32 instructions). -/
def d11 : Program := ⸨prog|
nat_divmod__sub4:
  movq (%rdi,%r9,8), %rax
  mulq %rcx
  addq %r11, %rax
  adcq $0, %rdx
  subq %rax, (%r8,%r9,8)
  adcq $0, %rdx
  movq %rdx, %r11
  movq 8(%rdi,%r9,8), %rax
  mulq %rcx
  addq %r11, %rax
  adcq $0, %rdx
  subq %rax, 8(%r8,%r9,8)
  adcq $0, %rdx
  movq %rdx, %r11
  movq 16(%rdi,%r9,8), %rax
  mulq %rcx
  addq %r11, %rax
  adcq $0, %rdx
  subq %rax, 16(%r8,%r9,8)
  adcq $0, %rdx
  movq %rdx, %r11
  movq 24(%rdi,%r9,8), %rax
  mulq %rcx
  addq %r11, %rax
  adcq $0, %rdx
  subq %rax, 24(%r8,%r9,8)
  adcq $0, %rdx
  movq %rdx, %r11
  addq $4, %r9
  je nat_divmod__top
  cmpq $-4, %r9
  jbe nat_divmod__sub4⸩

/-- `nat_divmod__sub:` (9 instructions). -/
def d12 : Program := ⸨prog|
nat_divmod__sub:
  movq (%rdi,%r9,8), %rax
  mulq %rcx
  addq %r11, %rax
  adcq $0, %rdx
  subq %rax, (%r8,%r9,8)
  adcq $0, %rdx
  movq %rdx, %r11
  incq %r9
  jne nat_divmod__sub⸩

/-- `nat_divmod__top:` (2 instructions). -/
def d13 : Program := ⸨prog|
nat_divmod__top:
  subq %r11, %r10
  je nat_divmod__right⸩

/-- `nat_divmod__back:` (3 instructions). -/
def d14 : Program := ⸨prog|
nat_divmod__back:
  decq %rcx
  xorl %r11d, %r11d
  subq (%rsi), %r9⸩

/-- `nat_divmod__add:` (8 instructions). -/
def d15 : Program := ⸨prog|
nat_divmod__add:
  movq (%rdi,%r9,8), %rax
  negq %r11
  adcq %rax, (%r8,%r9,8)
  sbbq %r11, %r11
  incq %r9
  jne nat_divmod__add
  subq %r11, %r10
  jne nat_divmod__back⸩

/-- `nat_divmod__right:` (13 instructions). -/
def d16 : Program := ⸨prog|
nat_divmod__right:
  movq -8(%r8), %r10
  movq %rcx, -8(%r8)
  subq $8, %r8
  decq 8(%rsi)
  jne nat_divmod__digit
  movq %rsi, %r9
  movq (%r9), %rdx
  movq 16(%r9), %rsi
  movq %r8, %rdi
  leaq -8(,%rdx,8), %rax
  subq %rax, %r8
  xorl %r11d, %r11d
  decq %rdx⸩

/-- `nat_divmod__r_loop:` (8 instructions). -/
def d17 : Program := ⸨prog|
nat_divmod__r_loop:
  movq (%r8,%r11,8), %rax
  movq %rax, (%r9,%r11,8)
  incq %r11
  cmpq %rdx, %r11
  jb nat_divmod__r_loop
  movq %r10, (%r9,%rdx,8)
  incq %rdx
  xorl %r11d, %r11d⸩

/-- `nat_divmod__d_loop:` (5 instructions). -/
def d18 : Program := ⸨prog|
nat_divmod__d_loop:
  movq (%rdi,%r11,8), %rax
  movq %rax, (%r8,%r11,8)
  incq %r11
  cmpq %rsi, %r11
  jb nat_divmod__d_loop⸩

/-- `nat_divmod__strip_r:` (6 instructions). -/
def d19 : Program := ⸨prog|
nat_divmod__strip_r:
  testq %rdx, %rdx
  je nat_divmod__strip_q
  cmpq $0, -8(%r9,%rdx,8)
  jne nat_divmod__strip_q
  decq %rdx
  jmp nat_divmod__strip_r⸩

/-- `nat_divmod__strip_q:` (1 instructions). -/
def d20 : Program := ⸨prog|
nat_divmod__strip_q:
  movq %rsi, %rax⸩

/-- `nat_divmod__strip_q_loop:` (6 instructions). -/
def d21 : Program := ⸨prog|
nat_divmod__strip_q_loop:
  testq %rax, %rax
  je nat_divmod__done
  cmpq $0, -8(%r8,%rax,8)
  jne nat_divmod__done
  decq %rax
  jmp nat_divmod__strip_q_loop⸩

/-- `nat_divmod__done:` (1 instructions). -/
def d22 : Program := ⸨prog|
nat_divmod__done:
  retq⸩

/-- `nat_divmod`. -/
def code : Program := d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 ++ d7 ++ d8 ++ d9 ++ d10 ++ d11 ++ d12 ++ d13 ++ d14 ++ d15 ++ d16 ++ d17 ++ d18 ++ d19 ++ d20 ++ d21 ++ d22

end ConLecheX86.F2.Prove.Nat.DivWords
