import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.Sqr

set_option maxRecDepth 8192
/-- `nat_sqr:` (8 instructions). -/
def b0 : Program := ⸨prog|
nat_sqr:
  leaq (%rsi,%rsi), %rax
  cmpq %rax, %rcx
  jb nat_sqr__nofit
  movq %rdi, %r9
  movq %rdx, %r8
  movq %rsi, %rcx
  movq %rax, %rsi
  xorl %r10d, %r10d⸩

/-- `nat_sqr__clear:` (8 instructions). -/
def b1 : Program := ⸨prog|
nat_sqr__clear:
  movq $0, (%r8,%r10,8)
  movq $0, 8(%r8,%r10,8)
  addq $2, %r10
  cmpq %rsi, %r10
  jb nat_sqr__clear
  addq $8, %r8
  decq %rcx
  je nat_sqr__squares⸩

/-- `nat_sqr__row:` (6 instructions). -/
def b2 : Program := ⸨prog|
nat_sqr__row:
  xorl %r10d, %r10d
  xorl %r11d, %r11d
  cmpq $0, (%rdi)
  je nat_sqr__next
  cmpq $4, %rcx
  jb nat_sqr__col⸩

/-- `nat_sqr__col4:` (32 instructions). -/
def b3 : Program := ⸨prog|
nat_sqr__col4:
  movq 8(%rdi,%r10,8), %rax
  mulq (%rdi)
  addq %rax, (%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, (%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  movq 16(%rdi,%r10,8), %rax
  mulq (%rdi)
  addq %rax, 8(%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, 8(%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  movq 24(%rdi,%r10,8), %rax
  mulq (%rdi)
  addq %rax, 16(%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, 16(%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  movq 32(%rdi,%r10,8), %rax
  mulq (%rdi)
  addq %rax, 24(%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, 24(%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  addq $4, %r10
  leaq 4(%r10), %rdx
  cmpq %rcx, %rdx
  jbe nat_sqr__col4⸩

/-- `nat_sqr__col:` (11 instructions). -/
def b4 : Program := ⸨prog|
nat_sqr__col:
  cmpq %rcx, %r10
  jae nat_sqr__col_done
  movq 8(%rdi,%r10,8), %rax
  mulq (%rdi)
  addq %rax, (%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, (%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  incq %r10
  jmp nat_sqr__col⸩

/-- `nat_sqr__col_done:` (1 instructions). -/
def b5 : Program := ⸨prog|
nat_sqr__col_done:
  movq %r11, (%r8,%rcx,8)⸩

/-- `nat_sqr__next:` (4 instructions). -/
def b6 : Program := ⸨prog|
nat_sqr__next:
  addq $8, %rdi
  addq $16, %r8
  decq %rcx
  jne nat_sqr__row⸩

/-- `nat_sqr__squares:` (5 instructions). -/
def b7 : Program := ⸨prog|
nat_sqr__squares:
  leaq (,%rsi,8), %rax
  subq %rax, %r8
  addq $8, %r8
  xorl %edi, %edi
  xorl %r11d, %r11d⸩

/-- `nat_sqr__two:` (22 instructions). -/
def b8 : Program := ⸨prog|
nat_sqr__two:
  movq (%r9,%rdi,4), %rax
  mulq %rax
  addq %r11, %rax
  adcq $0, %rdx
  xorl %r11d, %r11d
  movq (%r8,%rdi,8), %rcx
  movq 8(%r8,%rdi,8), %r10
  addq %rcx, %rcx
  adcq %r10, %r10
  adcq $0, %r11
  addq %rax, %rcx
  adcq %rdx, %r10
  adcq $0, %r11
  movq %rcx, (%r8,%rdi,8)
  movq %r10, 8(%r8,%rdi,8)
  addq $2, %rdi
  cmpq %rsi, %rdi
  jb nat_sqr__two
  movq %rsi, %rax
  cmpq $0, -8(%r8,%rsi,8)
  jne nat_sqr__done
  decq %rax⸩

/-- `nat_sqr__done:` (1 instructions). -/
def b9 : Program := ⸨prog|
nat_sqr__done:
  retq⸩

/-- `nat_sqr__nofit:` (2 instructions). -/
def b10 : Program := ⸨prog|
nat_sqr__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

end ConLecheX86.F2.Prove.Nat.Sqr
