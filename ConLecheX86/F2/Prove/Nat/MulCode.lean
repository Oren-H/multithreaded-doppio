import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.Mul

set_option maxRecDepth 8192

/-- `nat_mul:` (11 instructions). -/
def b0 : Program := ⸨prog|
nat_mul:
  leaq (%rsi,%rcx), %rax
  cmpq %rax, %r9
  jb nat_mul__nofit
  testq %rsi, %rsi
  je nat_mul__zero
  testq %rcx, %rcx
  je nat_mul__zero
  cmpq $32, %rsi
  jae nat_mul__count
  cmpq $32, %rcx
  jb nat_mul__ordered⸩

/-- `nat_mul__count:` (4 instructions). -/
def b1 : Program := ⸨prog|
nat_mul__count:
  xorl %r11d, %r11d
  xorl %r10d, %r10d
  subq $3, %rsi
  jbe nat_mul__count_as⸩

/-- `nat_mul__count_a4:` (11 instructions). -/
def b2 : Program := ⸨prog|
nat_mul__count_a4:
  cmpq $1, (%rdi,%r10,8)
  sbbq $-1, %r11
  cmpq $1, 8(%rdi,%r10,8)
  sbbq $-1, %r11
  cmpq $1, 16(%rdi,%r10,8)
  sbbq $-1, %r11
  cmpq $1, 24(%rdi,%r10,8)
  sbbq $-1, %r11
  addq $4, %r10
  cmpq %rsi, %r10
  jb nat_mul__count_a4⸩

/-- `nat_mul__count_as:` (1 instructions). -/
def b3 : Program := ⸨prog|
nat_mul__count_as:
  addq $3, %rsi⸩

/-- `nat_mul__count_a:` (6 instructions). -/
def b4 : Program := ⸨prog|
nat_mul__count_a:
  cmpq %rsi, %r10
  jae nat_mul__counted_a
  cmpq $1, (%rdi,%r10,8)
  sbbq $-1, %r11
  incq %r10
  jmp nat_mul__count_a⸩

/-- `nat_mul__counted_a:` (4 instructions). -/
def b5 : Program := ⸨prog|
nat_mul__counted_a:
  xorl %r9d, %r9d
  xorl %r10d, %r10d
  subq $3, %rcx
  jbe nat_mul__count_bs⸩

/-- `nat_mul__count_b4:` (11 instructions). -/
def b6 : Program := ⸨prog|
nat_mul__count_b4:
  cmpq $1, (%rdx,%r10,8)
  sbbq $-1, %r9
  cmpq $1, 8(%rdx,%r10,8)
  sbbq $-1, %r9
  cmpq $1, 16(%rdx,%r10,8)
  sbbq $-1, %r9
  cmpq $1, 24(%rdx,%r10,8)
  sbbq $-1, %r9
  addq $4, %r10
  cmpq %rcx, %r10
  jb nat_mul__count_b4⸩

/-- `nat_mul__count_bs:` (1 instructions). -/
def b7 : Program := ⸨prog|
nat_mul__count_bs:
  addq $3, %rcx⸩

/-- `nat_mul__count_b:` (6 instructions). -/
def b8 : Program := ⸨prog|
nat_mul__count_b:
  cmpq %rcx, %r10
  jae nat_mul__counted_b
  cmpq $1, (%rdx,%r10,8)
  sbbq $-1, %r9
  incq %r10
  jmp nat_mul__count_b⸩

/-- `nat_mul__counted_b:` (12 instructions). -/
def b9 : Program := ⸨prog|
nat_mul__counted_b:
  leaq 2(%rcx), %r10
  imulq %r10, %r11
  leaq 2(%rsi), %r10
  imulq %r10, %r9
  cmpq %r11, %r9
  jae nat_mul__ordered
  movq %rdi, %r9
  movq %rdx, %rdi
  movq %r9, %rdx
  movq %rsi, %r9
  movq %rcx, %rsi
  movq %r9, %rcx⸩

/-- `nat_mul__ordered:` (5 instructions). -/
def b10 : Program := ⸨prog|
nat_mul__ordered:
  movq %rdx, %r9
  xorl %r10d, %r10d
  movq %rax, %r11
  subq $3, %r11
  jbe nat_mul__clear⸩

/-- `nat_mul__clear4:` (7 instructions). -/
def b11 : Program := ⸨prog|
nat_mul__clear4:
  movq $0, (%r8,%r10,8)
  movq $0, 8(%r8,%r10,8)
  movq $0, 16(%r8,%r10,8)
  movq $0, 24(%r8,%r10,8)
  addq $4, %r10
  cmpq %r11, %r10
  jb nat_mul__clear4⸩

/-- `nat_mul__clear:` (5 instructions). -/
def b12 : Program := ⸨prog|
nat_mul__clear:
  cmpq %rax, %r10
  jae nat_mul__cleared
  movq $0, (%r8,%r10,8)
  incq %r10
  jmp nat_mul__clear⸩

/-- `nat_mul__cleared:` (1 instructions). -/
def b13 : Program := ⸨prog|
nat_mul__cleared:
  pushq %rax⸩

/-- `nat_mul__row:` (6 instructions). -/
def b14 : Program := ⸨prog|
nat_mul__row:
  xorl %r10d, %r10d
  xorl %r11d, %r11d
  cmpq $0, (%rdi)
  je nat_mul__zero_rows
  cmpq $4, %rcx
  jb nat_mul__col⸩

/-- `nat_mul__col4:` (32 instructions). -/
def b15 : Program := ⸨prog|
nat_mul__col4:
  movq (%r9,%r10,8), %rax
  mulq (%rdi)
  addq %rax, (%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, (%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  movq 8(%r9,%r10,8), %rax
  mulq (%rdi)
  addq %rax, 8(%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, 8(%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  movq 16(%r9,%r10,8), %rax
  mulq (%rdi)
  addq %rax, 16(%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, 16(%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  movq 24(%r9,%r10,8), %rax
  mulq (%rdi)
  addq %rax, 24(%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, 24(%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  addq $4, %r10
  leaq 4(%r10), %rdx
  cmpq %rcx, %rdx
  jbe nat_mul__col4⸩

/-- `nat_mul__col:` (11 instructions). -/
def b16 : Program := ⸨prog|
nat_mul__col:
  cmpq %rcx, %r10
  jae nat_mul__col_done
  movq (%r9,%r10,8), %rax
  mulq (%rdi)
  addq %rax, (%r8,%r10,8)
  adcq $0, %rdx
  addq %r11, (%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  incq %r10
  jmp nat_mul__col⸩

/-- `nat_mul__col_done:` (5 instructions). -/
def b17 : Program := ⸨prog|
nat_mul__col_done:
  movq %r11, (%r8,%rcx,8)
  addq $8, %rdi
  addq $8, %r8
  decq %rsi
  jne nat_mul__row⸩

/-- `nat_mul__rows_done:` (4 instructions). -/
def b18 : Program := ⸨prog|
nat_mul__rows_done:
  cmpq $0, -8(%r8,%rcx,8)
  popq %rax
  jne nat_mul__done
  decq %rax⸩

/-- `nat_mul__done:` (1 instructions). -/
def b19 : Program := ⸨prog|
nat_mul__done:
  retq⸩

/-- `nat_mul__zero_rows:` (3 instructions). -/
def b20 : Program := ⸨prog|
nat_mul__zero_rows:
  movq %rsi, %r11
  subq $4, %r11
  jbe nat_mul__zero_row⸩

/-- `nat_mul__zero_rows4:` (8 instructions). -/
def b21 : Program := ⸨prog|
nat_mul__zero_rows4:
  movq (%rdi,%r10,8), %rax
  orq 8(%rdi,%r10,8), %rax
  orq 16(%rdi,%r10,8), %rax
  orq 24(%rdi,%r10,8), %rax
  jne nat_mul__zero_pass
  addq $4, %r10
  cmpq %r11, %r10
  jb nat_mul__zero_rows4⸩

/-- `nat_mul__zero_pass:` (5 instructions). -/
def b22 : Program := ⸨prog|
nat_mul__zero_pass:
  leaq (%rdi,%r10,8), %rdi
  leaq (%r8,%r10,8), %r8
  subq %r10, %rsi
  cmpq $0, (%rdi)
  jne nat_mul__row⸩

/-- `nat_mul__zero_row:` (5 instructions). -/
def b23 : Program := ⸨prog|
nat_mul__zero_row:
  addq $8, %rdi
  addq $8, %r8
  decq %rsi
  jne nat_mul__row
  jmp nat_mul__rows_done⸩

/-- `nat_mul__zero:` (2 instructions). -/
def b24 : Program := ⸨prog|
nat_mul__zero:
  xorl %eax, %eax
  retq⸩

/-- `nat_mul__nofit:` (2 instructions). -/
def b25 : Program := ⸨prog|
nat_mul__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25

end ConLecheX86.F2.Prove.Nat.Mul
