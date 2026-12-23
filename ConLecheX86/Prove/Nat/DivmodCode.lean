import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.Divmod

/-- `nat_divmod:` (7 instructions). -/
def b0 : Program := ⸨prog|
nat_divmod:
  cmpq %rcx, %rsi
  jb nat_divmod__small
  cmpq $1, %rcx
  jne nat_divmod__long
  movq (%rdx), %r10
  xorl %edx, %edx
  movq %rsi, %rcx⸩

/-- `nat_divmod__w_loop:` (7 instructions). -/
def b1 : Program := ⸨prog|
nat_divmod__w_loop:
  testq %rcx, %rcx
  je nat_divmod__w_end
  decq %rcx
  movq (%rdi,%rcx,8), %rax
  divq %r10
  movq %rax, (%r8,%rcx,8)
  jmp nat_divmod__w_loop⸩

/-- `nat_divmod__w_end:` (5 instructions). -/
def b2 : Program := ⸨prog|
nat_divmod__w_end:
  movq %rdx, (%r9)
  negq %rdx
  sbbq %rdx, %rdx
  negq %rdx
  jmp nat_divmod__strip_q⸩

/-- `nat_divmod__small:` (1 instructions). -/
def b3 : Program := ⸨prog|
nat_divmod__small:
  xorl %r10d, %r10d⸩

/-- `nat_divmod__s_loop:` (6 instructions). -/
def b4 : Program := ⸨prog|
nat_divmod__s_loop:
  cmpq %rsi, %r10
  jae nat_divmod__s_end
  movq (%rdi,%r10,8), %r11
  movq %r11, (%r9,%r10,8)
  incq %r10
  jmp nat_divmod__s_loop⸩

/-- `nat_divmod__s_end:` (3 instructions). -/
def b5 : Program := ⸨prog|
nat_divmod__s_end:
  xorl %eax, %eax
  movq %rsi, %rdx
  retq⸩

/-- `nat_divmod__long:` (5 instructions). -/
def b6 : Program := ⸨prog|
nat_divmod__long:
  movq %rcx, %r10
  movq %rsi, %rcx
  subq %r10, %rcx
  incq %rcx
  xorl %r11d, %r11d⸩

/-- `nat_divmod__c_loop:` (5 instructions). -/
def b7 : Program := ⸨prog|
nat_divmod__c_loop:
  movq (%rdi,%r11,8), %rax
  movq %rax, (%r8,%r11,8)
  incq %r11
  cmpq %rcx, %r11
  jb nat_divmod__c_loop⸩

/-- `nat_divmod__qz_loop:` (6 instructions). -/
def b8 : Program := ⸨prog|
nat_divmod__qz_loop:
  movq $0, (%r8,%r11,8)
  incq %r11
  cmpq %rsi, %r11
  jb nat_divmod__qz_loop
  leaq (%rdi,%rcx,8), %rdi
  xorl %r11d, %r11d⸩

/-- `nat_divmod__t_loop:` (9 instructions). -/
def b9 : Program := ⸨prog|
nat_divmod__t_loop:
  movq (%rdi,%r11,8), %rax
  movq %rax, (%r9,%r11,8)
  incq %r11
  leaq 1(%r11), %rax
  cmpq %r10, %rax
  jb nat_divmod__t_loop
  movq $0, (%r9,%r11,8)
  movq $0, 8(%r9,%r11,8)
  shlq $6, %rcx⸩

/-- `nat_divmod__bit_loop:` (13 instructions). -/
def b10 : Program := ⸨prog|
nat_divmod__bit_loop:
  testq %rcx, %rcx
  je nat_divmod__bit_end
  decq %rcx
  movq %rcx, %r11
  shrq $6, %r11
  movl $1, %edi
  shlq %cl, %rdi
  movq (%r8,%r11,8), %rax
  andq %rdi, %rax
  xorq %rax, (%r8,%r11,8)
  negq %rax
  sbbq %rdi, %rdi
  xorl %r11d, %r11d⸩

/-- `nat_divmod__dbl_loop:` (9 instructions). -/
def b11 : Program := ⸨prog|
nat_divmod__dbl_loop:
  cmpq %r10, %r11
  ja nat_divmod__dbl_end
  movq (%r9,%r11,8), %rax
  negq %rdi
  adcq %rax, %rax
  sbbq %rdi, %rdi
  movq %rax, (%r9,%r11,8)
  incq %r11
  jmp nat_divmod__dbl_loop⸩

/-- `nat_divmod__dbl_end:` (3 instructions). -/
def b12 : Program := ⸨prog|
nat_divmod__dbl_end:
  cmpq $0, (%r9,%r10,8)
  jne nat_divmod__ge
  movq %r10, %r11⸩

/-- `nat_divmod__cmp_loop:` (8 instructions). -/
def b13 : Program := ⸨prog|
nat_divmod__cmp_loop:
  testq %r11, %r11
  je nat_divmod__ge
  decq %r11
  movq (%r9,%r11,8), %rax
  cmpq (%rdx,%r11,8), %rax
  jb nat_divmod__next
  ja nat_divmod__ge
  jmp nat_divmod__cmp_loop⸩

/-- `nat_divmod__ge:` (2 instructions). -/
def b14 : Program := ⸨prog|
nat_divmod__ge:
  xorl %edi, %edi
  xorl %r11d, %r11d⸩

/-- `nat_divmod__sub_loop:` (8 instructions). -/
def b15 : Program := ⸨prog|
nat_divmod__sub_loop:
  cmpq %r10, %r11
  jae nat_divmod__sub_top
  movq (%rdx,%r11,8), %rax
  negq %rdi
  sbbq %rax, (%r9,%r11,8)
  sbbq %rdi, %rdi
  incq %r11
  jmp nat_divmod__sub_loop⸩

/-- `nat_divmod__sub_top:` (7 instructions). -/
def b16 : Program := ⸨prog|
nat_divmod__sub_top:
  negq %rdi
  sbbq $0, (%r9,%r10,8)
  movl $1, %eax
  shlq %cl, %rax
  movq %rcx, %r11
  shrq $6, %r11
  orq %rax, (%r8,%r11,8)⸩

/-- `nat_divmod__next:` (1 instructions). -/
def b17 : Program := ⸨prog|
nat_divmod__next:
  jmp nat_divmod__bit_loop⸩

/-- `nat_divmod__bit_end:` (1 instructions). -/
def b18 : Program := ⸨prog|
nat_divmod__bit_end:
  leaq 1(%r10), %rdx⸩

/-- `nat_divmod__strip_r:` (6 instructions). -/
def b19 : Program := ⸨prog|
nat_divmod__strip_r:
  testq %rdx, %rdx
  je nat_divmod__strip_q
  cmpq $0, -8(%r9,%rdx,8)
  jne nat_divmod__strip_q
  decq %rdx
  jmp nat_divmod__strip_r⸩

/-- `nat_divmod__strip_q:` (1 instructions). -/
def b20 : Program := ⸨prog|
nat_divmod__strip_q:
  movq %rsi, %rax⸩

/-- `nat_divmod__strip_q_loop:` (6 instructions). -/
def b21 : Program := ⸨prog|
nat_divmod__strip_q_loop:
  testq %rax, %rax
  je nat_divmod__done
  cmpq $0, -8(%r8,%rax,8)
  jne nat_divmod__done
  decq %rax
  jmp nat_divmod__strip_q_loop⸩

/-- `nat_divmod__done:` (1 instructions). -/
def b22 : Program := ⸨prog|
nat_divmod__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22

end ConLecheX86.Prove.Nat.Divmod
