import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.Store.GenVarLs

/-- `st_gen_var_ls:` (6 instructions). -/
def b0 : Program := ⸨prog|
st_gen_var_ls:
  movq 72(%r14), %r9
  leaq (%r15,%r9,4), %r9
  movabsq $11400714819323198485, %r10
  movzbl 0(%r9), %eax
  imulq %r10, %rax
  movl $1, %ecx⸩

/-- `st_gen_var_ls__hash:` (12 instructions). -/
def b1 : Program := ⸨prog|
st_gen_var_ls__hash:
  xorq (%r9,%rcx,8), %rax
  imulq %r10, %rax
  addq $1, %rcx
  cmpq %rdi, %rcx
  jb st_gen_var_ls__hash
  movq %rax, %r10
  shrq $32, %r10
  orl $-2147483648, %r10d
  movzbl 336(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 320(%r14), %r8⸩

/-- `st_gen_var_ls__probe:` (10 instructions). -/
def b2 : Program := ⸨prog|
st_gen_var_ls__probe:
  movq (%r8,%rax), %r11
  testq %r11, %r11
  je st_gen_var_ls__miss
  cmpl %r10d, %r11d
  jne st_gen_var_ls__next
  shrq $32, %r11
  movzbl 0(%r9), %ecx
  cmpb %cl, 0(%r15,%r11,4)
  jne st_gen_var_ls__next
  movl $1, %ecx⸩

/-- `st_gen_var_ls__cmp:` (10 instructions). -/
def b3 : Program := ⸨prog|
st_gen_var_ls__cmp:
  leaq (%r11,%rcx,2), %rdx
  movq (%r15,%rdx,4), %rdx
  cmpq %rdx, (%r9,%rcx,8)
  jne st_gen_var_ls__next
  addq $1, %rcx
  cmpq %rdi, %rcx
  jb st_gen_var_ls__cmp
  movq %rsi, 72(%r14)
  movl %r11d, %eax
  retq⸩

/-- `st_gen_var_ls__next:` (3 instructions). -/
def b4 : Program := ⸨prog|
st_gen_var_ls__next:
  addq $8, %rax
  andq 328(%r14), %rax
  jmp st_gen_var_ls__probe⸩

/-- `st_gen_var_ls__miss:` (15 instructions). -/
def b5 : Program := ⸨prog|
st_gen_var_ls__miss:
  movq 344(%r14), %rcx
  cmpq 352(%r14), %rcx
  jae cl_exhausted
  addq $1, %rcx
  movq %rcx, 344(%r14)
  movl %r10d, 4(%r9)
  movq 72(%r14), %rdx
  movq %rdx, %rcx
  shlq $32, %rcx
  orq %r10, %rcx
  movq %rcx, (%r8,%rax)
  leaq (%rdx,%rdi,2), %rcx
  movq %rcx, 72(%r14)
  movl %edx, %eax
  retq⸩

/-- `st_gen_var_ls`'s blocks. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

end ConLecheX86.Hand.Prove.Store.GenVarLs
