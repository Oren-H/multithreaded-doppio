import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.Kept.XSeen

set_option maxRecDepth 8192

/-- `kr_x_seen:` (9 instructions). -/
def b0 : Program := ⸨prog|
kr_x_seen:
  testl $1024, 0(%r15,%rdi,4)
  jne kr_x_seen__two
  movl $7, %r9d
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 568(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 880(%r14), %r8⸩

/-- `kr_x_seen__probe:` (8 instructions). -/
def b1 : Program := ⸨prog|
kr_x_seen__probe:
  movq (%r8,%rax), %rcx
  testq %rcx, %rcx
  je kr_x_seen__new
  cmpl %edi, %ecx
  je kr_x_seen__hit
  addq $8, %rax
  andq 560(%r14), %rax
  jmp kr_x_seen__probe⸩

/-- `kr_x_seen__hit:` (6 instructions). -/
def b2 : Program := ⸨prog|
kr_x_seen__hit:
  shrq $32, %rcx
  shlq $5, %rcx
  addq 888(%r14), %rcx
  movl (%rcx,%r9,4), %eax
  movl $1, (%rcx,%r9,4)
  retq⸩

/-- `kr_x_seen__new:` (21 instructions). -/
def b3 : Program := ⸨prog|
kr_x_seen__new:
  movq 576(%r14), %rcx
  cmpq 584(%r14), %rcx
  jae kr_x_seen__two
  movq 552(%r14), %r10
  cmpq 2152(%r14), %r10
  jae kr_x_seen__two
  addq $1, 576(%r14)
  addq $1, 552(%r14)
  movq %r10, %rsi
  shlq $32, %rsi
  orq %rdi, %rsi
  movq %rsi, (%r8,%rax)
  shlq $5, %r10
  addq 888(%r14), %r10
  movq $0, (%r10)
  movq $0, 8(%r10)
  movq $0, 16(%r10)
  movq $0, 24(%r10)
  movl $1, (%r10,%r9,4)
  xorl %eax, %eax
  retq⸩

/-- `kr_x_seen__two:` (2 instructions). -/
def b4 : Program := ⸨prog|
kr_x_seen__two:
  movl $2, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.Hand.Prove.Kept.XSeen
