import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Iota.FlagsAt

/-- `ib_flags_at:` (15 instructions). -/
def b0 : Program := ⸨prog|
ib_flags_at:
  movl %esi, %esi
  movl 24(%rdi), %r8d
  xorl %eax, %eax
  xorl %edx, %edx
  testl $4, %r8d
  je ib_flags_at__derived
  cmpl 0(%rdi), %esi
  jae ib_flags_at__decl_n
  movq 48(%rdi), %rcx
  leaq (%rsi,%rsi,4), %r9
  movl 32(%rcx,%r9,8), %eax
  movl %eax, %r10d
  andl $16128, %eax
  andl $256, %r10d
  subl %r10d, %eax⸩

/-- `ib_flags_at__decl_n:` (10 instructions). -/
def b1 : Program := ⸨prog|
ib_flags_at__decl_n:
  testl $1, %r8d
  jne ib_flags_at__done
  movl $1, %edx
  testl $2, %r8d
  je ib_flags_at__done
  cmpl $0, 0(%rdi)
  je ib_flags_at__bounded
  movq 48(%rdi), %rcx
  testl $512, 32(%rcx)
  jne ib_flags_at__done⸩

/-- `ib_flags_at__bounded:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_flags_at__bounded:
  movl $3, %edx
  retq⸩

/-- `ib_flags_at__derived:` (3 instructions). -/
def b3 : Program := ⸨prog|
ib_flags_at__derived:
  testl $2, %r8d
  je ib_flags_at__d_large
  orl $512, %eax⸩

/-- `ib_flags_at__d_large:` (3 instructions). -/
def b4 : Program := ⸨prog|
ib_flags_at__d_large:
  testl $1, %r8d
  je ib_flags_at__d_member
  orl $8192, %eax⸩

/-- `ib_flags_at__d_member:` (11 instructions). -/
def b5 : Program := ⸨prog|
ib_flags_at__d_member:
  cmpl 0(%rdi), %esi
  jae ib_flags_at__done
  movq 48(%rdi), %rcx
  leaq (%rsi,%rsi,4), %r9
  leaq (%rcx,%r9,8), %rcx
  cmpl $1, 20(%rcx)
  jne ib_flags_at__done
  cmpl $0, 12(%rcx)
  jne ib_flags_at__d_k
  orl $2048, %eax
  orl $4096, %eax⸩

/-- `ib_flags_at__d_k:` (10 instructions). -/
def b6 : Program := ⸨prog|
ib_flags_at__d_k:
  cmpl $1, 0(%rdi)
  jne ib_flags_at__done
  testl $2, %r8d
  je ib_flags_at__done
  movl 16(%rcx), %r9d
  leaq (%r9,%r9,2), %r9
  movq 56(%rdi), %r10
  cmpl $0, 8(%r10,%r9,8)
  jne ib_flags_at__done
  orl $1024, %eax⸩

/-- `ib_flags_at__done:` (1 instructions). -/
def b7 : Program := ⸨prog|
ib_flags_at__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

end ConLecheX86.Prove.F11.Iota.FlagsAt
