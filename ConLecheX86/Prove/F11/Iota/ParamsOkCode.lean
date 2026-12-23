import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Iota.ParamsOk

/-- `ib_params_ok:` (7 instructions). -/
def b0 : Program := ⸨prog|
ib_params_ok:
  movl %edi, %edi
  movl %esi, %esi
  movq 1112(%r14), %r8
  leaq (%r8,%rdi,8), %r8
  movq (%r8), %r9
  addq $8, %r8
  movzwl %r9w, %ecx⸩

/-- `ib_params_ok__types:` (4 instructions). -/
def b1 : Program := ⸨prog|
ib_params_ok__types:
  testl %ecx, %ecx
  je ib_params_ok__ctors0
  movl 16(%r8), %eax
  xorl %edx, %edx⸩

/-- `ib_params_ok__type_next:` (3 instructions). -/
def b4 : Program := ⸨prog|
ib_params_ok__type_next:
  addq $32, %r8
  subl $1, %ecx
  jmp ib_params_ok__types⸩

/-- `ib_params_ok__ctors0:` (2 instructions). -/
def b5 : Program := ⸨prog|
ib_params_ok__ctors0:
  shrq $16, %r9
  movzwl %r9w, %ecx⸩

/-- `ib_params_ok__ctors:` (8 instructions). -/
def b6 : Program := ⸨prog|
ib_params_ok__ctors:
  testl %ecx, %ecx
  je ib_params_ok__yes
  movl 24(%r8), %eax
  cmpq %rsi, %rax
  jne ib_params_ok__no
  addq $32, %r8
  subl $1, %ecx
  jmp ib_params_ok__ctors⸩

/-- `ib_params_ok__yes:` (2 instructions). -/
def b7 : Program := ⸨prog|
ib_params_ok__yes:
  movl $1, %eax
  retq⸩

/-- `ib_params_ok__no:` (2 instructions). -/
def b8 : Program := ⸨prog|
ib_params_ok__no:
  xorl %eax, %eax
  retq⸩

end ConLecheX86.Prove.F11.Iota.ParamsOk
