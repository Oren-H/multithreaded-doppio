import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.F9.UcCode

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.UcCodeR

set_option maxRecDepth 8192

/-- `cv_resolve:` (6 instructions). -/
def b0 : Program := ⸨prog|
cv_resolve:
  pushq %rbx
  movl %edi, %ebx
  cmpq $0, 536(%r14)
  jne cv_resolve__ovl
  callq res_mark
  jmp cv_resolve__test⸩

/-- `cv_resolve__ovl:` (1 instruction). -/
def b0o : Program := ⸨prog|
cv_resolve__ovl:
  callq consts_resolve⸩

/-- `cv_resolve__test:` (4 instructions). -/
def b0t : Program := ⸨prog|
cv_resolve__test:
  testl %eax, %eax
  je cv_resolve__fail
  popq %rbx
  retq⸩

def b1w : Program := ⸨prog|
cv_resolve__fail:
  movq %rbx, %rdi
  popq %rbx
  jmp unres_walk
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq⸩

open ConLecheX86.F2.Prove.F9.UcCode (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 bc3 bm3 b16 b17 b18) in
def code : Program := b0 ++ b0o ++ b0t ++ b1w ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ bc3 ++ bm3 ++ b16 ++ b17 ++ b18

end ConLecheX86.F2.Prove.F9.UcCodeR
