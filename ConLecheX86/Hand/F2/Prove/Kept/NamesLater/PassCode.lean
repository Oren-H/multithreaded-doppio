import Kraken.X64.Parser
import X86WP.Policy
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

/-- `names_pass:` the account grows by half of what lies between the cursor and the later root. -/
def c_np : Program := ⸨prog|
names_pass:
  movl %edx, %eax
  cmpl %ecx, %eax
  cmovbl %ecx, %eax
  subl %esi, %eax
  jbe names_pass__bit
  shrl %eax
  addq %rax, 58265672(%r14)⸩

def c_np_bit : Program := ⸨prog|
names_pass__bit:
  testl %r8d, %r8d
  je names_pass__zero
  movl %edx, %edx
  movl %ecx, %ecx
  movq 58265664(%r14), %rax
  cmpq $2097134, %rax
  ja names_pass__full
  testl $512, 0(%r15,%rdx,4)
  je names_pass__v
  movl %edx, 58720320(%r14,%rax,4)
  addq $1, %rax⸩

/-- `names_pass__v:` the value. -/
def c_np_v : Program := ⸨prog|
names_pass__v:
  testl $512, 0(%r15,%rcx,4)
  je names_pass__put
  movl %ecx, 58720320(%r14,%rax,4)
  addq $1, %rax⸩

/-- `names_pass__put:` -/
def c_np_put : Program := ⸨prog|
names_pass__put:
  movq %rax, 58265664(%r14)
  movl $8, %eax
  retq⸩

/-- `names_pass__full:` no room for two: the list is asked. -/
def c_np_full : Program := ⸨prog|
names_pass__full:
  subq $8, %rsp
  callq names_replay
  addq $8, %rsp⸩

/-- `names_pass__zero:` nothing is said. -/
def c_np_zero : Program := ⸨prog|
names_pass__zero:
  xorl %eax, %eax
  retq⸩

/-- `names_pass`, the whole routine. -/
def passCode : Program := c_np ++ c_np_bit ++ c_np_v ++ c_np_put ++ c_np_full ++ c_np_zero

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
