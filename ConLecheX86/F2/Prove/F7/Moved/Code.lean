import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.Moved

set_option maxRecDepth 8192

/-- `mq_walk:` (9 instructions). -/
def b_walk : Program := ⸨prog|
mq_walk:
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je mq_walk__fine
  subq $1, %r9
  jb mq_walk__stop
  cmpb $5, %al
  jne mq_walk__notapp
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi⸩

/-- `mq_walk__two:` (9 instructions). -/
def b_walk_two : Program := ⸨prog|
mq_walk__two:
  testl $256, 0(%r15,%rax,4)
  je mq_walk
  pushq %rdi
  movl %eax, %edi
  callq mq_walk
  popq %rdi
  testl %eax, %eax
  je mq_walk
  retq⸩

/-- `mq_walk__fine:` (2 instructions). -/
def b_walk_fine : Program := ⸨prog|
mq_walk__fine:
  xorl %eax, %eax
  retq⸩

/-- `mq_walk__stop:` (2 instructions). -/
def b_walk_stop : Program := ⸨prog|
mq_walk__stop:
  movl $1, %eax
  retq⸩

/-- `mq_walk__notapp:` (9 instructions). -/
def b_walk_notapp : Program := ⸨prog|
mq_walk__notapp:
  cmpb $2, %al
  je mq_walk__fvar
  cmpb $11, %al
  je mq_walk__proj
  cmpb $8, %al
  je mq_walk__let
  movl 4(%r15,%rdi,4), %eax
  movl 8(%r15,%rdi,4), %edi
  jmp mq_walk__two⸩

/-- `mq_walk__proj:` (2 instructions). -/
def b_walk_proj : Program := ⸨prog|
mq_walk__proj:
  movl 12(%r15,%rdi,4), %edi
  jmp mq_walk⸩

/-- `mq_walk__let:` (9 instructions). -/
def b_walk_let : Program := ⸨prog|
mq_walk__let:
  pushq %rdi
  movl 8(%r15,%rdi,4), %edi
  callq mq_walk
  popq %rdi
  testl %eax, %eax
  jne mq_walk__stop
  movl 12(%r15,%rdi,4), %eax
  movl 24(%r15,%rdi,4), %edi
  jmp mq_walk__two⸩

/-- `mq_walk__fvar:` (11 instructions). -/
def b_walk_fvar : Program := ⸨prog|
mq_walk__fvar:
  cmpl %edi, %esi
  je mq_walk__stop
  movl 12(%r15,%rdi,4), %eax
  testl $256, 0(%r15,%rax,4)
  jne mq_walk__stop
  cmpl $2147483647, 8(%r15,%rdi,4)
  jae mq_walk__x
  cmpl $1073741824, 8(%r15,%rdi,4)
  jb mq_walk__stop
  xorl %eax, %eax
  retq⸩

/-- `mq_walk__x:` (6 instructions). -/
def b_walk_x : Program := ⸨prog|
mq_walk__x:
  testl %r8d, %r8d
  je mq_walk__first
  cmpl %edi, %r8d
  jne mq_walk__stop
  xorl %eax, %eax
  retq⸩

/-- `mq_walk__first:` (3 instructions). -/
def b_walk_first : Program := ⸨prog|
mq_walk__first:
  movl %edi, %r8d
  xorl %eax, %eax
  retq⸩

/-- `mq_walk`: its blocks in the order of the file. -/
def walkCode : Program := b_walk ++ b_walk_two ++ b_walk_fine ++ b_walk_stop ++ b_walk_notapp ++ b_walk_proj ++ b_walk_let ++ b_walk_fvar ++ b_walk_x ++ b_walk_first

/-- `mq_move:` (35 instructions). -/
def b_move : Program := ⸨prog|
mq_move:
  movl 3744(%r14), %eax
  cmpq 3672(%r14), %rax
  jae mq_move__none
  movq %rax, %rcx
  shlq $4, %rcx
  movl 277872640(%r14,%rcx), %ecx
  testl %ecx, %ecx
  je mq_move__none
  cmpl $2147483647, 8(%r15,%rcx,4)
  jb mq_move__none
  cmpq %rdx, %rax
  jae mq_move__no
  addq $32, 3832(%r14)
  movq 72(%r14), %rax
  cmpq 3824(%r14), %rax
  jb mq_move__no
  cmpq $536870912, %rdx
  ja mq_move__no
  movzwl 2(%r15,%rdi,4), %eax
  movzwl 2(%r15,%rsi,4), %ecx
  orl %ecx, %eax
  jne mq_move__no
  movq 80(%r14), %rax
  subq 72(%r14), %rax
  cmpq $1048576, %rax
  jb mq_move__no
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movl %esi, %ebp
  movq 3832(%r14), %r9
  cmpq $2048, %r9
  jbe mq_move__look
  movl $2048, %r9d⸩

/-- `mq_move__look:` (66 instructions). -/
def b_move_look : Program := ⸨prog|
mq_move__look:
  movq %r9, %r12
  xorl %esi, %esi
  xorl %r8d, %r8d
  callq mq_walk
  testl %eax, %eax
  jne mq_move__stop
  movl %ebp, %edi
  callq mq_walk
  testl %eax, %eax
  jne mq_move__stop
  movq %r12, %rax
  subq %r9, %rax
  subq %rax, 3832(%r14)
  testl %r8d, %r8d
  je mq_move__out
  movl 20(%r15,%r8,4), %eax
  cmpq 3672(%r14), %rax
  jae mq_move__shut
  shlq $4, %rax
  cmpl %r8d, 277872640(%r14,%rax)
  jne mq_move__shut
  movl 277872644(%r14,%rax), %ecx
  cmpq 3672(%r14), %rcx
  jae mq_move__shut
  shlq $4, %rcx
  movl 277872640(%r14,%rcx), %esi
  testl %esi, %esi
  je mq_move__shut
  cmpl $1073741824, 8(%r15,%rsi,4)
  jne mq_move__shut
  movl 12(%r15,%rsi,4), %ecx
  cmpl %ecx, 12(%r15,%r8,4)
  jne mq_move__shut
  movq %r12, %r9
  movl %ebx, %edi
  callq mq_walk
  testl %eax, %eax
  jne mq_move__shut
  movl %ebp, %edi
  callq mq_walk
  testl %eax, %eax
  jne mq_move__shut
  movl 20(%r15,%r8,4), %r12d
  shlq $32, %r12
  orq %rsi, %r12
  movl %ebx, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  movl $1, %edx
  callq ctx_close
  movl %eax, %edi
  movl %r12d, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  movl %ebp, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  movl $1, %edx
  callq ctx_close
  movl %eax, %edi
  movl %r12d, %esi
  xorl %edx, %edx
  callq inst1_m
  shlq $32, %rax
  orq %rbx, %rax⸩

/-- `mq_move__ret:` (4 instructions). -/
def b_move_ret : Program := ⸨prog|
mq_move__ret:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `mq_move__stop:` (3 instructions). -/
def b_move_stop : Program := ⸨prog|
mq_move__stop:
  testq %r9, %r9
  jns mq_move__left
  xorl %r9d, %r9d⸩

/-- `mq_move__left:` (2 instructions). -/
def b_move_left : Program := ⸨prog|
mq_move__left:
  subq %r9, %r12
  subq %r12, 3832(%r14)⸩

/-- `mq_move__shut:` (3 instructions). -/
def b_move_shut : Program := ⸨prog|
mq_move__shut:
  movq 72(%r14), %rax
  addq $524288, %rax
  movq %rax, 3824(%r14)⸩

/-- `mq_move__out:` (2 instructions). -/
def b_move_out : Program := ⸨prog|
mq_move__out:
  xorl %eax, %eax
  jmp mq_move__ret⸩

/-- `mq_move__none:` (1 instructions). -/
def b_move_none : Program := ⸨prog|
mq_move__none:
  movl $-1, 3744(%r14)⸩

/-- `mq_move__no:` (2 instructions). -/
def b_move_no : Program := ⸨prog|
mq_move__no:
  xorl %eax, %eax
  retq⸩

/-- `mq_move`: its blocks in the order of the file. -/
def moveCode : Program := b_move ++ b_move_look ++ b_move_ret ++ b_move_stop ++ b_move_left ++ b_move_shut ++ b_move_out ++ b_move_none ++ b_move_no

end ConLecheX86.F2.Prove.F7.Moved
