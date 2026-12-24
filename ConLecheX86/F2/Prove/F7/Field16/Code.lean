import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.ProjField16

/-- `proj_field:` (3 instructions). -/
def b_entry : Program := ⸨prog|
proj_field:
  xorl %r8d, %r8d
  cmpb $6, 0(%r15,%rcx,4)
  jne proj_field__value⸩

/-- `proj_field__peel:` (4 instructions). -/
def b_peel : Program := ⸨prog|
proj_field__peel:
  movl 8(%r15,%rcx,4), %ecx
  addq $1, %r8
  cmpb $6, 0(%r15,%rcx,4)
  je proj_field__peel⸩

/-- `proj_field__value:` (12 instructions). -/
def b_value : Program := ⸨prog|
proj_field__value:
  cmpb $11, 0(%r15,%rcx,4)
  jne proj_field__other
  movl 12(%r15,%rcx,4), %eax
  cmpb $1, 0(%r15,%rax,4)
  jne proj_field__other
  cmpq $0, 8(%r15,%rax,4)
  jne proj_field__other
  movl %edi, %eax
  movl %esi, %r9d
  xorl %r10d, %r10d
  cmpb $5, 0(%r15,%rax,4)
  jne proj_field__heads⸩

/-- `proj_field__count:` (7 instructions). -/
def b_count : Program := ⸨prog|
proj_field__count:
  cmpb $5, 0(%r15,%r9,4)
  jne proj_field__other
  movl 4(%r15,%rax,4), %eax
  movl 4(%r15,%r9,4), %r9d
  addq $1, %r10
  cmpb $5, 0(%r15,%rax,4)
  je proj_field__count⸩

/-- `proj_field__heads:` (24 instructions). -/
def b_heads : Program := ⸨prog|
proj_field__heads:
  cmpl %r9d, %eax
  jne proj_field__other
  subq %r8, %r10
  jbe proj_field__other
  cmpq $16, %r10
  ja proj_field__other
  cmpw $0, 2(%r15,%rdi,4)
  jne proj_field__other
  cmpw $0, 2(%r15,%rsi,4)
  jne proj_field__other
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdx, %r12
  movq %rsi, %rbx
  shlq $32, %rbx
  orq %rdi, %rbx
  movl %ecx, %r13d
  movl %r10d, 0(%rsp)
  xorl %r8d, %r8d⸩

/-- `proj_field__args:` (50 instructions). -/
def b_args : Program := ⸨prog|
proj_field__args:
  movl 8(%r15,%rdi,4), %eax
  subl 8(%r15,%rsi,4), %eax
  orl %eax, %r8d
  movl 4(%r15,%rdi,4), %edi
  movl 4(%r15,%rsi,4), %esi
  subq $1, %r10
  jne proj_field__args
  movl %r8d, 4(%rsp)
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %ebp
  callq proj_field_def
  testl %eax, %eax
  je proj_field__old
  cmpl %ebp, %edi
  je proj_field__one
  movl %edi, %edx
  movl %ebp, %edi
  callq proj_field_def
  testl %eax, %eax
  je proj_field__old
  movl 8(%r15,%r13,4), %edi
  movq 24(%r15,%r13,4), %rsi
  callq st_mk_proj
  movl %eax, %edi
  shlq $32, %rax
  orq %rax, %rbp
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  movl %ebp, %edx
  shrq $32, %rbp
  cmpl %eax, %ebp
  je proj_field__old
  movl %eax, %ebp
  movl 8(%r15,%r13,4), %edi
  movq 24(%r15,%r13,4), %rsi
  callq st_mk_proj
  movl %eax, %r13d
  movl %eax, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  cmpl %eax, %r13d
  je proj_field__old
  movl %eax, %r13d
  cmpl %eax, %ebp
  jne proj_field__two
  cmpl $0, 4(%rsp)
  je proj_field__two
  jmp proj_field__mask⸩

/-- `proj_field__one:` (15 instructions). -/
def b_one : Program := ⸨prog|
proj_field__one:
  cmpl $0, 4(%rsp)
  je proj_field__old
  movl %edi, %edx
  movl 8(%r15,%r13,4), %edi
  movq 24(%r15,%r13,4), %rsi
  callq st_mk_proj
  movl %eax, %r13d
  movl %eax, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  cmpl %eax, %r13d
  je proj_field__stuck
  movl %eax, %r13d
  movl %eax, %ebp⸩

/-- `proj_field__mask:` (18 instructions). -/
def b_mask : Program := ⸨prog|
proj_field__mask:
  cmpb $0, 1240(%r14)
  jne proj_field__two
  cmpq $0, 536(%r14)
  jne proj_field__two
  movl %r13d, %edi
  movl 0(%rsp), %esi
  movq %r12, %rdx
  callq proj_mask
  movl %eax, %ecx
  shrl $24, %ecx
  andl $7, %ecx
  cmpl $7, %ecx
  je proj_field__two
  andl $16777215, %eax
  shll $2, %ecx
  movl $1, %ebp
  shll %cl, %ebp
  orl %eax, %ebp⸩

/-- `proj_field__bit:` (13 instructions). -/
def b_bit : Program := ⸨prog|
proj_field__bit:
  cmpl $1, %ebp
  je proj_field__yes
  movl 0(%rsp), %eax
  subl $1, %eax
  movl %ebp, %ecx
  andl $15, %ecx
  shrl $4, %ebp
  subl %ecx, %eax
  movl %ebx, %ecx
  movq %rbx, %rdx
  shrq $32, %rdx
  testl %eax, %eax
  je proj_field__bit_at⸩

/-- `proj_field__bit_w:` (4 instructions). -/
def b_bit_w : Program := ⸨prog|
proj_field__bit_w:
  movl 4(%r15,%rcx,4), %ecx
  movl 4(%r15,%rdx,4), %edx
  subl $1, %eax
  jne proj_field__bit_w⸩

/-- `proj_field__bit_at:` (9 instructions). -/
def b_bit_at : Program := ⸨prog|
proj_field__bit_at:
  movl 8(%r15,%rcx,4), %edi
  movl 8(%r15,%rdx,4), %esi
  cmpl %esi, %edi
  je proj_field__bit
  movq %r12, %rdx
  callq defeq
  testl %eax, %eax
  jne proj_field__bit
  movl %r13d, %ebp⸩

/-- `proj_field__two:` (4 instructions). -/
def b_two : Program := ⸨prog|
proj_field__two:
  movl 0(%rsp), %ecx
  movl %ebx, %edx
  shrq $32, %rbx
  subq $128, %rsp⸩

/-- `proj_field__fill:` (9 instructions). -/
def b_fill : Program := ⸨prog|
proj_field__fill:
  movl 8(%r15,%rdx,4), %eax
  movl %eax, -8(%rsp,%rcx,8)
  movl 8(%r15,%rbx,4), %eax
  movl %eax, -4(%rsp,%rcx,8)
  movl 4(%r15,%rdx,4), %edx
  movl 4(%r15,%rbx,4), %ebx
  subq $1, %rcx
  jne proj_field__fill
  xorl %ebx, %ebx⸩

/-- `proj_field__make:` (32 instructions). -/
def b_make : Program := ⸨prog|
proj_field__make:
  movl %ebp, %edi
  movl (%rsp,%rbx,8), %esi
  callq st_mk_app
  movl %eax, %ebp
  movl %r13d, %edi
  movl 4(%rsp,%rbx,8), %esi
  callq st_mk_app
  movl %eax, %r13d
  addq $1, %rbx
  cmpl 128(%rsp), %ebx
  jb proj_field__make
  addq $128, %rsp
  movl %ebp, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  movl %eax, %ebp
  movl %r13d, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  cmpl %eax, %ebp
  je proj_field__yes
  movl %ebp, %edi
  movl %eax, %esi
  movq %r12, %rdx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp defeq⸩

/-- `proj_field__stuck:` (2 instructions). -/
def b_stuck : Program := ⸨prog|
proj_field__stuck:
  movl 0(%rsp), %ebp
  subq $1, %rbp⸩

/-- `proj_field__ask:` (6 instructions). -/
def b_ask : Program := ⸨prog|
proj_field__ask:
  movl %ebx, %ecx
  movq %rbx, %rdx
  shrq $32, %rdx
  movq %rbp, %rax
  testq %rax, %rax
  je proj_field__ask_at⸩

/-- `proj_field__ask_walk:` (4 instructions). -/
def b_ask_walk : Program := ⸨prog|
proj_field__ask_walk:
  movl 4(%r15,%rcx,4), %ecx
  movl 4(%r15,%rdx,4), %edx
  subq $1, %rax
  jne proj_field__ask_walk⸩

/-- `proj_field__ask_at:` (8 instructions). -/
def b_ask_at : Program := ⸨prog|
proj_field__ask_at:
  movl 8(%r15,%rcx,4), %edi
  movl 8(%r15,%rdx,4), %esi
  cmpl %esi, %edi
  je proj_field__ask_n
  movq %r12, %rdx
  callq defeq
  testl %eax, %eax
  je proj_field__old⸩

/-- `proj_field__ask_n:` (2 instructions). -/
def b_ask_n : Program := ⸨prog|
proj_field__ask_n:
  subq $1, %rbp
  jae proj_field__ask⸩

/-- `proj_field__yes:` (2 instructions). -/
def b_yes : Program := ⸨prog|
proj_field__yes:
  movl $1, %eax
  jmp proj_field__ret⸩

/-- `proj_field__old:` (1 instructions). -/
def b_old : Program := ⸨prog|
proj_field__old:
  movl $2, %eax⸩

/-- `proj_field__ret:` (6 instructions). -/
def b_ret : Program := ⸨prog|
proj_field__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `proj_field__other:` (2 instructions). -/
def b_other : Program := ⸨prog|
proj_field__other:
  movl $2, %eax
  retq⸩

/-- `proj_field`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_peel ++ b_value ++ b_count ++ b_heads ++ b_args ++ b_one ++ b_mask ++ b_bit ++ b_bit_w ++ b_bit_at ++ b_two ++
    b_fill ++ b_make ++ b_stuck ++ b_ask ++ b_ask_walk ++ b_ask_at ++ b_ask_n ++ b_yes ++ b_old ++ b_ret ++ b_other

end ConLecheX86.F2.Prove.F7.ProjField16

namespace ConLecheX86.F2.Prove.F7.ProjFieldHead16

/-- `proj_field_def:` (3 instructions). -/
def b_entry : Program := ⸨prog|
proj_field_def:
  movl %edi, %eax
  cmpb $5, 0(%r15,%rax,4)
  jne proj_field_def__head⸩

/-- `proj_field_def__walk:` (3 instructions). -/
def b_walk : Program := ⸨prog|
proj_field_def__walk:
  movl 4(%r15,%rax,4), %eax
  cmpb $5, 0(%r15,%rax,4)
  je proj_field_def__walk⸩

/-- `proj_field_def__head:` (11 instructions). -/
def b_head : Program := ⸨prog|
proj_field_def__head:
  cmpb $4, 0(%r15,%rax,4)
  jne proj_field_def__no
  movl 8(%r15,%rax,4), %eax
  movl 16(%r15,%rax,4), %eax
  testl %eax, %eax
  je proj_field_def__no
  movq 1248(%r14), %r11
  cmpb $2, (%r11,%rax,8)
  jne proj_field_def__no
  movl $1, %eax
  retq⸩

/-- `proj_field_def__no:` (2 instructions). -/
def b_no : Program := ⸨prog|
proj_field_def__no:
  xorl %eax, %eax
  retq⸩

/-- `proj_field_def`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_walk ++ b_head ++ b_no

end ConLecheX86.F2.Prove.F7.ProjFieldHead16
