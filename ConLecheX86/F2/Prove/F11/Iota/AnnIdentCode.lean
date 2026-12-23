import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Iota.AnnIdentT
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-- `ib_ann_ident:` (66 instructions). -/
def b0 : Program := ⸨prog|
ib_ann_ident:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movq %rsi, %rbx
  callq env_find
  testq %rax, %rax
  je ib_ann_ident__no
  cmpb $2, 0(%rax)
  jne ib_ann_ident__no
  movl 12(%rax), %ecx
  leaq (%rdx,%rcx,8), %rcx
  cmpl $1, (%rcx)
  jne ib_ann_ident__no
  movl 4(%rcx), %esi
  movl 20(%rax), %edi
  cmpb $6, (%r15,%rdi,4)
  jne ib_ann_ident__no
  movl 4(%r15,%rdi,4), %ecx
  movl 8(%r15,%rdi,4), %edi
  cmpb $3, (%r15,%rcx,4)
  jne ib_ann_ident__no
  movl 8(%r15,%rcx,4), %ecx
  cmpb $20, (%r15,%rcx,4)
  jne ib_ann_ident__no
  movl 8(%r15,%rcx,4), %ecx
  cmpq $1, %rbx
  je ib_ann_ident__ar1
  cmpq $2, %rbx
  jne ib_ann_ident__no
  cmpb $6, (%r15,%rdi,4)
  jne ib_ann_ident__no
  movl 8(%r15,%rdi,4), %eax
  cmpb $1, (%r15,%rax,4)
  jne ib_ann_ident__no
  cmpq $1, 8(%r15,%rax,4)
  jne ib_ann_ident__no
  cmpl %ecx, %esi
  jne ib_ann_ident__no
  movl 4(%r15,%rdi,4), %ebp
  xorl %edi, %edi
  callq st_mk_bvar
  cmpl %eax, %ebp
  je ib_ann_ident__yes
  cmpb $4, (%r15,%rbp,4)
  jne ib_ann_ident__no
  movl 12(%r15,%rbp,4), %eax
  cmpq $0, 8(%r15,%rax,4)
  jne ib_ann_ident__no
  movabsq $29113321788762477, %rax
  movq %rax, (%rsp)
  movq %rsp, %rdi
  movl $7, %esi
  callq st_intern_str
  movl 8(%r15,%rbp,4), %edi
  movl %eax, %esi
  callq st_mk_nstr
  movl %eax, %edi
  callq env_find
  testq %rax, %rax
  je ib_ann_ident__no
  cmpl 16(%rax), %ebp
  jne ib_ann_ident__no
  movl 12(%rax), %ecx
  cmpl $0, (%rdx,%rcx,8)
  jne ib_ann_ident__no
  jmp ib_ann_ident__yes⸩

/-- `ib_ann_ident__ar1:` (6 instructions). -/
def b1 : Program := ⸨prog|
ib_ann_ident__ar1:
  cmpb $1, (%r15,%rdi,4)
  jne ib_ann_ident__no
  cmpq $0, 8(%r15,%rdi,4)
  jne ib_ann_ident__no
  cmpl %ecx, %esi
  jne ib_ann_ident__no⸩

/-- `ib_ann_ident__yes:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_ann_ident__yes:
  movl $1, %eax
  jmp ib_ann_ident__ret⸩

/-- `ib_ann_ident__no:` (1 instructions). -/
def b3 : Program := ⸨prog|
ib_ann_ident__no:
  xorl %eax, %eax⸩

/-- `ib_ann_ident__ret:` (4 instructions). -/
def b4 : Program := ⸨prog|
ib_ann_ident__ret:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.F2.Prove.F11.Iota.AnnIdentT
