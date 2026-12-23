import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB

/-- `ib_iota_parts_at:` (32 instructions). -/
def b0 : Program := ⸨prog|
ib_iota_parts_at:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rdi, %r12
  movq %rsi, %r13
  movq %rcx, 8(%rsp)
  movq %r8, 16(%rsp)
  movl 28(%rdx), %eax
  movq %rax, 24(%rsp)
  movl 24(%rdx), %eax
  movq %rax, 32(%rsp)
  movl 24(%r12), %eax
  movq %rax, 40(%rsp)
  movl 4(%rcx), %eax
  movq %rax, 48(%rsp)
  movl $72, %edi
  callq ib_alloc
  movq %rax, %rbx
  movq 8(%rsp), %rcx
  movl 12(%rcx), %eax
  testl %eax, %eax
  je ib_iota_parts_at__plainlv
  movq 16(%rsp), %rcx
  leaq (%rcx,%rax,8), %rax
  leaq 8(%rax), %rdi
  movl 4(%rax), %esi
  callq st_mk_llist
  jmp ib_iota_parts_at__lvdone⸩

/-- `ib_iota_parts_at__plainlv:` (8 instructions). -/
def b1 : Program := ⸨prog|
ib_iota_parts_at__plainlv:
  movl 12(%r12), %eax
  leaq (%r13,%rax,8), %rax
  movq %rax, 64(%rsp)
  movl (%rax), %edi
  leaq (,%rdi,4), %rdi
  callq ib_alloc
  movq %rax, 56(%rsp)
  xorl %ebp, %ebp⸩

/-- `ib_iota_parts_at__plp:` (10 instructions). -/
def b2 : Program := ⸨prog|
ib_iota_parts_at__plp:
  movq 64(%rsp), %rax
  movl (%rax), %ecx
  cmpq %rcx, %rbp
  jae ib_iota_parts_at__plpdone
  movl 4(%rax,%rbp,4), %edi
  callq st_mk_lparam
  movq 56(%rsp), %rcx
  movl %eax, (%rcx,%rbp,4)
  addq $1, %rbp
  jmp ib_iota_parts_at__plp⸩

/-- `ib_iota_parts_at__plpdone:` (4 instructions). -/
def b3 : Program := ⸨prog|
ib_iota_parts_at__plpdone:
  movq 56(%rsp), %rdi
  movq 64(%rsp), %rax
  movl (%rax), %esi
  callq st_mk_llist⸩

/-- `ib_iota_parts_at__lvdone:` (22 instructions). -/
def b4 : Program := ⸨prog|
ib_iota_parts_at__lvdone:
  movl %eax, %eax
  movq %rax, 32(%rbx)
  movq 8(%rsp), %rcx
  movl 12(%rcx), %eax
  testl %eax, %eax
  je ib_iota_parts_at__bvars
  movq 16(%rsp), %rcx
  leaq (%rcx,%rax,8), %rax
  cmpb $1, (%rax)
  jne ib_iota_parts_at__bvars
  movl 4(%rax), %ecx
  leaq 7(,%rcx,4), %rcx
  andq $-8, %rcx
  leaq 8(%rax,%rcx), %rax
  movl (%rax), %ecx
  movq %rcx, 48(%rbx)
  addq $4, %rax
  movq %rax, 64(%rsp)
  leaq (,%rcx,4), %rdi
  callq ib_alloc
  movq %rax, 40(%rbx)
  xorl %ebp, %ebp⸩

/-- `ib_iota_parts_at__pcp:` (8 instructions). -/
def b4p : Program := ⸨prog|
ib_iota_parts_at__pcp:
  cmpq 48(%rbx), %rbp
  jae ib_iota_parts_at__parsdone
  movq 64(%rsp), %rcx
  movl (%rcx,%rbp,4), %edx
  movq 40(%rbx), %rcx
  movl %edx, (%rcx,%rbp,4)
  addq $1, %rbp
  jmp ib_iota_parts_at__pcp⸩

/-- `ib_iota_parts_at__bvars:` (4 instructions). -/
def b5 : Program := ⸨prog|
ib_iota_parts_at__bvars:
  movq 40(%rsp), %rax
  cmpq 24(%rsp), %rax
  jbe ib_iota_parts_at__nbv
  movq 24(%rsp), %rax⸩

/-- `ib_iota_parts_at__nbv:` (5 instructions). -/
def b6 : Program := ⸨prog|
ib_iota_parts_at__nbv:
  movq %rax, 48(%rbx)
  leaq (,%rax,4), %rdi
  callq ib_alloc
  movq %rax, 40(%rbx)
  xorl %ebp, %ebp⸩

/-- `ib_iota_parts_at__bv:` (10 instructions). -/
def b7 : Program := ⸨prog|
ib_iota_parts_at__bv:
  cmpq 48(%rbx), %rbp
  jae ib_iota_parts_at__parsdone
  movq 24(%rsp), %rdi
  subq %rbp, %rdi
  subq $1, %rdi
  callq st_mk_bvar
  movq 40(%rbx), %rcx
  movl %eax, (%rcx,%rbp,4)
  addq $1, %rbp
  jmp ib_iota_parts_at__bv⸩

/-- `ib_iota_parts_at__parsdone:` (9 instructions). -/
def b8 : Program := ⸨prog|
ib_iota_parts_at__parsdone:
  movl 12(%r12), %eax
  leaq (%r13,%rax,8), %rdi
  movl (%rdi), %edx
  addq $4, %rdi
  movl 32(%rbx), %eax
  movq 8(%r15,%rax,4), %rcx
  cmpq %rcx, %rdx
  jbe ib_iota_parts_at__nlp
  movq %rcx, %rdx⸩

/-- `ib_iota_parts_at__nlp:` (42 instructions). -/
def b9 : Program := ⸨prog|
ib_iota_parts_at__nlp:
  leaq 16(%r15,%rax,4), %rsi
  movl 16(%r12), %ecx
  callq inst_lparams
  movq 40(%rsp), %rdi
  movl %eax, %esi
  callq ib_strip_pis
  testq %rax, %rax
  je ib_iota_parts_at__none
  movq %rdx, 56(%rbx)
  movq 40(%rsp), %rcx
  movq %rcx, 64(%rbx)
  movl %eax, %edi
  movq 48(%rbx), %rdx
  movq 40(%rbx), %rsi
  leaq (%rsi,%rdx,4), %rsi
  xorl %ecx, %ecx
  callq inst_lift
  movq 48(%rsp), %rdi
  movl %eax, %esi
  callq ib_strip_pis
  testq %rax, %rax
  je ib_iota_parts_at__none
  movq %rdx, 0(%rbx)
  movq 48(%rsp), %rcx
  movq %rcx, 8(%rbx)
  movl %eax, %ebp
  movl %eax, %edi
  callq spine_len
  movq %rax, 56(%rsp)
  leaq (,%rax,4), %rdi
  callq ib_alloc
  movq %rax, 64(%rsp)
  movl %ebp, %edi
  movq %rax, %rsi
  movq 56(%rsp), %rdx
  callq spine_fill
  movq 64(%rsp), %rdx
  movq 56(%rsp), %rax
  subq 40(%rsp), %rax
  jae ib_iota_parts_at__drop
  xorl %eax, %eax
  jmp ib_iota_parts_at__dropdone⸩

/-- `ib_iota_parts_at__drop:` (2 instructions). -/
def b10 : Program := ⸨prog|
ib_iota_parts_at__drop:
  movq 40(%rsp), %rcx
  leaq (%rdx,%rcx,4), %rdx⸩

/-- `ib_iota_parts_at__dropdone:` (12 instructions). -/
def b11 : Program := ⸨prog|
ib_iota_parts_at__dropdone:
  movq %rdx, 16(%rbx)
  movq %rax, 24(%rbx)
  movq 48(%rbx), %rcx
  cmpq 40(%rsp), %rcx
  jne ib_iota_parts_at__none
  movq 32(%rsp), %rcx
  subq 24(%rsp), %rcx
  jb ib_iota_parts_at__none
  cmpq %rcx, %rax
  jne ib_iota_parts_at__none
  movq %rbx, %rax
  jmp ib_iota_parts_at__ret⸩

/-- `ib_iota_parts_at__none:` (3 instructions). -/
def b12 : Program := ⸨prog|
ib_iota_parts_at__none:
  movq 0(%rsp), %rax
  movq %rax, 944(%r14)
  xorl %eax, %eax⸩

/-- `ib_iota_parts_at__ret:` (6 instructions). -/
def b13 : Program := ⸨prog|
ib_iota_parts_at__ret:
  addq $72, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b4p ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_iota_parts_at := by rfl

end ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB
