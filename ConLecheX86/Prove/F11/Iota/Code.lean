import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Iota.LvlEq

end ConLecheX86.Prove.F11.Iota.LvlEq

namespace ConLecheX86.Prove.F11.Iota.AnnEq

end ConLecheX86.Prove.F11.Iota.AnnEq

namespace ConLecheX86.Prove.F11.Iota.AnnIdent

end ConLecheX86.Prove.F11.Iota.AnnIdent

namespace ConLecheX86.Prove.F11.Iota.IotaPartsRel

/-- `ib_iota_parts_rel:` (54 instructions). -/
def b0 : Program := ⸨prog|
ib_iota_parts_rel:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdx, %rbx
  movq %rcx, %rbp
  movq %rdi, %r12
  movq %rsi, %r13
  movq %r8, 0(%rsp)
  movq 16(%rbx), %rdi
  movq 24(%rbx), %rsi
  movq 16(%rbp), %rdx
  movq 24(%rbp), %rcx
  callq lps_eq
  testl %eax, %eax
  je ib_iota_parts_rel__no
  movl 32(%rbx), %eax
  cmpl 32(%rbp), %eax
  jne ib_iota_parts_rel__no
  movq 40(%rbx), %rdi
  movq 48(%rbx), %rsi
  movq 40(%rbp), %rdx
  movq 48(%rbp), %rcx
  callq lps_eq
  testl %eax, %eax
  je ib_iota_parts_rel__no
  movq 0(%rbx), %rdi
  movq 8(%rbx), %rsi
  movq 0(%rbp), %rdx
  movq 8(%rbp), %rcx
  callq ib_list_lvl_eq
  testl %eax, %eax
  jne ib_iota_parts_rel__yes
  cmpl $0, 12(%r13)
  jne ib_iota_parts_rel__no
  movq 0(%rsp), %rdi
  movl 16(%r12), %esi
  callq ib_strip_pis
  testq %rax, %rax
  je ib_iota_parts_rel__no
  movq %rdx, %rdi
  movq 0(%rsp), %rsi
  movq 56(%rbp), %rdx
  movq 64(%rbp), %rcx
  callq ib_list_ann_eq
  testl %eax, %eax
  je ib_iota_parts_rel__no
  movq 0(%rbx), %rdi
  movq 8(%rbx), %rsi
  movq 0(%rbp), %rdx
  movq 8(%rbp), %rcx
  callq ib_list_ann_eq
  jmp ib_iota_parts_rel__ret⸩

/-- `ib_iota_parts_rel__yes:` (2 instructions). -/
def b1 : Program := ⸨prog|
ib_iota_parts_rel__yes:
  movl $1, %eax
  jmp ib_iota_parts_rel__ret⸩

/-- `ib_iota_parts_rel__no:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_iota_parts_rel__no:
  xorl %eax, %eax⸩

/-- `ib_iota_parts_rel__ret:` (6 instructions). -/
def b3 : Program := ⸨prog|
ib_iota_parts_rel__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

end ConLecheX86.Prove.F11.Iota.IotaPartsRel

namespace ConLecheX86.Prove.F11.Iota.ListLvlEq

/-- `ib_list_lvl_eq:` (11 instructions). -/
def b0 : Program := ⸨prog|
ib_list_lvl_eq:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rdx, %rbp
  movq $0, 0(%rsp)
  cmpq %rcx, %rsi
  jne ib_list_lvl_eq__min
  movq $1, 0(%rsp)⸩

/-- `ib_list_lvl_eq__min:` (4 instructions). -/
def b1 : Program := ⸨prog|
ib_list_lvl_eq__min:
  movq %rsi, %r12
  cmpq %rcx, %r12
  jbe ib_list_lvl_eq__go
  movq %rcx, %r12⸩

/-- `ib_list_lvl_eq__go:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_list_lvl_eq__go:
  xorl %r13d, %r13d⸩

/-- `ib_list_lvl_eq__loop:` (9 instructions). -/
def b3 : Program := ⸨prog|
ib_list_lvl_eq__loop:
  cmpq %r12, %r13
  jae ib_list_lvl_eq__end
  movl (%rbx,%r13,4), %edi
  movl (%rbp,%r13,4), %esi
  callq ib_lvl_eq
  testl %eax, %eax
  je ib_list_lvl_eq__ret
  addq $1, %r13
  jmp ib_list_lvl_eq__loop⸩

/-- `ib_list_lvl_eq__end:` (1 instructions). -/
def b4 : Program := ⸨prog|
ib_list_lvl_eq__end:
  movq 0(%rsp), %rax⸩

/-- `ib_list_lvl_eq__ret:` (6 instructions). -/
def b5 : Program := ⸨prog|
ib_list_lvl_eq__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

end ConLecheX86.Prove.F11.Iota.ListLvlEq

namespace ConLecheX86.Prove.F11.Iota.ListAnnEq

/-- `ib_list_ann_eq:` (11 instructions). -/
def b0 : Program := ⸨prog|
ib_list_ann_eq:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rdx, %rbp
  movq $0, 0(%rsp)
  cmpq %rcx, %rsi
  jne ib_list_ann_eq__min
  movq $1, 0(%rsp)⸩

/-- `ib_list_ann_eq__min:` (4 instructions). -/
def b1 : Program := ⸨prog|
ib_list_ann_eq__min:
  movq %rsi, %r12
  cmpq %rcx, %r12
  jbe ib_list_ann_eq__go
  movq %rcx, %r12⸩

/-- `ib_list_ann_eq__go:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_list_ann_eq__go:
  xorl %r13d, %r13d⸩

/-- `ib_list_ann_eq__loop:` (9 instructions). -/
def b3 : Program := ⸨prog|
ib_list_ann_eq__loop:
  cmpq %r12, %r13
  jae ib_list_ann_eq__end
  movl (%rbx,%r13,4), %edi
  movl (%rbp,%r13,4), %esi
  callq ib_ann_eq
  testl %eax, %eax
  je ib_list_ann_eq__ret
  addq $1, %r13
  jmp ib_list_ann_eq__loop⸩

/-- `ib_list_ann_eq__end:` (1 instructions). -/
def b4 : Program := ⸨prog|
ib_list_ann_eq__end:
  movq 0(%rsp), %rax⸩

/-- `ib_list_ann_eq__ret:` (6 instructions). -/
def b5 : Program := ⸨prog|
ib_list_ann_eq__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

end ConLecheX86.Prove.F11.Iota.ListAnnEq

namespace ConLecheX86.Prove.F11.Iota.MinorsFrom

end ConLecheX86.Prove.F11.Iota.MinorsFrom

namespace ConLecheX86.Prove.F11.Iota.IotaRecOf

end ConLecheX86.Prove.F11.Iota.IotaRecOf

namespace ConLecheX86.Prove.F11.Iota.PiTele

end ConLecheX86.Prove.F11.Iota.PiTele

namespace ConLecheX86.Prove.F11.Iota.IotaPartsOf

end ConLecheX86.Prove.F11.Iota.IotaPartsOf

namespace ConLecheX86.Prove.F11.Iota.IotaPartsAt

end ConLecheX86.Prove.F11.Iota.IotaPartsAt

namespace ConLecheX86.Prove.F11.Iota.RuleReads

/-- `ib_rule_reads:` (23 instructions). -/
def b0 : Program := ⸨prog|
ib_rule_reads:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  testq %r12, %r12
  je ib_rule_reads__no
  movl 36(%rbx), %eax
  leaq (%rbp,%rax,8), %r13
  movq %rcx, %rax
  shlq $4, %rax
  addq %rax, %r13
  movq %r12, %rdi
  movl 28(%rbx), %esi
  movl 24(%rbx), %edx
  subq %rsi, %rdx
  jae ib_rule_reads__nidx
  xorl %edx, %edx⸩

/-- `ib_rule_reads__nidx:` (28 instructions). -/
def b1 : Program := ⸨prog|
ib_rule_reads__nidx:
  movl 4(%r13), %r8d
  callq ib_iota_parts_of
  testq %rax, %rax
  je ib_rule_reads__no
  movq %rax, 8(%rsp)
  movl 0(%r13), %edi
  callq env_find
  testq %rax, %rax
  je ib_rule_reads__no
  cmpb $5, 0(%rax)
  jne ib_rule_reads__no
  movq %rax, 16(%rsp)
  movq %rax, %rdi
  movq %rdx, %rsi
  movq %rbx, %rdx
  movq %r13, %rcx
  movq %rbp, %r8
  callq ib_iota_parts_at
  testq %rax, %rax
  je ib_rule_reads__no
  movq %rbx, %rdi
  movq %r13, %rsi
  movq 8(%rsp), %rdx
  movq %rax, %rcx
  movq 16(%rsp), %rax
  movl 24(%rax), %r8d
  callq ib_iota_parts_rel
  jmp ib_rule_reads__ret⸩

/-- `ib_rule_reads__no:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_rule_reads__no:
  xorl %eax, %eax⸩

/-- `ib_rule_reads__ret:` (8 instructions). -/
def b3 : Program := ⸨prog|
ib_rule_reads__ret:
  movq 0(%rsp), %rcx
  movq %rcx, 944(%r14)
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

end ConLecheX86.Prove.F11.Iota.RuleReads

namespace ConLecheX86.Prove.F11.Iota.BlockReads

/-- `ib_block_reads:` (9 instructions). -/
def b0 : Program := ⸨prog|
ib_block_reads:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rdi, %rbx
  leaq (%rdi,%rsi), %rbp⸩

/-- `ib_block_reads__loop:` (14 instructions). -/
def b1 : Program := ⸨prog|
ib_block_reads__loop:
  cmpq %rbp, %rbx
  jae ib_block_reads__yes
  movq 1400(%r14), %rax
  movq %rbx, %rcx
  shlq $4, %rcx
  movl 12(%rax,%rcx), %eax
  movq 1392(%r14), %rcx
  leaq (%rcx,%rax,8), %r12
  cmpb $6, 0(%r12)
  jne ib_block_reads__next
  movq %r12, %rdi
  callq ib_iota_rec_of
  movq %rax, 8(%rsp)
  xorl %r13d, %r13d⸩

/-- `ib_block_reads__rules:` (12 instructions). -/
def b2 : Program := ⸨prog|
ib_block_reads__rules:
  movl 32(%r12), %eax
  cmpq %rax, %r13
  jae ib_block_reads__recdone
  movq %r12, %rdi
  movq 1392(%r14), %rsi
  movq 8(%rsp), %rdx
  movq %r13, %rcx
  callq ib_rule_reads
  testl %eax, %eax
  je ib_block_reads__ret
  addq $1, %r13
  jmp ib_block_reads__rules⸩

/-- `ib_block_reads__recdone:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_block_reads__recdone:
  movq 0(%rsp), %rax
  movq %rax, 944(%r14)⸩

/-- `ib_block_reads__next:` (2 instructions). -/
def b4 : Program := ⸨prog|
ib_block_reads__next:
  addq $1, %rbx
  jmp ib_block_reads__loop⸩

/-- `ib_block_reads__yes:` (1 instructions). -/
def b5 : Program := ⸨prog|
ib_block_reads__yes:
  movl $1, %eax⸩

/-- `ib_block_reads__ret:` (8 instructions). -/
def b6 : Program := ⸨prog|
ib_block_reads__ret:
  movq 0(%rsp), %rcx
  movq %rcx, 944(%r14)
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

end ConLecheX86.Prove.F11.Iota.BlockReads
