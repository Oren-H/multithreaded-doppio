import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Lvl.Nf.Top

/-- `lvl_nf:` (78 instructions). -/
def b_entry : Program := ⸨prog|
lvl_nf:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $241096, %rsp
  movq %rsp, %rbp
  movq $0, (%rbp)
  movq $0, 8(%rbp)
  movq $0, 16(%rbp)
  movq $0, 24(%rbp)
  movq $0, 32(%rbp)
  movq $0, 40(%rbp)
  movq $0, 48(%rbp)
  movq $0, 56(%rbp)
  movq $0, 64(%rbp)
  movq $0, 72(%rbp)
  movq $0, 80(%rbp)
  movq $0, 88(%rbp)
  movq $0, 96(%rbp)
  movq $0, 104(%rbp)
  movq $0, 112(%rbp)
  movq $0, 120(%rbp)
  movq $0, 128(%rbp)
  movq $0, 136(%rbp)
  movq $0, 144(%rbp)
  movq $0, 152(%rbp)
  movq $0, 160(%rbp)
  movq $0, 168(%rbp)
  movq $0, 176(%rbp)
  movq $0, 184(%rbp)
  movq $0, 192(%rbp)
  movq $0, 200(%rbp)
  movq $0, 208(%rbp)
  movq $0, 216(%rbp)
  movq $0, 224(%rbp)
  movq $0, 232(%rbp)
  movq $0, 240(%rbp)
  movq $0, 248(%rbp)
  movq $0, 256(%rbp)
  movq $0, 264(%rbp)
  movq $0, 272(%rbp)
  movq $0, 280(%rbp)
  movl $1000, 288(%rbp)
  movl $1000, 292(%rbp)
  movl $0, 296(%rbp)
  movl %esi, 300(%rbp)
  leaq 241056(%rbp), %rax
  movq %rax, 304(%rbp)
  leaq 33096(%rbp), %r12
  movl $4194304, %r13d
  callq lvl_nf_go
  testq %rax, %rax
  je lvl_nf__none
  movq %rax, 312(%rbp)
  movq %rdx, 320(%rbp)
  movl 300(%rbp), %edi
  callq lvl_nf_go
  testq %rax, %rax
  je lvl_nf__none
  movq %rax, %rbx
  movq %rdx, %r12
  movq 312(%rbp), %rdi
  movq 320(%rbp), %rsi
  movq %rbx, %rdx
  movq %r12, %rcx
  callq lvl_nf_below
  testl %eax, %eax
  je lvl_nf__none
  movl %eax, 300(%rbp)
  movq %rbx, %rdi
  movq %r12, %rsi
  movq 312(%rbp), %rdx
  movq 320(%rbp), %rcx
  callq lvl_nf_below
  testl %eax, %eax
  je lvl_nf__none
  movl 300(%rbp), %ecx
  leal 1(%rcx,%rax,2), %eax⸩

/-- `lvl_nf__out:` (6 instructions). -/
def b_out : Program := ⸨prog|
lvl_nf__out:
  addq $241096, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `lvl_nf__none:` (2 instructions). -/
def b_none : Program := ⸨prog|
lvl_nf__none:
  xorl %eax, %eax
  jmp lvl_nf__out⸩

/-- `lvl_nf`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_out ++ b_none

end ConLecheX86.F2.Prove.Lvl.Nf.Top

namespace ConLecheX86.F2.Prove.Lvl.Nf.Go

/-- `lvl_nf_go:` (6 instructions). -/
def b_entry : Program := ⸨prog|
lvl_nf_go:
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $16, %eax
  jne lvl_nf_go__some
  movq %r12, %rax
  movq %r12, %rdx
  retq⸩

/-- `lvl_nf_go__some:` (4 instructions). -/
def b_some : Program := ⸨prog|
lvl_nf_go__some:
  callq lvl_nf_get
  testq %rax, %rax
  je lvl_nf_go__make
  retq⸩

/-- `lvl_nf_go__make:` (20 instructions). -/
def b_make : Program := ⸨prog|
lvl_nf_go__make:
  subl $1, 292(%rbp)
  jb lvl_nf_go__no
  pushq %rbx
  subq $64, %rsp
  movl %edi, %ebx
  movzbl 0(%r15,%rbx,4), %eax
  cmpl $18, %eax
  je lvl_nf_go__max
  cmpl $19, %eax
  je lvl_nf_go__imax
  cmpl $20, %eax
  je lvl_nf_go__param
  cmpl $17, %eax
  jne lvl_nf_go__fail
  movl 8(%r15,%rbx,4), %edi
  callq lvl_nf_go
  testq %rax, %rax
  je lvl_nf_go__fail
  movq %r12, %rcx
  movabsq $4294967296, %r9⸩

/-- `lvl_nf_go__s_copy:` (18 instructions). -/
def b_s_copy : Program := ⸨prog|
lvl_nf_go__s_copy:
  cmpq 304(%rbp), %rcx
  ja lvl_nf_go__fail
  cmpq %rdx, %rax
  je lvl_nf_go__s_one
  movq (%rax), %r8
  movq %r8, (%rcx)
  movq 8(%rax), %r8
  movq %r8, 8(%rcx)
  movq 16(%rax), %r8
  movq %r8, 16(%rcx)
  movq 24(%rax), %r8
  movq %r8, 24(%rcx)
  movq 32(%rax), %r8
  addq %r9, %r8
  movq %r8, 32(%rcx)
  addq $40, %rax
  addq $40, %rcx
  jmp lvl_nf_go__s_copy⸩

/-- `lvl_nf_go__s_one:` (14 instructions). -/
def b_s_one : Program := ⸨prog|
lvl_nf_go__s_one:
  movq $0, (%rcx)
  movq $0, 8(%rcx)
  movq $0, 16(%rcx)
  movq $0, 24(%rcx)
  movq %r9, 32(%rcx)
  movq %r12, %rdi
  movq %rcx, %rsi
  callq lvl_nf_ins
  testq %rax, %rax
  je lvl_nf_go__fail
  movq %rax, %rdx
  movq %r12, %rax
  movq %rdx, %r12
  jmp lvl_nf_go__keep⸩

/-- `lvl_nf_go__param:` (21 instructions). -/
def b_param : Program := ⸨prog|
lvl_nf_go__param:
  movl 296(%rbp), %ecx
  cmpl $256, %ecx
  jae lvl_nf_go__fail
  addl $1, 296(%rbp)
  movl %ecx, %eax
  shrl $6, %eax
  movl $1, %edx
  shlq %cl, %rdx
  cmpq 304(%rbp), %r12
  ja lvl_nf_go__fail
  movq $0, (%r12)
  movq $0, 8(%r12)
  movq $0, 16(%r12)
  movq $0, 24(%r12)
  movq %rdx, (%r12,%rax,8)
  addl $1, %ecx
  movq %rcx, 32(%r12)
  movq %r12, %rax
  leaq 40(%r12), %rdx
  movq %rdx, %r12
  jmp lvl_nf_go__keep⸩

/-- `lvl_nf_go__max:` (1 instruction). -/
def b_max : Program := ⸨prog|
lvl_nf_go__max:
  movl %ebx, (%rsp)⸩

/-- `lvl_nf_go__m_first:` (15 instructions). -/
def b_m_first : Program := ⸨prog|
lvl_nf_go__m_first:
  movl (%rsp), %edi
  callq lvl_nf_side
  movl %edx, (%rsp)
  movl %eax, %edi
  callq lvl_nf_go
  testq %rax, %rax
  je lvl_nf_go__fail
  movl (%rsp), %edi
  cmpb $18, 0(%r15,%rdi,4)
  je lvl_nf_go__m_first
  callq lvl_nf_go
  testq %rax, %rax
  je lvl_nf_go__fail
  movl %ebx, (%rsp)
  movq %r12, 8(%rsp)⸩

/-- `lvl_nf_go__m_second:` (34 instructions). -/
def b_m_second : Program := ⸨prog|
lvl_nf_go__m_second:
  movl (%rsp), %edi
  callq lvl_nf_side
  movl %edx, (%rsp)
  movl %eax, %edi
  callq lvl_nf_have
  testq %rax, %rax
  je lvl_nf_go__fail
  movq %r12, %rdi
  movq 8(%rsp), %rsi
  movq %rdx, %rcx
  movq %rax, %rdx
  leaq 0(%rbp), %r8
  callq lvl_nf_add
  testq %rax, %rax
  je lvl_nf_go__fail
  movq %rax, 8(%rsp)
  movl (%rsp), %edi
  cmpb $18, 0(%r15,%rdi,4)
  je lvl_nf_go__m_second
  callq lvl_nf_have
  testq %rax, %rax
  je lvl_nf_go__fail
  movq %r12, %rdi
  movq 8(%rsp), %rsi
  movq %rdx, %rcx
  movq %rax, %rdx
  leaq 0(%rbp), %r8
  callq lvl_nf_add
  testq %rax, %rax
  je lvl_nf_go__fail
  movq %rax, %rdx
  movq %r12, %rax
  movq %rdx, %r12
  jmp lvl_nf_go__keep⸩

/-- `lvl_nf_go__imax:` (21 instructions). -/
def b_imax : Program := ⸨prog|
lvl_nf_go__imax:
  movl 12(%r15,%rbx,4), %edi
  callq lvl_nf_go
  testq %rax, %rax
  je lvl_nf_go__fail
  movq %rax, (%rsp)
  movq %rdx, 8(%rsp)
  cmpq %rdx, %rax
  je lvl_nf_go__keep
  movl 8(%r15,%rbx,4), %edi
  callq lvl_nf_go
  testq %rax, %rax
  je lvl_nf_go__fail
  movq %rax, 16(%rsp)
  movq %rdx, 24(%rsp)
  cmpq %rdx, %rax
  je lvl_nf_go__i_right
  cmpq %rax, (%rsp)
  je lvl_nf_go__i_right
  movq %r12, 32(%rsp)
  movq (%rsp), %rax
  movq %rax, 40(%rsp)⸩

/-- `lvl_nf_go__i_cond:` (22 instructions). -/
def b_i_cond : Program := ⸨prog|
lvl_nf_go__i_cond:
  movq 32(%rsp), %rsi
  cmpq 304(%rbp), %rsi
  ja lvl_nf_go__fail
  movq 40(%rsp), %rax
  cmpq 8(%rsp), %rax
  je lvl_nf_go__i_conds
  movq (%rax), %r8
  movq %r8, (%rsi)
  movq 8(%rax), %r8
  movq %r8, 8(%rsi)
  movq 16(%rax), %r8
  movq %r8, 16(%rsi)
  movq 24(%rax), %r8
  movq %r8, 24(%rsi)
  movq $0, 32(%rsi)
  addq $40, 40(%rsp)
  movq %r12, %rdi
  callq lvl_nf_ins
  movq %rax, 32(%rsp)
  testq %rax, %rax
  jne lvl_nf_go__i_cond
  jmp lvl_nf_go__fail⸩

/-- `lvl_nf_go__i_conds:` (3 instructions). -/
def b_i_conds : Program := ⸨prog|
lvl_nf_go__i_conds:
  movq %rsi, 48(%rsp)
  movq (%rsp), %rax
  movq %rsi, %rcx⸩

/-- `lvl_nf_go__i_copy:` (17 instructions). -/
def b_i_copy : Program := ⸨prog|
lvl_nf_go__i_copy:
  cmpq 304(%rbp), %rcx
  ja lvl_nf_go__fail
  cmpq 8(%rsp), %rax
  je lvl_nf_go__i_copied
  movq (%rax), %r8
  movq %r8, (%rcx)
  movq 8(%rax), %r8
  movq %r8, 8(%rcx)
  movq 16(%rax), %r8
  movq %r8, 16(%rcx)
  movq 24(%rax), %r8
  movq %r8, 24(%rcx)
  movq 32(%rax), %r8
  movq %r8, 32(%rcx)
  addq $40, %rax
  addq $40, %rcx
  jmp lvl_nf_go__i_copy⸩

/-- `lvl_nf_go__i_copied:` (1 instruction). -/
def b_i_copied : Program := ⸨prog|
lvl_nf_go__i_copied:
  movq %rcx, 40(%rsp)⸩

/-- `lvl_nf_go__i_each:` (16 instructions). -/
def b_i_each : Program := ⸨prog|
lvl_nf_go__i_each:
  movq 48(%rsp), %rdi
  movq 40(%rsp), %rsi
  movq 16(%rsp), %rdx
  movq 24(%rsp), %rcx
  movq %r12, %r8
  callq lvl_nf_add
  testq %rax, %rax
  je lvl_nf_go__fail
  movq %rax, 40(%rsp)
  addq $40, %r12
  cmpq 32(%rsp), %r12
  jne lvl_nf_go__i_each
  movq %rax, %rdx
  movq 48(%rsp), %rax
  movq %rdx, %r12
  jmp lvl_nf_go__keep⸩

/-- `lvl_nf_go__i_right:` (2 instructions). -/
def b_i_right : Program := ⸨prog|
lvl_nf_go__i_right:
  movq (%rsp), %rax
  movq 8(%rsp), %rdx⸩

/-- `lvl_nf_go__keep:` (6 instructions). -/
def b_keep : Program := ⸨prog|
lvl_nf_go__keep:
  subl $1, 288(%rbp)
  jb lvl_nf_go__fail
  movabsq $11400714819323198485, %r10
  movq %rbx, %rcx
  imulq %r10, %rcx
  shrq $53, %rcx⸩

/-- `lvl_nf_go__k_probe:` (9 instructions). -/
def b_k_probe : Program := ⸨prog|
lvl_nf_go__k_probe:
  movl %ecx, %r8d
  shrl $6, %r8d
  movl $1, %r9d
  shlq %cl, %r9
  testq %r9, 32(%rbp,%r8,8)
  je lvl_nf_go__k_put
  addl $1, %ecx
  andl $2047, %ecx
  jmp lvl_nf_go__k_probe⸩

/-- `lvl_nf_go__k_put:` (14 instructions). -/
def b_k_put : Program := ⸨prog|
lvl_nf_go__k_put:
  orq %r9, 32(%rbp,%r8,8)
  shll $4, %ecx
  leaq 328(%rbp,%rcx), %rcx
  movl %ebx, (%rcx)
  movq %rax, %r8
  subq %rbp, %r8
  movl %r8d, 8(%rcx)
  movq %rdx, %r8
  subq %rbp, %r8
  movl %r8d, 12(%rcx)
  addl $1, 292(%rbp)
  addq $64, %rsp
  popq %rbx
  retq⸩

/-- `lvl_nf_go__fail:` (2 instructions). -/
def b_fail : Program := ⸨prog|
lvl_nf_go__fail:
  addq $64, %rsp
  popq %rbx⸩

/-- `lvl_nf_go__no:` (2 instructions). -/
def b_no : Program := ⸨prog|
lvl_nf_go__no:
  xorl %eax, %eax
  retq⸩

/-- `lvl_nf_go`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_some ++ b_make ++ b_s_copy ++ b_s_one ++ b_param ++ b_max ++ b_m_first ++ b_m_second ++ b_imax ++ b_i_cond ++ b_i_conds ++
    b_i_copy ++ b_i_copied ++ b_i_each ++ b_i_right ++ b_keep ++ b_k_probe ++ b_k_put ++ b_fail ++ b_no

end ConLecheX86.F2.Prove.Lvl.Nf.Go

namespace ConLecheX86.F2.Prove.Lvl.Nf.Side

/-- `lvl_nf_side:` (9 instructions). -/
def b_entry : Program := ⸨prog|
lvl_nf_side:
  movl 8(%r15,%rdi,4), %eax
  movl 12(%r15,%rdi,4), %edx
  cmpb $18, 0(%r15,%rdx,4)
  je lvl_nf_side__ret
  cmpb $18, 0(%r15,%rax,4)
  jne lvl_nf_side__ret
  movl %eax, %ecx
  movl %edx, %eax
  movl %ecx, %edx⸩

/-- `lvl_nf_side__ret:` (1 instruction). -/
def b_ret : Program := ⸨prog|
lvl_nf_side__ret:
  retq⸩

/-- `lvl_nf_side`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_ret

end ConLecheX86.F2.Prove.Lvl.Nf.Side

namespace ConLecheX86.F2.Prove.Lvl.Nf.Have

/-- `lvl_nf_have:` (5 instructions). -/
def b_entry : Program := ⸨prog|
lvl_nf_have:
  cmpb $16, 0(%r15,%rdi,4)
  jne lvl_nf_get
  movq %r12, %rax
  movq %r12, %rdx
  retq⸩

/-- `lvl_nf_have`: its blocks in the order of the file. -/
def code : Program := b_entry

end ConLecheX86.F2.Prove.Lvl.Nf.Have

namespace ConLecheX86.F2.Prove.Lvl.Nf.Get

/-- `lvl_nf_get:` (4 instructions). -/
def b_entry : Program := ⸨prog|
lvl_nf_get:
  movabsq $11400714819323198485, %r10
  movq %rdi, %rcx
  imulq %r10, %rcx
  shrq $53, %rcx⸩

/-- `lvl_nf_get__probe:` (14 instructions). -/
def b_probe : Program := ⸨prog|
lvl_nf_get__probe:
  movl %ecx, %eax
  shrl $6, %eax
  movl $1, %edx
  shlq %cl, %rdx
  testq %rdx, 32(%rbp,%rax,8)
  je lvl_nf_get__miss
  movl %ecx, %eax
  shll $4, %eax
  leaq 328(%rbp,%rax), %rax
  cmpl %edi, (%rax)
  je lvl_nf_get__hit
  addl $1, %ecx
  andl $2047, %ecx
  jmp lvl_nf_get__probe⸩

/-- `lvl_nf_get__hit:` (5 instructions). -/
def b_hit : Program := ⸨prog|
lvl_nf_get__hit:
  movl 12(%rax), %edx
  addq %rbp, %rdx
  movl 8(%rax), %eax
  addq %rbp, %rax
  retq⸩

/-- `lvl_nf_get__miss:` (2 instructions). -/
def b_miss : Program := ⸨prog|
lvl_nf_get__miss:
  xorl %eax, %eax
  retq⸩

/-- `lvl_nf_get`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_probe ++ b_hit ++ b_miss

end ConLecheX86.F2.Prove.Lvl.Nf.Get

namespace ConLecheX86.F2.Prove.Lvl.Nf.Add

/-- `lvl_nf_add:` (7 instructions). -/
def b_entry : Program := ⸨prog|
lvl_nf_add:
  pushq %rbx
  subq $32, %rsp
  movq %rdi, (%rsp)
  movq %rdx, 8(%rsp)
  movq %rcx, 16(%rsp)
  movq %r8, %rbx
  movq %rsi, %rax⸩

/-- `lvl_nf_add__next:` (25 instructions). -/
def b_next : Program := ⸨prog|
lvl_nf_add__next:
  cmpq 304(%rbp), %rax
  ja lvl_nf_add__no
  movq 8(%rsp), %rdx
  cmpq 16(%rsp), %rdx
  je lvl_nf_add__out
  addq $40, 8(%rsp)
  movq %rax, %rsi
  movq (%rdx), %r8
  orq (%rbx), %r8
  movq %r8, (%rsi)
  movq 8(%rdx), %r8
  orq 8(%rbx), %r8
  movq %r8, 8(%rsi)
  movq 16(%rdx), %r8
  orq 16(%rbx), %r8
  movq %r8, 16(%rsi)
  movq 24(%rdx), %r8
  orq 24(%rbx), %r8
  movq %r8, 24(%rsi)
  movq 32(%rdx), %r8
  movq %r8, 32(%rsi)
  movq (%rsp), %rdi
  callq lvl_nf_ins
  testq %rax, %rax
  jne lvl_nf_add__next⸩

/-- `lvl_nf_add__no:` (1 instruction). -/
def b_no : Program := ⸨prog|
lvl_nf_add__no:
  xorl %eax, %eax⸩

/-- `lvl_nf_add__out:` (3 instructions). -/
def b_out : Program := ⸨prog|
lvl_nf_add__out:
  addq $32, %rsp
  popq %rbx
  retq⸩

/-- `lvl_nf_add`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_next ++ b_no ++ b_out

end ConLecheX86.F2.Prove.Lvl.Nf.Add

namespace ConLecheX86.F2.Prove.Lvl.Nf.Ins

/-- `lvl_nf_ins:` (11 instructions). -/
def b_entry : Program := ⸨prog|
lvl_nf_ins:
  pushq %rbx
  movq (%rsi), %r8
  notq %r8
  movq 8(%rsi), %r9
  notq %r9
  movq 16(%rsi), %r10
  notq %r10
  movq 24(%rsi), %r11
  notq %r11
  movl 32(%rsi), %ebx
  movq %rdi, %rax⸩

/-- `lvl_nf_ins__one:` (18 instructions). -/
def b_one : Program := ⸨prog|
lvl_nf_ins__one:
  cmpq %rsi, %rax
  je lvl_nf_ins__two
  subq $1, %r13
  jb lvl_nf_ins__no
  testq %r8, (%rax)
  jne lvl_nf_ins__one_n
  testq %r9, 8(%rax)
  jne lvl_nf_ins__one_n
  testq %r10, 16(%rax)
  jne lvl_nf_ins__one_n
  testq %r11, 24(%rax)
  jne lvl_nf_ins__one_n
  movl 36(%rsi), %edx
  cmpl %ebx, 32(%rax)
  je lvl_nf_ins__one_k
  testl %ebx, %ebx
  jne lvl_nf_ins__one_n
  subl $1, %edx⸩

/-- `lvl_nf_ins__one_k:` (2 instructions). -/
def b_one_k : Program := ⸨prog|
lvl_nf_ins__one_k:
  cmpl 36(%rax), %edx
  jbe lvl_nf_ins__drop⸩

/-- `lvl_nf_ins__one_n:` (2 instructions). -/
def b_one_n : Program := ⸨prog|
lvl_nf_ins__one_n:
  addq $40, %rax
  jmp lvl_nf_ins__one⸩

/-- `lvl_nf_ins__drop:` (3 instructions). -/
def b_drop : Program := ⸨prog|
lvl_nf_ins__drop:
  movq %rsi, %rax
  popq %rbx
  retq⸩

/-- `lvl_nf_ins__two:` (6 instructions). -/
def b_two : Program := ⸨prog|
lvl_nf_ins__two:
  movq (%rsi), %r8
  movq 8(%rsi), %r9
  movq 16(%rsi), %r10
  movq 24(%rsi), %r11
  movq %rdi, %rax
  movq %rdi, %rcx⸩

/-- `lvl_nf_ins__old:` (26 instructions). -/
def b_old : Program := ⸨prog|
lvl_nf_ins__old:
  cmpq %rsi, %rax
  je lvl_nf_ins__last
  subq $1, %r13
  jb lvl_nf_ins__no
  movq (%rax), %rdx
  notq %rdx
  testq %r8, %rdx
  jne lvl_nf_ins__stay
  movq 8(%rax), %rdx
  notq %rdx
  testq %r9, %rdx
  jne lvl_nf_ins__stay
  movq 16(%rax), %rdx
  notq %rdx
  testq %r10, %rdx
  jne lvl_nf_ins__stay
  movq 24(%rax), %rdx
  notq %rdx
  testq %r11, %rdx
  jne lvl_nf_ins__stay
  movl 36(%rax), %edx
  cmpl %ebx, 32(%rax)
  je lvl_nf_ins__old_k
  cmpl $0, 32(%rax)
  jne lvl_nf_ins__stay
  subl $1, %edx⸩

/-- `lvl_nf_ins__old_k:` (2 instructions). -/
def b_old_k : Program := ⸨prog|
lvl_nf_ins__old_k:
  cmpl 36(%rsi), %edx
  jbe lvl_nf_ins__gone⸩

/-- `lvl_nf_ins__stay:` (12 instructions). -/
def b_stay : Program := ⸨prog|
lvl_nf_ins__stay:
  cmpq %rcx, %rax
  je lvl_nf_ins__same
  movq (%rax), %rdx
  movq %rdx, (%rcx)
  movq 8(%rax), %rdx
  movq %rdx, 8(%rcx)
  movq 16(%rax), %rdx
  movq %rdx, 16(%rcx)
  movq 24(%rax), %rdx
  movq %rdx, 24(%rcx)
  movq 32(%rax), %rdx
  movq %rdx, 32(%rcx)⸩

/-- `lvl_nf_ins__same:` (1 instruction). -/
def b_same : Program := ⸨prog|
lvl_nf_ins__same:
  addq $40, %rcx⸩

/-- `lvl_nf_ins__gone:` (2 instructions). -/
def b_gone : Program := ⸨prog|
lvl_nf_ins__gone:
  addq $40, %rax
  jmp lvl_nf_ins__old⸩

/-- `lvl_nf_ins__last:` (12 instructions). -/
def b_last : Program := ⸨prog|
lvl_nf_ins__last:
  cmpq %rcx, %rsi
  je lvl_nf_ins__in
  movq (%rsi), %rdx
  movq %rdx, (%rcx)
  movq 8(%rsi), %rdx
  movq %rdx, 8(%rcx)
  movq 16(%rsi), %rdx
  movq %rdx, 16(%rcx)
  movq 24(%rsi), %rdx
  movq %rdx, 24(%rcx)
  movq 32(%rsi), %rdx
  movq %rdx, 32(%rcx)⸩

/-- `lvl_nf_ins__in:` (3 instructions). -/
def b_in : Program := ⸨prog|
lvl_nf_ins__in:
  leaq 40(%rcx), %rax
  popq %rbx
  retq⸩

/-- `lvl_nf_ins__no:` (3 instructions). -/
def b_no : Program := ⸨prog|
lvl_nf_ins__no:
  xorl %eax, %eax
  popq %rbx
  retq⸩

/-- `lvl_nf_ins`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_one ++ b_one_k ++ b_one_n ++ b_drop ++ b_two ++ b_old ++ b_old_k ++ b_stay ++ b_same ++ b_gone ++ b_last ++
    b_in ++ b_no

end ConLecheX86.F2.Prove.Lvl.Nf.Ins

namespace ConLecheX86.F2.Prove.Lvl.Nf.Below

/-- `lvl_nf_below:` (1 instruction). -/
def b_entry : Program := ⸨prog|
lvl_nf_below:
  pushq %rbx⸩

/-- `lvl_nf_below__p:` (11 instructions). -/
def b_p : Program := ⸨prog|
lvl_nf_below__p:
  cmpq %rsi, %rdi
  je lvl_nf_below__yes
  movq (%rdi), %r8
  notq %r8
  movq 8(%rdi), %r9
  notq %r9
  movq 16(%rdi), %r10
  notq %r10
  movq 24(%rdi), %r11
  notq %r11
  movq %rdx, %rax⸩

/-- `lvl_nf_below__q:` (22 instructions). -/
def b_q : Program := ⸨prog|
lvl_nf_below__q:
  cmpq %rcx, %rax
  je lvl_nf_below__no
  subq $1, %r13
  jb lvl_nf_below__out_of
  testq %r8, (%rax)
  jne lvl_nf_below__n
  testq %r9, 8(%rax)
  jne lvl_nf_below__n
  testq %r10, 16(%rax)
  jne lvl_nf_below__n
  testq %r11, 24(%rax)
  jne lvl_nf_below__n
  movl 32(%rdi), %ebx
  cmpl %ebx, 32(%rax)
  je lvl_nf_below__k
  testl %ebx, %ebx
  jne lvl_nf_below__n
  movl 36(%rdi), %ebx
  subl $1, %ebx
  cmpl 36(%rax), %ebx
  jbe lvl_nf_below__found
  jmp lvl_nf_below__n⸩

/-- `lvl_nf_below__k:` (3 instructions). -/
def b_k : Program := ⸨prog|
lvl_nf_below__k:
  movl 36(%rdi), %ebx
  cmpl 36(%rax), %ebx
  jbe lvl_nf_below__found⸩

/-- `lvl_nf_below__n:` (2 instructions). -/
def b_n : Program := ⸨prog|
lvl_nf_below__n:
  addq $40, %rax
  jmp lvl_nf_below__q⸩

/-- `lvl_nf_below__found:` (2 instructions). -/
def b_found : Program := ⸨prog|
lvl_nf_below__found:
  addq $40, %rdi
  jmp lvl_nf_below__p⸩

/-- `lvl_nf_below__yes:` (3 instructions). -/
def b_yes : Program := ⸨prog|
lvl_nf_below__yes:
  movl $2, %eax
  popq %rbx
  retq⸩

/-- `lvl_nf_below__no:` (3 instructions). -/
def b_no : Program := ⸨prog|
lvl_nf_below__no:
  movl $1, %eax
  popq %rbx
  retq⸩

/-- `lvl_nf_below__out_of:` (3 instructions). -/
def b_out_of : Program := ⸨prog|
lvl_nf_below__out_of:
  xorl %eax, %eax
  popq %rbx
  retq⸩

/-- `lvl_nf_below`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_p ++ b_q ++ b_k ++ b_n ++ b_found ++ b_yes ++ b_no ++ b_out_of

end ConLecheX86.F2.Prove.Lvl.Nf.Below
