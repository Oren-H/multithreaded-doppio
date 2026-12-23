import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Blk.RbCode
open_if_ns ConLecheX86.Prove.F11.Blk.RbCode ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-- block 0: ib_read_block: (19 lines) -/
def rb0 : Program := ⸨prog|
ib_read_block:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rsi, 8(%rsp)
  movq 1112(%r14), %rax
  leaq (%rax,%rdi,8), %r12
  movq %r12, 0(%rsp)
  movq (%r12), %r13
  testw %r13w, %r13w
  je cl_reject
  movq %r13, %rax
  shrq $32, %rax
  testw %ax, %ax
  je cl_reject
  movl $72, %edi
  callq ib_alloc⸩

/-- block 1: movq %rax, %rbx (14 lines) -/
def rb1 : Program := ⸨prog|
  movq %rax, %rbx
  movzwl %r13w, %eax
  movl %eax, 0(%rbx)
  movq %r13, %rax
  shrq $32, %rax
  movzwl %ax, %eax
  movl %eax, 8(%rbx)
  movq 8(%rsp), %rax
  movl %eax, 12(%rbx)
  movl $0, 4(%rbx)
  movq %r12, 40(%rbx)
  movl 0(%rbx), %eax
  imulq $40, %rax, %rdi
  callq ib_alloc⸩

/-- block 2: movq %rax, 48(%rbx) (6 lines) -/
def rb2 : Program := ⸨prog|
  movq %rax, 48(%rbx)
  movq %r13, %rax
  shrq $16, %rax
  movzwl %ax, %eax
  imulq $24, %rax, %rdi
  callq ib_alloc⸩

/-- block 3: movq %rax, 56(%rbx) (4 lines) -/
def rb3 : Program := ⸨prog|
  movq %rax, 56(%rbx)
  movl 8(%rbx), %eax
  imulq $48, %rax, %rdi
  callq ib_alloc⸩

/-- block 4: movq %rax, 64(%rbx) (4 lines) -/
def rb4 : Program := ⸨prog|
  movq %rax, 64(%rbx)
  movl 0(%rbx), %eax
  leaq (,%rax,4), %rdi
  callq ib_alloc⸩

/-- block 5: movq %rax, 16(%rsp) (9 lines) -/
def rb5 : Program := ⸨prog|
  movq %rax, 16(%rsp)
  movq 0(%rsp), %rsi
  addq $8, %rsi
  movq 48(%rbx), %rdi
  movq 16(%rsp), %r8
  movl 0(%rbx), %r9d
  xorl %ecx, %ecx
  movl $256, %r10d
  movq 1112(%r14), %r11⸩

/-- block 6: ib_read_block__ms: (20 lines) -/
def rb6 : Program := ⸨prog|
ib_read_block__ms:
  cmpq %r9, %rcx
  jae ib_read_block__ms_end
  movl 8(%rsi), %eax
  movl %eax, 0(%rdi)
  movl %eax, (%r8,%rcx,4)
  movl 16(%rsi), %eax
  movl %eax, 4(%rdi)
  movl %eax, 8(%rdi)
  movl 12(%rsi), %eax
  leaq (%r11,%rax,8), %rax
  movq %rax, 24(%rdi)
  movl 0(%rsi), %eax
  andl $16128, %eax
  movq %rax, 32(%rdi)
  andl %eax, %r10d
  addq $32, %rsi
  addq $40, %rdi
  addq $1, %rcx
  jmp ib_read_block__ms⸩

/-- block 7: ib_read_block__ms_end: (15 lines) -/
def rb7 : Program := ⸨prog|
ib_read_block__ms_end:
  movq %r10, 24(%rsp)
  movq 48(%rbx), %rax
  movq 24(%rax), %rax
  movq %rax, 32(%rbx)
  movq %r13, %rax
  shrq $16, %rax
  movzwl %ax, %eax
  movzwl %r13w, %ecx
  addq %rcx, %rax
  imulq $32, %rax, %rax
  movq 0(%rsp), %r12
  leaq 8(%r12,%rax), %r12
  movq 64(%rbx), %r13
  movl 8(%rbx), %ebp⸩

/-- block 8: ib_read_block__rs: (27 lines) -/
def rb8 : Program := ⸨prog|
ib_read_block__rs:
  testl %ebp, %ebp
  je ib_read_block__rs_end
  movl 8(%r12), %eax
  movl %eax, 0(%r13)
  movl 16(%r12), %ecx
  movl %ecx, 4(%r13)
  movl 24(%r12), %edx
  movl %edx, 8(%r13)
  movl 28(%r12), %eax
  movl %eax, 12(%r13)
  movl 20(%r12), %eax
  movl %eax, 20(%r13)
  movl 12(%r12), %eax
  movq 1112(%r14), %rsi
  leaq (%rsi,%rax,8), %rax
  movq %rax, 24(%r13)
  movq %r12, %rax
  addq $32, %rax
  movq %rax, 32(%r13)
  xorl %eax, %eax
  testl $256, 0(%r12)
  setne %al
  movq %rax, 40(%r13)
  movq 16(%rsp), %rdi
  movl 0(%rbx), %esi
  callq ib_rec_target⸩

/-- block 9: movl %eax, 16(%r13) (8 lines) -/
def rb9 : Program := ⸨prog|
  movl %eax, 16(%r13)
  movl 20(%r13), %eax
  imulq $16, %rax, %rax
  addq %rax, %r12
  addq $32, %r12
  addq $48, %r13
  subl $1, %ebp
  jmp ib_read_block__rs⸩

/-- block 10: ib_read_block__rs_end: (3 lines) -/
def rb10 : Program := ⸨prog|
ib_read_block__rs_end:
  movq %rbx, %rdi
  callq ib_member_counts⸩

/-- block 11: movq 48(%rbx), %r12 (2 lines) -/
def rb11 : Program := ⸨prog|
  movq 48(%rbx), %r12
  movl 0(%rbx), %ebp⸩

/-- block 12: ib_read_block__tl: (10 lines) -/
def rb12 : Program := ⸨prog|
ib_read_block__tl:
  testl %ebp, %ebp
  je ib_read_block__tl_end
  movq 32(%rbx), %rdi
  movl (%rdi), %esi
  addq $4, %rdi
  movq 24(%r12), %rdx
  movl (%rdx), %ecx
  addq $4, %rdx
  callq lps_eq⸩

/-- block 13: testl %eax, %eax (5 lines) -/
def rb13 : Program := ⸨prog|
  testl %eax, %eax
  je cl_reject
  addq $40, %r12
  subl $1, %ebp
  jmp ib_read_block__tl⸩

/-- block 14: ib_read_block__tl_end: (10 lines) -/
def rb14 : Program := ⸨prog|
ib_read_block__tl_end:
  movl 0(%rbx), %eax
  imulq $32, %rax, %rax
  movq 0(%rsp), %r12
  leaq 8(%r12,%rax), %r12
  movq %r12, %r13
  movq 0(%rsp), %rax
  movq (%rax), %rax
  shrq $16, %rax
  movzwl %ax, %ebp⸩

/-- block 15: ib_read_block__cp: (9 lines) -/
def rb15 : Program := ⸨prog|
ib_read_block__cp:
  testl %ebp, %ebp
  je ib_read_block__cp_end
  movl 24(%r12), %eax
  cmpq 8(%rsp), %rax
  jne cl_reject
  addq $32, %r12
  subl $1, %ebp
  jmp ib_read_block__cp⸩

/-- block 16: ib_read_block__cp_end: (6 lines) -/
def rb16 : Program := ⸨prog|
ib_read_block__cp_end:
  movq %r13, %r12
  movq 0(%rsp), %rax
  movq (%rax), %rax
  shrq $16, %rax
  movzwl %ax, %ebp⸩

/-- block 17: ib_read_block__cl: (12 lines) -/
def rb17 : Program := ⸨prog|
ib_read_block__cl:
  testl %ebp, %ebp
  je ib_read_block__cl_end
  movq 32(%rbx), %rdi
  movl (%rdi), %esi
  addq $4, %rdi
  movl 12(%r12), %eax
  movq 1112(%r14), %rdx
  leaq (%rdx,%rax,8), %rdx
  movl (%rdx), %ecx
  addq $4, %rdx
  callq lps_eq⸩

/-- block 18: testl %eax, %eax (5 lines) -/
def rb18 : Program := ⸨prog|
  testl %eax, %eax
  je cl_reject
  addq $32, %r12
  subl $1, %ebp
  jmp ib_read_block__cl⸩

/-- block 19: ib_read_block__cl_end: (6 lines) -/
def rb19 : Program := ⸨prog|
ib_read_block__cl_end:
  movq 48(%rbx), %rax
  movl 12(%rax), %edi
  addq 8(%rsp), %rdi
  movl 4(%rax), %esi
  callq ib_strip_pis_body⸩

/-- block 20: testl %eax, %eax (7 lines) -/
def rb20 : Program := ⸨prog|
  testl %eax, %eax
  je ib_read_block__s0
  cmpb $3, 0(%r15,%rax,4)
  jne ib_read_block__s0
  movl 8(%r15,%rax,4), %eax
  movl %eax, 20(%rbx)
  jmp ib_read_block__z⸩

/-- block 21: ib_read_block__s0: (2 lines) -/
def rb21 : Program := ⸨prog|
ib_read_block__s0:
  callq st_mk_lzero⸩

/-- block 22: movl %eax, 20(%rbx) (1 lines) -/
def rb22 : Program := ⸨prog|
  movl %eax, 20(%rbx)⸩

/-- block 23: ib_read_block__z: (2 lines) -/
def rb23 : Program := ⸨prog|
ib_read_block__z:
  callq st_mk_lzero⸩

/-- block 24: movl %eax, %esi (3 lines) -/
def rb24 : Program := ⸨prog|
  movl %eax, %esi
  movl 20(%rbx), %edi
  callq lvl_equiv⸩

/-- block 25: xorl %ecx, %ecx (7 lines) -/
def rb25 : Program := ⸨prog|
  xorl %ecx, %ecx
  movl $2, %edx
  cmpl $1, %eax
  cmovel %edx, %ecx
  movq %rcx, 32(%rsp)
  movq 32(%rbx), %rdi
  callq ib_param_levels⸩

/-- block 26: movl %eax, 28(%rbx) (4 lines) -/
def rb26 : Program := ⸨prog|
  movl %eax, 28(%rbx)
  movq %rbx, %rdi
  movq 16(%rsp), %rsi
  callq ib_ctor_groups⸩

/-- block 27: movq 64(%rbx), %rax (11 lines) -/
def rb27 : Program := ⸨prog|
  movq 64(%rbx), %rax
  movq 24(%rax), %r12
  movl (%r12), %esi
  testl %esi, %esi
  je ib_read_block__small
  subq $1, %rsi
  leaq 8(%r12), %rdi
  movq 32(%rbx), %rdx
  movl (%rdx), %ecx
  addq $4, %rdx
  callq lps_eq⸩

/-- block 28: testl %eax, %eax (7 lines) -/
def rb28 : Program := ⸨prog|
  testl %eax, %eax
  je ib_read_block__small
  movq 32(%rbx), %rdi
  movl (%rdi), %esi
  addq $4, %rdi
  movl 4(%r12), %edx
  callq lps_has⸩

/-- block 29: testl %eax, %eax (6 lines) -/
def rb29 : Program := ⸨prog|
  testl %eax, %eax
  jne ib_read_block__small
  movl 4(%r12), %eax
  movl %eax, 16(%rbx)
  orq $1, 32(%rsp)
  jmp ib_read_block__flags⸩

/-- block 30: ib_read_block__small: (2 lines) -/
def rb30 : Program := ⸨prog|
ib_read_block__small:
  callq st_mk_nanon⸩

/-- block 31: movl %eax, 16(%rbx) (1 lines) -/
def rb31 : Program := ⸨prog|
  movl %eax, 16(%rbx)⸩

/-- block 32: ib_read_block__flags: (14 lines) -/
def rb32 : Program := ⸨prog|
ib_read_block__flags:
  movq 32(%rsp), %rax
  movl $4, %ecx
  orq %rax, %rcx
  cmpq $0, 24(%rsp)
  cmovneq %rcx, %rax
  movl %eax, 24(%rbx)
  movq %rbx, %rax
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program :=
  rb0 ++ rb1 ++ rb2 ++ rb3 ++ rb4 ++ rb5 ++ rb6 ++ rb7 ++ rb8 ++ rb9 ++
  rb10 ++ rb11 ++ rb12 ++ rb13 ++ rb14 ++ rb15 ++ rb16 ++ rb17 ++ rb18 ++ rb19 ++
  rb20 ++ rb21 ++ rb22 ++ rb23 ++ rb24 ++ rb25 ++ rb26 ++ rb27 ++ rb28 ++ rb29 ++
  rb30 ++ rb31 ++ rb32

set_option maxRecDepth 100000 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_read_block := by rfl

end ConLecheX86.F2.Prove.F11.Blk.RbCode
