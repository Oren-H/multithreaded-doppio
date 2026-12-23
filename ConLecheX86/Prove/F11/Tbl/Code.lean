import ConLecheX86Text.F11Tbl1
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Tbl.RecFireCode

/-- `ib_rec_fire` -/
def b0 : Program := ⸨prog|
ib_rec_fire:
  movl 16(%rsi), %eax
  cmpl 0(%rdi), %eax
  jb ib_rec_fire__plain0
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rsi, %rbx
  movl 8(%rbx), %edi
  movl 4(%rbx), %esi
  callq ib_strip_pis_body
  testq %rax, %rax
  je ib_rec_fire__plain
  cmpb $7, 0(%r15,%rax,8)
  jne ib_rec_fire__plain
  movl 8(%r15,%rax,8), %ebp
  movl %ebp, %edi
  callq spine_len
  cmpb $4, 0(%r15,%rdx,8)
  jne ib_rec_fire__plain
  movl 12(%r15,%rdx,8), %r12d
  movq %rax, %r13
  movl 8(%rbx), %eax
  movl 12(%rbx), %ecx
  xorl %edx, %edx
  subq %rcx, %rax
  cmovbq %rdx, %rax
  movq %rax, 0(%rsp)
  movq %r13, %rcx
  subq %rax, %rcx
  cmovbq %rdx, %rcx
  movq %rcx, 8(%rsp)
  movq 8(%r15,%r12,8), %rax
  leaq 1(%rax), %rdx
  andq $-2, %rdx
  leaq 2(%rcx), %rdi
  andq $-2, %rdi
  addq %rdx, %rdi
  leaq 8(,%rdi,4), %rdi
  callq ib_alloc
  movq %rax, 16(%rsp)
  movq 8(%r15,%r12,8), %rcx
  movq %rcx, %rsi
  shlq $32, %rsi
  orq $1, %rsi
  movq %rsi, 0(%rax)
  leaq 16(%r15,%r12,8), %rdx
  leaq 8(%rax), %r8⸩

/-- `ib_rec_fire__lev` -/
def b1 : Program := ⸨prog|
ib_rec_fire__lev:
  testq %rcx, %rcx
  je ib_rec_fire__levend
  movl 0(%rdx), %eax
  movl %eax, 0(%r8)
  addq $4, %rdx
  addq $4, %r8
  subq $1, %rcx
  jmp ib_rec_fire__lev⸩

/-- `ib_rec_fire__levend` -/
def b2 : Program := ⸨prog|
ib_rec_fire__levend:
  testq $4, %r8
  je ib_rec_fire__levpad
  movl $0, 0(%r8)
  addq $4, %r8⸩

/-- `ib_rec_fire__levpad` -/
def b3 : Program := ⸨prog|
ib_rec_fire__levpad:
  movq 8(%rsp), %rax
  movl %eax, 0(%r8)
  leaq 4(%r8), %r12
  testq %rax, %rax
  je ib_rec_fire__pinpad
  movq 944(%r14), %rax
  movq %rax, 24(%rsp)
  leaq 0(,%r13,4), %rdi
  callq ib_alloc
  movq %rax, %rbx
  movl %ebp, %edi
  movq %rax, %rsi
  movq %r13, %rdx
  callq spine_fill
  movq 8(%rsp), %rax
  movq %rax, 32(%rsp)⸩

/-- `ib_rec_fire__pin` -/
def b4 : Program := ⸨prog|
ib_rec_fire__pin:
  cmpq $0, 32(%rsp)
  je ib_rec_fire__pinend
  movq 0(%rsp), %rdi
  movl 0(%rbx), %esi
  callq ib_drop_vars
  movl %eax, 0(%r12)
  addq $4, %rbx
  addq $4, %r12
  subq $1, 32(%rsp)
  jmp ib_rec_fire__pin⸩

/-- `ib_rec_fire__pinend` -/
def b5 : Program := ⸨prog|
ib_rec_fire__pinend:
  movq 24(%rsp), %rax
  movq %rax, 944(%r14)⸩

/-- `ib_rec_fire__pinpad` -/
def b6 : Program := ⸨prog|
ib_rec_fire__pinpad:
  testq $4, %r12
  je ib_rec_fire__done
  movl $0, 0(%r12)⸩

/-- `ib_rec_fire__done` -/
def b7 : Program := ⸨prog|
ib_rec_fire__done:
  movq 16(%rsp), %rax
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_rec_fire__plain` -/
def b8 : Program := ⸨prog|
ib_rec_fire__plain:
  xorl %eax, %eax
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_rec_fire__plain0` -/
def b9 : Program := ⸨prog|
ib_rec_fire__plain0:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

end ConLecheX86.Prove.F11.Tbl.RecFireCode

namespace ConLecheX86.Prove.F11.Tbl.BlockTablesCode

/-- `ib_block_tables` -/
def b0 : Program := ⸨prog|
ib_block_tables:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movl 0(%rbx), %edi
  leaq 8(,%rdi,8), %rdi
  callq ib_alloc
  movq %rax, %rbp
  movq %rbx, 0(%rbp)
  xorl %r12d, %r12d⸩

/-- `ib_block_tables__mem` -/
def b1 : Program := ⸨prog|
ib_block_tables__mem:
  movl 0(%rbx), %eax
  cmpq %rax, %r12
  je ib_block_tables__done
  movq $0, 8(%rbp,%r12,8)
  movq %rbx, %rdi
  movq %r12, %rsi
  callq ib_flags_at
  testl $2048, %eax
  je ib_block_tables__next
  imulq $40, %r12, %r13
  addq 48(%rbx), %r13
  cmpl $1, 20(%r13)
  jne ib_block_tables__next
  cmpl $0, 12(%r13)
  jne ib_block_tables__next
  movl 16(%r13), %eax
  imulq $24, %rax, %rax
  addq 56(%rbx), %rax
  movq %rax, 0(%rsp)
  movl 8(%rax), %edi
  addq $1, %rdi
  andq $-2, %rdi
  leaq 16(,%rdi,4), %rdi
  callq ib_alloc
  movq 0(%rsp), %rcx
  movl 0(%rcx), %edx
  movl %edx, 0(%rax)
  movl 8(%rcx), %edx
  movl %edx, 4(%rax)
  movl 12(%rbx), %edx
  movq %rdx, 8(%rax)
  movl 8(%rcx), %edx
  testl $1, %edx
  je ib_block_tables__even
  movl $0, 16(%rax,%rdx,4)⸩

/-- `ib_block_tables__even` -/
def b2 : Program := ⸨prog|
ib_block_tables__even:
  movl 0(%r13), %edi
  movq %rax, %r13
  movl 12(%rbx), %esi
  movl 4(%rcx), %ecx
  leaq 16(%r13), %r8
  callq ib_struct_proj_bodies
  testl %eax, %eax
  je ib_block_tables__none
  movq %r13, 8(%rbp,%r12,8)⸩

/-- `ib_block_tables__next` -/
def b3 : Program := ⸨prog|
ib_block_tables__next:
  addq $1, %r12
  jmp ib_block_tables__mem⸩

/-- `ib_block_tables__done` -/
def b4 : Program := ⸨prog|
ib_block_tables__done:
  movq %rbp, %rax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_block_tables__none` -/
def b5 : Program := ⸨prog|
ib_block_tables__none:
  xorl %eax, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

end ConLecheX86.Prove.F11.Tbl.BlockTablesCode

namespace ConLecheX86.Prove.F11.Tbl.CheckTablesCode

/-- `ib_check_tables` -/
def b0 : Program := ⸨prog|
ib_check_tables:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq 0(%rbx), %rbp
  xorl %r12d, %r12d⸩

/-- `ib_check_tables__tab` -/
def b1 : Program := ⸨prog|
ib_check_tables__tab:
  movl 0(%rbp), %eax
  cmpq %rax, %r12
  je ib_check_tables__done
  movq 8(%rbx,%r12,8), %r13
  testq %r13, %r13
  je ib_check_tables__next
  movq $0, 0(%rsp)⸩

/-- `ib_check_tables__body` -/
def b2 : Program := ⸨prog|
ib_check_tables__body:
  movq 0(%rsp), %rax
  movl 4(%r13), %ecx
  cmpq %rcx, %rax
  je ib_check_tables__found
  movl 16(%r13,%rax,4), %esi
  movq %rsi, 16(%rsp)
  movq 0(%r15,%rsi,8), %rax
  xorl %ecx, %ecx
  testl $256, %eax
  sete %cl
  movq %rcx, 8(%rsp)
  movq 32(%rbp), %rdi
  callq all_lparams_defined
  andl %eax, 8(%rsp)
  movq 16(%rsp), %rdi
  callq consts_resolve
  andl %eax, 8(%rsp)
  movq 16(%rsp), %rdx
  movq 0(%r15,%rdx,8), %rax
  andl $4294901760, %eax
  cmpl $4294901760, %eax
  je ib_check_tables__sat
  shrl $16, %eax
  movl 8(%r13), %ecx
  addq $1, %rcx
  cmpq %rcx, %rax
  ja ib_check_tables__fail
  jmp ib_check_tables__bound⸩

/-- `ib_check_tables__sat` -/
def b3 : Program := ⸨prog|
ib_check_tables__sat:
  movl 8(%r13), %edi
  addq $1, %rdi
  movq %rdi, %rax
  shrq $32, %rax
  jne ib_check_tables__bound
  movl $-1, %esi
  callq has_loose_bvar_in
  testl %eax, %eax
  jne ib_check_tables__fail⸩

/-- `ib_check_tables__bound` -/
def b4 : Program := ⸨prog|
ib_check_tables__bound:
  cmpl $0, 8(%rsp)
  je ib_check_tables__fail
  addq $1, 0(%rsp)
  jmp ib_check_tables__body⸩

/-- `ib_check_tables__found` -/
def b5 : Program := ⸨prog|
ib_check_tables__found:
  imulq $40, %r12, %rax
  addq 48(%rbp), %rax
  movl 0(%rax), %edi
  movq %rdi, 16(%rsp)
  callq env_find
  testq %rax, %rax
  je cl_exhausted
  movq 16(%rsp), %rdi
  callq env_find_table
  testq %rax, %rax
  jne cl_reject⸩

/-- `ib_check_tables__next` -/
def b6 : Program := ⸨prog|
ib_check_tables__next:
  addq $1, %r12
  jmp ib_check_tables__tab⸩

/-- `ib_check_tables__done` -/
def b7 : Program := ⸨prog|
ib_check_tables__done:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_check_tables__fail` -/
def b8 : Program := ⸨prog|
ib_check_tables__fail:
  jmp cl_exhausted⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

/-- The blocks are the reader's reading of `ib_check_tables.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Tbl1.fn.ib_check_tables := by rfl

end ConLecheX86.Prove.F11.Tbl.CheckTablesCode

namespace ConLecheX86.Prove.F11.Tbl.StructProjBodiesCode

end ConLecheX86.Prove.F11.Tbl.StructProjBodiesCode
