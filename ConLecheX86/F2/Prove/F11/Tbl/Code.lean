import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.Tbl.Code
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFireCode

/-- `ib_rec_fire:` (49 instructions). -/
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
  cmpb $7, 0(%r15,%rax,4)
  jne ib_rec_fire__plain
  movl 4(%r15,%rax,4), %ebp
  movl %ebp, %edi
  callq spine_len
  cmpb $4, 0(%r15,%rdx,4)
  jne ib_rec_fire__plain
  movl 12(%r15,%rdx,4), %r12d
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
  movq 8(%r15,%r12,4), %rax
  leaq 1(%rax), %rdx
  andq $-2, %rdx
  leaq 2(%rcx), %rdi
  andq $-2, %rdi
  addq %rdx, %rdi
  leaq 8(,%rdi,4), %rdi
  callq ib_alloc
  movq %rax, 16(%rsp)
  movq 8(%r15,%r12,4), %rcx
  movq %rcx, %rsi
  shlq $32, %rsi
  orq $1, %rsi
  movq %rsi, 0(%rax)
  leaq 16(%r15,%r12,4), %rdx
  leaq 8(%rax), %r8⸩

/-- `ib_rec_fire__lev:` (8 instructions). -/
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

/-- `ib_rec_fire__levend:` (4 instructions). -/
def b2 : Program := ⸨prog|
ib_rec_fire__levend:
  testq $4, %r8
  je ib_rec_fire__levpad
  movl $0, 0(%r8)
  addq $4, %r8⸩

/-- `ib_rec_fire__levpad:` (16 instructions). -/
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

/-- `ib_rec_fire__pin:` (10 instructions). -/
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

/-- `ib_rec_fire__pinend:` (2 instructions). -/
def b5 : Program := ⸨prog|
ib_rec_fire__pinend:
  movq 24(%rsp), %rax
  movq %rax, 944(%r14)⸩

/-- `ib_rec_fire__pinpad:` (3 instructions). -/
def b6 : Program := ⸨prog|
ib_rec_fire__pinpad:
  testq $4, %r12
  je ib_rec_fire__done
  movl $0, 0(%r12)⸩

/-- `ib_rec_fire__done:` (7 instructions). -/
def b7 : Program := ⸨prog|
ib_rec_fire__done:
  movq 16(%rsp), %rax
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_rec_fire__plain:` (7 instructions). -/
def b8 : Program := ⸨prog|
ib_rec_fire__plain:
  xorl %eax, %eax
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_rec_fire__plain0:` (2 instructions). -/
def b9 : Program := ⸨prog|
ib_rec_fire__plain0:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_rec_fire := by rfl

end ConLecheX86.F2.Prove.F11.Tbl.RecFireCode

namespace ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode

/-- `ib_check_tables:` (8 instructions). -/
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

/-- `ib_check_tables__tab:` (7 instructions). -/
def b1 : Program := ⸨prog|
ib_check_tables__tab:
  movl 0(%rbp), %eax
  cmpq %rax, %r12
  je ib_check_tables__done
  movq 8(%rbx,%r12,8), %r13
  testq %r13, %r13
  je ib_check_tables__next
  movq $0, 0(%rsp)⸩

/-- `ib_check_tables__body:` (28 instructions). -/
def b2 : Program := ⸨prog|
ib_check_tables__body:
  movq 0(%rsp), %rax
  movl 4(%r13), %ecx
  cmpq %rcx, %rax
  je ib_check_tables__found
  movl 16(%r13,%rax,4), %esi
  movq %rsi, 16(%rsp)
  movl 0(%r15,%rsi,4), %eax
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
  movl 0(%r15,%rdx,4), %eax
  andl $4294901760, %eax
  cmpl $4294901760, %eax
  je ib_check_tables__sat
  shrl $16, %eax
  movl 8(%r13), %ecx
  addq $1, %rcx
  cmpq %rcx, %rax
  ja ib_check_tables__fail
  jmp ib_check_tables__bound⸩

/-- `ib_check_tables__sat:` (9 instructions). -/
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

/-- `ib_check_tables__bound:` (4 instructions). -/
def b4 : Program := ⸨prog|
ib_check_tables__bound:
  cmpl $0, 8(%rsp)
  je ib_check_tables__fail
  addq $1, 0(%rsp)
  jmp ib_check_tables__body⸩

/-- `ib_check_tables__found:` (11 instructions). -/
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

/-- `ib_check_tables__next:` (2 instructions). -/
def b6 : Program := ⸨prog|
ib_check_tables__next:
  addq $1, %r12
  jmp ib_check_tables__tab⸩

/-- `ib_check_tables__done:` (6 instructions). -/
def b7 : Program := ⸨prog|
ib_check_tables__done:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_check_tables__fail:` (1 instructions). -/
def b8 : Program := ⸨prog|
ib_check_tables__fail:
  jmp cl_exhausted⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_check_tables := by rfl

end ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode

namespace ConLecheX86.F2.Prove.F11.Tbl.StructProjBodiesCode

/-- `ib_struct_proj_bodies:` (21 instructions). -/
def b0 : Program := ⸨prog|
ib_struct_proj_bodies:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movl %edi, %ebx
  movq %rsi, 0(%rsp)
  movq %rdx, 8(%rsp)
  movq %r8, %r12
  movq %rsi, %rdi
  movl %ecx, %esi
  callq ib_strip_pis_body
  testq %rax, %rax
  je ib_struct_proj_bodies__none
  movl %eax, %r13d
  movq 0(%rsp), %rdi
  addq 8(%rsp), %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, %rbp
  movq $0, 16(%rsp)⸩

/-- `ib_struct_proj_bodies__ps:` (11 instructions). -/
def b1 : Program := ⸨prog|
ib_struct_proj_bodies__ps:
  movq 16(%rsp), %rax
  cmpq 0(%rsp), %rax
  je ib_struct_proj_bodies__psdone
  movq 0(%rsp), %rdi
  subq %rax, %rdi
  callq st_mk_bvar
  movq 16(%rsp), %rcx
  movl %eax, (%rbp,%rcx,4)
  incq %rcx
  movq %rcx, 16(%rsp)
  jmp ib_struct_proj_bodies__ps⸩

/-- `ib_struct_proj_bodies__psdone:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_struct_proj_bodies__psdone:
  movq $0, 16(%rsp)⸩

/-- `ib_struct_proj_bodies__f:` (27 instructions). -/
def b3 : Program := ⸨prog|
ib_struct_proj_bodies__f:
  movq 16(%rsp), %rax
  cmpq 8(%rsp), %rax
  je ib_struct_proj_bodies__yes
  cmpb $7, 0(%r15,%r13,4)
  jne ib_struct_proj_bodies__none
  movl 4(%r15,%r13,4), %edi
  movq 0(%rsp), %rdx
  addq %rax, %rdx
  leaq (%rbp,%rdx,4), %rsi
  xorl %ecx, %ecx
  callq inst_lift
  movq 16(%rsp), %rcx
  movl %eax, (%r12,%rcx,4)
  xorl %edi, %edi
  callq st_mk_bvar
  movl %ebx, %edi
  movq 16(%rsp), %rsi
  movl %eax, %edx
  callq st_mk_proj
  movq 16(%rsp), %rcx
  movq 0(%rsp), %rdx
  addq %rcx, %rdx
  movl %eax, (%rbp,%rdx,4)
  movl 8(%r15,%r13,4), %r13d
  incq %rcx
  movq %rcx, 16(%rsp)
  jmp ib_struct_proj_bodies__f⸩

/-- `ib_struct_proj_bodies__yes:` (2 instructions). -/
def b4 : Program := ⸨prog|
ib_struct_proj_bodies__yes:
  movl $1, %eax
  jmp ib_struct_proj_bodies__out⸩

/-- `ib_struct_proj_bodies__none:` (1 instructions). -/
def b5 : Program := ⸨prog|
ib_struct_proj_bodies__none:
  xorl %eax, %eax⸩

/-- `ib_struct_proj_bodies__out:` (6 instructions). -/
def b6 : Program := ⸨prog|
ib_struct_proj_bodies__out:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_struct_proj_bodies := by rfl

end ConLecheX86.F2.Prove.F11.Tbl.StructProjBodiesCode
