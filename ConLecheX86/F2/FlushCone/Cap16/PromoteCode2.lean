import ConLecheX86Text.F2
import ConLecheX86Text.Version14
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Cap16.Code
open_if_ns ConLecheX86.Prove.Cap16.Code ConLecheX86.Prove.Cap16 ConLecheX86.Prove

/-- `cap_promote:` (7 instructions). -/
def b_cap_promote : Program := ⸨prog|
cap_promote:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  addl $1, 532(%r14)
  jb cap_promote__wrap⸩

/-- `cap_promote__gen:` (7 instructions). -/
def b_cap_promote__gen : Program := ⸨prog|
cap_promote__gen:
  movq 2104(%r14), %rax
  movq %rax, 72(%r14)
  movq 2112(%r14), %rax
  movq %rax, 80(%r14)
  movq %rax, 88(%r14)
  subq $3, 88(%r14)
  movq 1272(%r14), %r12⸩

/-- `cap_promote__crec:` (22 instructions). -/
def b_cap_promote__crec : Program := ⸨prog|
cap_promote__crec:
  cmpq 1256(%r14), %r12
  jae cap_promote__done
  movq %r12, %rbx
  movl 4(%rbx), %ebp
  movzbl 0(%rbx), %r13d
  movl $8, %edi
  callq cap_promote_field
  movl $16, %edi
  callq cap_promote_field
  movl 12(%rbx), %edi
  callq cap_promote_list
  cmpl $2, %r13d
  je cap_promote__value
  cmpl $3, %r13d
  je cap_promote__value
  cmpl $5, %r13d
  je cap_promote__induct
  cmpl $4, %r13d
  je cap_promote__ind
  cmpl $6, %r13d
  je cap_promote__rec
  jmp cap_promote__next⸩

/-- `cap_promote__value:` (3 instructions). -/
def b_cap_promote__value : Program := ⸨prog|
cap_promote__value:
  movl $20, %edi
  callq cap_promote_field
  jmp cap_promote__next⸩

/-- `cap_promote__induct:` (3 instructions). -/
def b_cap_promote__induct : Program := ⸨prog|
cap_promote__induct:
  movl $20, %edi
  callq cap_promote_field
  jmp cap_promote__next⸩

/-- `cap_promote__ind:` (7 instructions). -/
def b_cap_promote__ind : Program := ⸨prog|
cap_promote__ind:
  movl 32(%rbx), %edi
  callq cap_promote_list
  movl 36(%rbx), %edi
  callq cap_promote_list
  movl 40(%rbx), %edi
  callq cap_promote_proj
  jmp cap_promote__next⸩

/-- `cap_promote__rec:` (7 instructions). -/
def b_cap_promote__rec : Program := ⸨prog|
cap_promote__rec:
  movl %ebp, %edx
  shlq $3, %rdx
  addq %rbx, %rdx
  movl 36(%rbx), %edi
  movl 32(%rbx), %esi
  callq cap_promote_rules
  jmp cap_promote__next⸩

/-- `cap_promote__next:` (4 instructions). -/
def b_cap_promote__next : Program := ⸨prog|
cap_promote__next:
  movl %ebp, %eax
  shlq $3, %rax
  addq %rax, %r12
  jmp cap_promote__crec⸩

/-- `cap_promote__done:` (11 instructions). -/
def b_cap_promote__done : Program := ⸨prog|
cap_promote__done:
  movq 1256(%r14), %rax
  movq %rax, 1272(%r14)
  movq 72(%r14), %rax
  movq %rax, 2104(%r14)
  cmpq 2112(%r14), %rax
  jae cap_promote__full
  movl $0, (%r15,%rax,4)
  addq $1, %rax
  cmpq 2112(%r14), %rax
  jae cap_promote__full
  movl $0, (%r15,%rax,4)⸩

/-- `cap_promote__full:` (6 instructions). -/
def b_cap_promote__full : Program := ⸨prog|
cap_promote__full:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `cap_promote__wrap:` (2 instructions). -/
def b_cap_promote__wrap : Program := ⸨prog|
cap_promote__wrap:
  callq walk_wrap
  jmp cap_promote__gen⸩

/-- `cap_promote_field:` (8 instructions). -/
def b_cap_promote_field : Program := ⸨prog|
cap_promote_field:
  movl (%rbx,%rdi), %eax
  cmpq 2048(%r14), %rax
  jb cap_promote_field__ret
  pushq %rdi
  movl %eax, %edi
  callq cap_promote_go
  popq %rdi
  movl %eax, (%rbx,%rdi)⸩

/-- `cap_promote_field__ret:` (1 instruction). -/
def b_cap_promote_field__ret : Program := ⸨prog|
cap_promote_field__ret:
  retq⸩

/-- `cap_promote_kid:` (3 instructions). -/
def b_cap_promote_kid : Program := ⸨prog|
cap_promote_kid:
  cmpq 2048(%r14), %rdi
  jb cap_promote_kid__keep
  jmp cap_promote_go⸩

/-- `cap_promote_kid__keep:` (2 instructions). -/
def b_cap_promote_kid__keep : Program := ⸨prog|
cap_promote_kid__keep:
  movq %rdi, %rax
  retq⸩

/-- `cap_promote_list:` (11 instructions). -/
def b_cap_promote_list : Program := ⸨prog|
cap_promote_list:
  testl %edi, %edi
  je cap_promote_list__ret
  movq 1248(%r14), %rax
  movl %edi, %edi
  leaq (%rax,%rdi,8), %rax
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movq %rax, %rbx
  movl (%rbx), %ebp
  addq $4, %rbx⸩

/-- `cap_promote_list__loop:` (8 instructions). -/
def b_cap_promote_list__loop : Program := ⸨prog|
cap_promote_list__loop:
  testl %ebp, %ebp
  je cap_promote_list__out
  movl (%rbx), %eax
  cmpq 2048(%r14), %rax
  jb cap_promote_list__skip
  movl %eax, %edi
  callq cap_promote_go
  movl %eax, (%rbx)⸩

/-- `cap_promote_list__skip:` (3 instructions). -/
def b_cap_promote_list__skip : Program := ⸨prog|
cap_promote_list__skip:
  addq $4, %rbx
  subl $1, %ebp
  jmp cap_promote_list__loop⸩

/-- `cap_promote_list__out:` (3 instructions). -/
def b_cap_promote_list__out : Program := ⸨prog|
cap_promote_list__out:
  addq $8, %rsp
  popq %rbp
  popq %rbx⸩

/-- `cap_promote_list__ret:` (1 instruction). -/
def b_cap_promote_list__ret : Program := ⸨prog|
cap_promote_list__ret:
  retq⸩

/-- `cap_promote_rules:` (13 instructions). -/
def b_cap_promote_rules : Program := ⸨prog|
cap_promote_rules:
  testl %edi, %edi
  je cap_promote_rules__ret
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdx, %rbx
  movq 1248(%r14), %rax
  movl %edi, %edi
  leaq (%rax,%rdi,8), %r13
  movl %esi, %ebp
  xorl %r12d, %r12d⸩

/-- `cap_promote_rules__loop:` (11 instructions). -/
def b_cap_promote_rules__loop : Program := ⸨prog|
cap_promote_rules__loop:
  cmpq %rbp, %r12
  jae cap_promote_rules__fire
  movl 0(%r13), %edi
  callq cap_promote_kid
  movl %eax, 0(%r13)
  movl 8(%r13), %edi
  callq cap_promote_kid
  movl %eax, 8(%r13)
  addq $16, %r13
  addq $1, %r12
  jmp cap_promote_rules__loop⸩

/-- `cap_promote_rules__fire:` (4 instructions). -/
def b_cap_promote_rules__fire : Program := ⸨prog|
cap_promote_rules__fire:
  cmpq %rbx, %r13
  jae cap_promote_rules__out
  movq %r13, %rdi
  callq cap_promote_fire⸩

/-- `cap_promote_rules__out:` (5 instructions). -/
def b_cap_promote_rules__out : Program := ⸨prog|
cap_promote_rules__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `cap_promote_rules__ret:` (1 instruction). -/
def b_cap_promote_rules__ret : Program := ⸨prog|
cap_promote_rules__ret:
  retq⸩

/-- `cap_promote_fire:` (6 instructions). -/
def b_cap_promote_fire : Program := ⸨prog|
cap_promote_fire:
  movzbl (%rdi), %eax
  cmpl $1, %eax
  je cap_promote_fire__go
  cmpl $2, %eax
  je cap_promote_fire__go
  retq⸩

/-- `cap_promote_fire__go:` (9 instructions). -/
def b_cap_promote_fire__go : Program := ⸨prog|
cap_promote_fire__go:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movzbl (%rbx), %r13d
  movl 4(%rbx), %ebp
  xorl %r12d, %r12d⸩

/-- `cap_promote_fire__lev:` (12 instructions). -/
def b_cap_promote_fire__lev : Program := ⸨prog|
cap_promote_fire__lev:
  cmpq %rbp, %r12
  jae cap_promote_fire__pins
  leaq 8(%rbx,%r12,4), %rax
  pushq %rax
  pushq %rax
  movl (%rax), %edi
  callq cap_promote_kid
  popq %rcx
  popq %rcx
  movl %eax, (%rcx)
  addq $1, %r12
  jmp cap_promote_fire__lev⸩

/-- `cap_promote_fire__pins:` (9 instructions). -/
def b_cap_promote_fire__pins : Program := ⸨prog|
cap_promote_fire__pins:
  cmpl $1, %r13d
  jne cap_promote_fire__out
  movq %rbp, %rax
  addq $1, %rax
  andq $-2, %rax
  leaq 8(%rbx,%rax,4), %rbx
  movl (%rbx), %ebp
  addq $4, %rbx
  xorl %r12d, %r12d⸩

/-- `cap_promote_fire__pin:` (12 instructions). -/
def b_cap_promote_fire__pin : Program := ⸨prog|
cap_promote_fire__pin:
  cmpq %rbp, %r12
  jae cap_promote_fire__out
  leaq (%rbx,%r12,4), %rax
  pushq %rax
  pushq %rax
  movl (%rax), %edi
  callq cap_promote_kid
  popq %rcx
  popq %rcx
  movl %eax, (%rcx)
  addq $1, %r12
  jmp cap_promote_fire__pin⸩

/-- `cap_promote_fire__out:` (6 instructions). -/
def b_cap_promote_fire__out : Program := ⸨prog|
cap_promote_fire__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `cap_promote_proj:` (15 instructions). -/
def b_cap_promote_proj : Program := ⸨prog|
cap_promote_proj:
  testl %edi, %edi
  je cap_promote_proj__ret
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r12
  subq $8, %rsp
  movq 1248(%r14), %rax
  movl %edi, %edi
  leaq (%rax,%rdi,8), %rbx
  movl 4(%rbx), %ebp
  movl 0(%rbx), %edi
  callq cap_promote_kid
  movl %eax, 0(%rbx)
  xorl %r12d, %r12d⸩

/-- `cap_promote_proj__loop:` (12 instructions). -/
def b_cap_promote_proj__loop : Program := ⸨prog|
cap_promote_proj__loop:
  cmpq %rbp, %r12
  jae cap_promote_proj__out
  leaq 16(%rbx,%r12,4), %rax
  pushq %rax
  pushq %rax
  movl (%rax), %edi
  callq cap_promote_kid
  popq %rcx
  popq %rcx
  movl %eax, (%rcx)
  addq $1, %r12
  jmp cap_promote_proj__loop⸩

/-- `cap_promote_proj__out:` (5 instructions). -/
def b_cap_promote_proj__out : Program := ⸨prog|
cap_promote_proj__out:
  addq $8, %rsp
  popq %r12
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `cap_promote_proj__ret:` (1 instruction). -/
def b_cap_promote_proj__ret : Program := ⸨prog|
cap_promote_proj__ret:
  retq⸩

/-- `cap_promote_go:` (49 instructions). -/
def b_cap_promote_go : Program := ⸨prog|
cap_promote_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdi, 14680064(%rcx)
  jne cap_promote_go__miss
  movl 532(%r14), %eax
  cmpl %eax, 14680072(%rcx)
  jne cap_promote_go__miss
  movl 14680076(%rcx), %eax
  retq⸩

/-- `cap_promote_go__miss:` (47 instructions). -/
def b_cap_promote_go__miss : Program := ⸨prog|
cap_promote_go__miss:
  pushq %rbx
  movq %rdi, %rbx
  movl (%r15,%rbx,4), %eax
  andl $255, %eax
  cmpl $5, %eax
  je cap_promote_go__app
  cmpl $6, %eax
  je cap_promote_go__lam
  cmpl $7, %eax
  je cap_promote_go__pi
  cmpl $4, %eax
  je cap_promote_go__const
  cmpl $3, %eax
  je cap_promote_go__sort
  cmpl $1, %eax
  je cap_promote_go__bvar
  cmpl $2, %eax
  je cap_promote_go__fvar
  cmpl $8, %eax
  je cap_promote_go__let
  cmpl $11, %eax
  je cap_promote_go__proj
  cmpl $9, %eax
  je cap_promote_go__natlit
  cmpl $10, %eax
  je cap_promote_go__strlit
  cmpl $16, %eax
  je cap_promote_go__lzero
  cmpl $17, %eax
  je cap_promote_go__lsucc
  cmpl $18, %eax
  je cap_promote_go__lmax
  cmpl $19, %eax
  je cap_promote_go__limax
  cmpl $20, %eax
  je cap_promote_go__lparam
  cmpl $21, %eax
  je cap_promote_go__llist
  cmpl $24, %eax
  je cap_promote_go__nanon
  cmpl $25, %eax
  je cap_promote_go__nstr
  cmpl $26, %eax
  je cap_promote_go__nnum
  cmpl $28, %eax
  je cap_promote_go__tstr
  jmp cl_exhausted⸩

/-- `cap_promote_go__app:` (11 instructions). -/
def b_cap_promote_go__app : Program := ⸨prog|
cap_promote_go__app:
  movl 4(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rsi
  popq %rdi
  popq %rdi
  callq st_mk_app
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__lam:` (11 instructions). -/
def b_cap_promote_go__lam : Program := ⸨prog|
cap_promote_go__lam:
  movl 4(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rsi
  popq %rdi
  popq %rdi
  callq st_mk_lam
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__pi:` (11 instructions). -/
def b_cap_promote_go__pi : Program := ⸨prog|
cap_promote_go__pi:
  movl 4(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rsi
  popq %rdi
  popq %rdi
  callq st_mk_pi
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__const:` (11 instructions). -/
def b_cap_promote_go__const : Program := ⸨prog|
cap_promote_go__const:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 12(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rsi
  popq %rdi
  popq %rdi
  callq st_mk_const
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__sort:` (5 instructions). -/
def b_cap_promote_go__sort : Program := ⸨prog|
cap_promote_go__sort:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rdi
  callq st_mk_sort
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__lsucc:` (5 instructions). -/
def b_cap_promote_go__lsucc : Program := ⸨prog|
cap_promote_go__lsucc:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rdi
  callq st_mk_lsucc
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__lparam:` (5 instructions). -/
def b_cap_promote_go__lparam : Program := ⸨prog|
cap_promote_go__lparam:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rdi
  callq st_mk_lparam
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__strlit:` (7 instructions). -/
def b_cap_promote_go__strlit : Program := ⸨prog|
cap_promote_go__strlit:
  cmpl $0, 12(%r15,%rbx,4)
  jne cap_promote_go__bytelit
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rdi
  callq st_mk_strlit
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__bytelit:` (5 instructions). -/
def b_cap_promote_go__bytelit : Program := ⸨prog|
cap_promote_go__bytelit:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rdi
  callq st_mk_bytelit
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__lmax:` (11 instructions). -/
def b_cap_promote_go__lmax : Program := ⸨prog|
cap_promote_go__lmax:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 12(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rsi
  popq %rdi
  popq %rdi
  callq st_mk_lmax
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__limax:` (11 instructions). -/
def b_cap_promote_go__limax : Program := ⸨prog|
cap_promote_go__limax:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 12(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rsi
  popq %rdi
  popq %rdi
  callq st_mk_limax
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__bvar:` (3 instructions). -/
def b_cap_promote_go__bvar : Program := ⸨prog|
cap_promote_go__bvar:
  movl 8(%r15,%rbx,4), %edi
  callq st_mk_bvar
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__lzero:` (2 instructions). -/
def b_cap_promote_go__lzero : Program := ⸨prog|
cap_promote_go__lzero:
  callq st_mk_lzero
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__nanon:` (2 instructions). -/
def b_cap_promote_go__nanon : Program := ⸨prog|
cap_promote_go__nanon:
  callq st_mk_nanon
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__fvar:` (6 instructions). -/
def b_cap_promote_go__fvar : Program := ⸨prog|
cap_promote_go__fvar:
  movl 12(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rsi
  movl 8(%r15,%rbx,4), %edi
  callq st_mk_fvar
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__let:` (17 instructions). -/
def b_cap_promote_go__let : Program := ⸨prog|
cap_promote_go__let:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 12(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 24(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rdx
  popq %rsi
  popq %rsi
  popq %rdi
  popq %rdi
  callq st_mk_let
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__proj:` (12 instructions). -/
def b_cap_promote_go__proj : Program := ⸨prog|
cap_promote_go__proj:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 12(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rdx
  popq %rdi
  popq %rdi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__nstr:` (11 instructions). -/
def b_cap_promote_go__nstr : Program := ⸨prog|
cap_promote_go__nstr:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  pushq %rax
  pushq %rax
  movl 12(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rsi
  popq %rdi
  popq %rdi
  callq st_mk_nstr
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__nnum:` (6 instructions). -/
def b_cap_promote_go__nnum : Program := ⸨prog|
cap_promote_go__nnum:
  movl 8(%r15,%rbx,4), %edi
  callq cap_promote_kid
  movq %rax, %rdi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_nnum
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__natlit:` (6 instructions). -/
def b_cap_promote_go__natlit : Program := ⸨prog|
cap_promote_go__natlit:
  movq (%r15,%rbx,4), %rax
  testl $2048, %eax
  jne cap_promote_go__bignat
  movq 8(%r15,%rbx,4), %rdi
  callq st_mk_natlit
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__bignat:` (15 instructions). -/
def b_cap_promote_go__bignat : Program := ⸨prog|
cap_promote_go__bignat:
  movl 8(%r15,%rbx,4), %ecx
  movq 8(%r15,%rcx,4), %rdx
  movq %rdx, %r9
  shlq $3, %r9
  addq $15, %r9
  andq $-16, %r9
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %r9
  ja cl_exhausted
  subq %r9, %rsp
  leaq 16(%r15,%rcx,4), %rsi
  movq %rsp, %rdi
  movq %rdx, %r10⸩

/-- `cap_promote_go__bignat_copy:` (8 instructions). -/
def b_cap_promote_go__bignat_copy : Program := ⸨prog|
cap_promote_go__bignat_copy:
  testq %r10, %r10
  je cap_promote_go__bignat_mk
  movq (%rsi), %rax
  movq %rax, (%rdi)
  addq $8, %rsi
  addq $8, %rdi
  subq $1, %r10
  jmp cap_promote_go__bignat_copy⸩

/-- `cap_promote_go__bignat_mk:` (6 instructions). -/
def b_cap_promote_go__bignat_mk : Program := ⸨prog|
cap_promote_go__bignat_mk:
  movq %rsp, %rdi
  movq %rdx, %rsi
  movq %r9, %rbx
  callq st_mk_bignat
  addq %rbx, %rsp
  jmp cap_promote_go__ret⸩

/-- `cap_promote_go__tstr:` (13 instructions). -/
def b_cap_promote_go__tstr : Program := ⸨prog|
cap_promote_go__tstr:
  movq 8(%r15,%rbx,4), %rdx
  movq %rdx, %r9
  addq $15, %r9
  andq $-16, %r9
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %r9
  ja cl_exhausted
  subq %r9, %rsp
  leaq 16(%r15,%rbx,4), %rsi
  movq %rsp, %rdi
  movq %rdx, %r10⸩

/-- `cap_promote_go__tstr_copy:` (8 instructions). -/
def b_cap_promote_go__tstr_copy : Program := ⸨prog|
cap_promote_go__tstr_copy:
  testq %r10, %r10
  je cap_promote_go__tstr_mk
  movb (%rsi), %al
  movb %al, (%rdi)
  addq $1, %rsi
  addq $1, %rdi
  subq $1, %r10
  jmp cap_promote_go__tstr_copy⸩

/-- `cap_promote_go__tstr_mk:` (6 instructions). -/
def b_cap_promote_go__tstr_mk : Program := ⸨prog|
cap_promote_go__tstr_mk:
  movq %rsp, %rdi
  movq %rdx, %rsi
  movq %r9, %rbx
  callq st_intern_str
  addq %rbx, %rsp
  jmp cap_promote_go__ret⸩

/-- `cap_promote_go__llist:` (20 instructions). -/
def b_cap_promote_go__llist : Program := ⸨prog|
cap_promote_go__llist:
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %r13
  movq 8(%r15,%rbx,4), %rbp
  movq %rbp, %r9
  shlq $2, %r9
  addq $15, %r9
  andq $-16, %r9
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %r9
  ja cl_exhausted
  subq %r9, %rsp
  movq %rsp, %r13
  leaq 16(%r15,%rbx,4), %r12
  xorl %eax, %eax
  pushq %rax
  pushq %rax⸩

/-- `cap_promote_go__llist_loop:` (10 instructions). -/
def b_cap_promote_go__llist_loop : Program := ⸨prog|
cap_promote_go__llist_loop:
  movq (%rsp), %rax
  cmpq %rbp, %rax
  jae cap_promote_go__llist_mk
  movl (%r12,%rax,4), %edi
  callq cap_promote_kid
  movq (%rsp), %rcx
  movl %eax, (%r13,%rcx,4)
  addq $1, %rcx
  movq %rcx, (%rsp)
  jmp cap_promote_go__llist_loop⸩

/-- `cap_promote_go__llist_mk:` (14 instructions). -/
def b_cap_promote_go__llist_mk : Program := ⸨prog|
cap_promote_go__llist_mk:
  movq %r13, %rdi
  movq %rbp, %rsi
  callq st_mk_llist
  movq %r13, %rsp
  movq %rbp, %r9
  shlq $2, %r9
  addq $15, %r9
  andq $-16, %r9
  addq %r9, %rsp
  popq %r13
  popq %r13
  popq %r12
  popq %rbp
  jmp cap_promote_go__out⸩

/-- `cap_promote_go__out:` (2 instructions). -/
def b_cap_promote_go__out : Program := ⸨prog|
cap_promote_go__out:
  movabsq $11400714819323198485, %rcx
  imulq %rbx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  movq %rbx, 14680064(%rcx)
  movl 532(%r14), %edx
  movl %edx, 14680072(%rcx)
  movl %eax, 14680076(%rcx)⸩

/-- `cap_promote_go__ret:` (2 instructions). -/
def b_cap_promote_go__ret : Program := ⸨prog|
cap_promote_go__ret:
  popq %rbx
  retq⸩

def code_cap_promote : Program :=
  b_cap_promote ++ b_cap_promote__gen ++ b_cap_promote__crec ++ b_cap_promote__value ++ b_cap_promote__induct ++ b_cap_promote__ind ++
    b_cap_promote__rec ++ b_cap_promote__next ++ b_cap_promote__done ++ b_cap_promote__full ++
    b_cap_promote__wrap

def code_cap_promote_field : Program :=
  b_cap_promote_field ++ b_cap_promote_field__ret

def code_cap_promote_kid : Program :=
  b_cap_promote_kid ++ b_cap_promote_kid__keep

def code_cap_promote_list : Program :=
  b_cap_promote_list ++ b_cap_promote_list__loop ++ b_cap_promote_list__skip ++ b_cap_promote_list__out ++
    b_cap_promote_list__ret

def code_cap_promote_rules : Program :=
  b_cap_promote_rules ++ b_cap_promote_rules__loop ++ b_cap_promote_rules__fire ++ b_cap_promote_rules__out ++
    b_cap_promote_rules__ret

def code_cap_promote_fire : Program :=
  b_cap_promote_fire ++ b_cap_promote_fire__go ++ b_cap_promote_fire__lev ++ b_cap_promote_fire__pins ++
    b_cap_promote_fire__pin ++ b_cap_promote_fire__out

def code_cap_promote_proj : Program :=
  b_cap_promote_proj ++ b_cap_promote_proj__loop ++ b_cap_promote_proj__out ++ b_cap_promote_proj__ret

def code_cap_promote_go : Program :=
  b_cap_promote_go ++ b_cap_promote_go__miss ++ b_cap_promote_go__app ++ b_cap_promote_go__lam ++ b_cap_promote_go__pi ++
    b_cap_promote_go__const ++ b_cap_promote_go__sort ++ b_cap_promote_go__lsucc ++ b_cap_promote_go__lparam ++
    b_cap_promote_go__strlit ++ b_cap_promote_go__bytelit ++ b_cap_promote_go__lmax ++ b_cap_promote_go__limax ++ b_cap_promote_go__bvar ++
    b_cap_promote_go__lzero ++ b_cap_promote_go__nanon ++ b_cap_promote_go__fvar ++ b_cap_promote_go__let ++
    b_cap_promote_go__proj ++ b_cap_promote_go__nstr ++ b_cap_promote_go__nnum ++ b_cap_promote_go__natlit ++
    b_cap_promote_go__bignat ++ b_cap_promote_go__bignat_copy ++ b_cap_promote_go__bignat_mk ++
    b_cap_promote_go__tstr ++ b_cap_promote_go__tstr_copy ++ b_cap_promote_go__tstr_mk ++
    b_cap_promote_go__llist ++ b_cap_promote_go__llist_loop ++ b_cap_promote_go__llist_mk ++ b_cap_promote_go__out ++
    b_cap_promote_go__ret

/-- The whole file, in its own order. -/
def code : Program :=
  code_cap_promote ++ code_cap_promote_field ++ code_cap_promote_kid ++
    code_cap_promote_list ++ code_cap_promote_rules ++
    code_cap_promote_fire ++ code_cap_promote_proj ++ code_cap_promote_go

set_option maxRecDepth 100000 in
/-- The blocks above are the reader's reading of the frozen text's `cap_promote.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.cap_promote := by rfl

end ConLecheX86.F2.Prove.Cap16.Code
