import ConLecheX86Text.Version37
import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.RappsCode

/-- `ib_replace_apps:` (2 instructions). -/
def b0 : Program := ⸨prog|
ib_replace_apps:
  testb $1, 96(%r14)
  jne ib_replace_apps_b⸩

def b27 : Program := ⸨prog|
ib_replace_apps__door:
  addl $65536, 3640(%r14)
  jb ib_replace_apps__wrap⸩

/-- `ib_replace_apps__run:` (31 instructions). -/
def b1 : Program := ⸨prog|
ib_replace_apps__run:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdi
  pushq %rsi
  pushq %rdx
  pushq %rcx
  pushq %r8
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl %edx, %r12d
  movq %rcx, %r13
  movl %r8d, %edi
  movl 3908(%r14), %eax
  pushq %rax
  movl $0, 3908(%r14)
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  callq ib_replace_apps_go
  cmpq $0, 3920(%r14)
  je ib_replace_apps__full
  popq %rcx
  movl %ecx, 3908(%r14)
  addq $48, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b1n1 : Program := ⸨prog|
ib_replace_apps__full:
  popq %rcx
  movl %ecx, 3908(%r14)
  subq $1, 96(%r14)
  addq $8, %rsp
  popq %r8
  popq %rcx
  popq %rdx
  popq %rsi
  popq %rdi
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp ib_replace_apps_b⸩

/-- `ib_replace_apps__wrap:` (4 instructions). -/
def b2 : Program := ⸨prog|
ib_replace_apps__wrap:
  subq $8, %rsp
  callq bw_clear
  addq $8, %rsp
  jmp ib_replace_apps__run⸩

def b2F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq⸩

/-- `ib_replace_apps_go:` (17 instructions). -/
def b3 : Program := ⸨prog|
ib_replace_apps_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $4, %al
  je ib_replace_apps_go__const
  cmpb $5, %al
  je ib_replace_apps_go__memo
  cmpb $6, %al
  je ib_replace_apps_go__memo
  cmpb $7, %al
  je ib_replace_apps_go__memo
  cmpb $8, %al
  je ib_replace_apps_go__memo
  cmpb $11, %al
  je ib_replace_apps_go__memo
  movl %edi, %eax
  retq⸩

/-- `ib_replace_apps_go__const:` (8 instructions). -/
def b4 : Program := ⸨prog|
ib_replace_apps_go__const:
  pushq %rdi
  callq ib_ph_app
  testq %rax, %rax
  je ib_replace_apps_go__keep
  movq %rax, %rdi
  callq ib_canon_sub
  testl %eax, %eax
  jne ib_replace_apps_go__cret⸩

/-- `ib_replace_apps_go__keep:` (1 instructions). -/
def b5 : Program := ⸨prog|
ib_replace_apps_go__keep:
  movl (%rsp), %eax⸩

/-- `ib_replace_apps_go__cret:` (2 instructions). -/
def b6 : Program := ⸨prog|
ib_replace_apps_go__cret:
  addq $8, %rsp
  retq⸩

/-- `ib_replace_apps_go__memo:` (11 instructions). -/
def b7 : Program := ⸨prog|
ib_replace_apps_go__memo:
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb ib_replace_apps_go__miss
  ja ib_replace_apps_go__over
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

/-- `ib_replace_apps_go__miss:` (10 instructions). -/
def b8 : Program := ⸨prog|
ib_replace_apps_go__miss:
  pushq %rdx
  pushq %rcx
  subq $8, %rsp
  cmpb $5, %al
  je ib_replace_apps_go__app
  cmpb $8, %al
  je ib_replace_apps_go__let
  cmpb $11, %al
  je ib_replace_apps_go__proj
  jmp ib_replace_apps_go__bin⸩

/-- `ib_replace_apps_go__app:` (7 instructions). -/
def b9 : Program := ⸨prog|
ib_replace_apps_go__app:
  callq ib_ph_app
  testq %rax, %rax
  je ib_replace_apps_go__appdesc
  movq %rax, %rdi
  callq ib_canon_sub
  testl %eax, %eax
  jne ib_replace_apps_go__put⸩

/-- `ib_replace_apps_go__appdesc:` (1 instructions). -/
def b10 : Program := ⸨prog|
ib_replace_apps_go__appdesc:
  movl 16(%rsp), %edi⸩

/-- `ib_replace_apps_go__bin:` (16 instructions). -/
def b11 : Program := ⸨prog|
ib_replace_apps_go__bin:
  movl 4(%r15,%rdi,4), %edi
  callq ib_replace_apps_go
  movl %eax, (%rsp)
  movl 16(%rsp), %edi
  movl 8(%r15,%rdi,4), %edi
  callq ib_replace_apps_go
  movl %eax, %esi
  movl (%rsp), %edi
  movl 16(%rsp), %eax
  movl 0(%r15,%rax,4), %eax
  cmpb $5, %al
  je ib_replace_apps_go__mkapp
  cmpb $6, %al
  je ib_replace_apps_go__mklam
  callq st_mk_pi
  jmp ib_replace_apps_go__put⸩

/-- `ib_replace_apps_go__mkapp:` (2 instructions). -/
def b12 : Program := ⸨prog|
ib_replace_apps_go__mkapp:
  callq st_mk_app
  jmp ib_replace_apps_go__put⸩

/-- `ib_replace_apps_go__mklam:` (2 instructions). -/
def b13 : Program := ⸨prog|
ib_replace_apps_go__mklam:
  callq st_mk_lam
  jmp ib_replace_apps_go__put⸩

/-- `ib_replace_apps_go__let:` (15 instructions). -/
def b14 : Program := ⸨prog|
ib_replace_apps_go__let:
  movl 8(%r15,%rdi,4), %edi
  callq ib_replace_apps_go
  movl %eax, (%rsp)
  movl 16(%rsp), %edi
  movl 12(%r15,%rdi,4), %edi
  callq ib_replace_apps_go
  movl %eax, 4(%rsp)
  movl 16(%rsp), %edi
  movl 24(%r15,%rdi,4), %edi
  callq ib_replace_apps_go
  movl %eax, %edx
  movl (%rsp), %edi
  movl 4(%rsp), %esi
  callq st_mk_let
  jmp ib_replace_apps_go__put⸩

/-- `ib_replace_apps_go__proj:` (7 instructions). -/
def b15 : Program := ⸨prog|
ib_replace_apps_go__proj:
  movl 12(%r15,%rdi,4), %edi
  callq ib_replace_apps_go
  movl %eax, %edx
  movl 16(%rsp), %eax
  movl 8(%r15,%rax,4), %edi
  movq 24(%r15,%rax,4), %rsi
  callq st_mk_proj⸩

/-- `ib_replace_apps_go__put:` (6 instructions). -/
def b16 : Program := ⸨prog|
ib_replace_apps_go__put:
  addq $8, %rsp
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def b25 : Program := ⸨prog|
ib_replace_apps_go__over:
  callq wk_look
  testl %eax, %eax
  je ib_replace_apps_go__again
  retq⸩

def b26 : Program := ⸨prog|
ib_replace_apps_go__again:
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp ib_replace_apps_go__miss⸩

/-- `ib_ph_app:` (1 instructions). -/
def b17 : Program := ⸨prog|
ib_ph_app:
  movq %r13, %rcx⸩

/-- `ib_ph_app__loop:` (15 instructions). -/
def b18 : Program := ⸨prog|
ib_ph_app__loop:
  movl 0(%r15,%rdi,4), %eax
  testq %rcx, %rcx
  je ib_ph_app__head
  cmpb $5, %al
  jne ib_ph_app__none
  movl 8(%r15,%rdi,4), %edx
  cmpb $2, 0(%r15,%rdx,4)
  jne ib_ph_app__none
  movl 8(%r15,%rdx,4), %edx
  leaq -1(%rcx), %rax
  cmpq %rax, %rdx
  jne ib_ph_app__none
  movl 4(%r15,%rdi,4), %edi
  subq $1, %rcx
  jmp ib_ph_app__loop⸩

/-- `ib_ph_app__head:` (4 instructions). -/
def b19 : Program := ⸨prog|
ib_ph_app__head:
  cmpb $4, %al
  jne ib_ph_app__none
  movq 8(%r15,%rdi,4), %rax
  retq⸩

/-- `ib_ph_app__none:` (2 instructions). -/
def b20 : Program := ⸨prog|
ib_ph_app__none:
  xorl %eax, %eax
  retq⸩

/-- `ib_canon_sub:` (5 instructions). -/
def b21 : Program := ⸨prog|
ib_canon_sub:
  movq %rdi, %rdx
  shrq $32, %rdx
  cmpl %r12d, %edx
  jne ib_canon_sub__none
  xorl %eax, %eax⸩

/-- `ib_canon_sub__find:` (6 instructions). -/
def b22 : Program := ⸨prog|
ib_canon_sub__find:
  cmpq %rbp, %rax
  jae ib_canon_sub__none
  cmpl (%rbx,%rax,4), %edi
  je ib_canon_sub__hit
  addq $1, %rax
  jmp ib_canon_sub__find⸩

/-- `ib_canon_sub__none:` (2 instructions). -/
def b23 : Program := ⸨prog|
ib_canon_sub__none:
  xorl %eax, %eax
  retq⸩

/-- `ib_canon_sub__hit:` (10 instructions). -/
def b24 : Program := ⸨prog|
ib_canon_sub__hit:
  addq %r13, %rax
  pushq %rax
  callq st_mk_lzero
  movl %eax, %edi
  callq st_mk_sort
  movl %eax, %esi
  movq (%rsp), %rdi
  callq st_mk_fvar
  addq $8, %rsp
  retq⸩

def code : Program := b0 ++ b27 ++ b1 ++ b1n1 ++ b2 ++ b2F ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b25 ++ b26 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24

end ConLecheX86.F2.Prove.F11.RappsCode
