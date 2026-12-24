import ConLecheX86.Prove.F1.PgCuts
import X86WP.Policy

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.Hand.Prove.F1.PgTmplCode

/-- The block at `pg_line__zero`. -/
def hZero : Program := ⸨prog|
pg_line__zero:
  leaq 1280(%r14), %rsi
  xorl %eax, %eax
  movq %rax, 0(%rsi)
  movq %rax, 8(%rsi)
  movq %rax, 16(%rsi)
  movq %rax, 24(%rsi)
  movq %rax, 32(%rsi)
  movq %rax, 40(%rsi)
  movq %rax, 48(%rsi)
  movq %rax, 56(%rsi)
  movq %rax, 64(%rsi)
  movq %rax, 72(%rsi)
  movq %rax, 80(%rsi)
  movq %rax, 88(%rsi)
  movq 752(%r14), %rax
  movq %rax, 760(%r14)
  testl %r13d, %r13d
  jne pg_line__general
  testl %r12d, %r12d
  jne pg_line__general
  leaq 1280(%r14), %rbp
  cmpl $1852383867, (%rbx)
  je pg_line__t_in
  movabsq $2482736212740350587, %rcx
  cmpq %rcx, (%rbx)
  je pg_line__t_const
  movabsq $8879447468613575291, %rcx
  cmpq %rcx, (%rbx)
  je pg_line__t_thm
  movabsq $8879447438497423995, %rcx
  cmpq %rcx, (%rbx)
  je pg_line__t_def
  cmpl $1701388923, (%rbx)
  je pg_line__t_ie
  jmp pg_line__general⸩

/-- The block at `pg_line__t_def_hs`. -/
def hTDefHs : Program := ⸨prog|
pg_line__t_def_hs:
  addq $17, %rdx
  jmp pg_line__t_def_lp⸩

/-- The block at `pg_line__t_def_hr`. -/
def hTDefHr : Program := ⸨prog|
pg_line__t_def_hr:
  movabsq $7020115006107820667, %rcx
  cmpq %rcx, 9(%rdx)
  jne pg_line__rezero_f
  cmpl $975336033, 16(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 20(%rdx)
  jb pg_line__rezero_f
  leaq 20(%rdx), %rdi
  callq ps_nat
  movq %rax, 64(%rbp)
  movq $2, 56(%rbp)
  cmpb $125, (%rdx)
  jne pg_line__rezero_f
  addq $1, %rdx⸩

/-- The block at `pg_line__rezero_f`. -/
def hRezeroF : Program := ⸨prog|
pg_line__rezero_f:
  movq 32(%rsp), %rax
  movq %rax, 64(%r14)⸩

/-- The block at `pg_line__rezero`. -/
def hRezero : Program := ⸨prog|
pg_line__rezero:
  movl $1, %r13d
  jmp pg_line__zero⸩

/-- The block at `pg_line__general`. -/
def hGeneral : Program := ⸨prog|
pg_line__general:
  movq %rbx, %rdi
  callq ps_skip_ws
  cmpb $123, (%rdx)
  jne cl_reject
  leaq 1(%rdx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx⸩

/-- The block at `pg_line__payload`. -/
def t2 : Program := ⸨prog|
pg_line__payload:
  leaq 1280(%r14), %rsi
  cmpq $0, 0(%rsi)
  jne cl_reject
  movq %rcx, 0(%rsi)
  movq %rbx, %rdi
  cmpl $4, %eax
  je pg_line__obj
  cmpl $2, %eax
  je pg_line__nat
  cmpl $3, %eax
  je pg_line__pair
  cmpl $5, %eax
  je pg_line__qnat
  cmpl $6, %eax
  je pg_line__strv
  cmpl $7, %eax
  je pg_line__ind
  cmpl $9, %eax
  je pg_line__bytev
  cmpb $123, (%rdi)
  jne cl_reject
  callq pg_meta
  jmp pg_line__rdx⸩

/-- The block at `pg_line__ind`. -/
def t3 : Program := ⸨prog|
pg_line__ind:
  callq pg_ind
  jmp pg_line__rdx⸩

/-- The block at `pg_line__qnat`. -/
def t6 : Program := ⸨prog|
pg_line__qnat:
  cmpb $34, (%rdi)
  jne cl_reject
  addq $1, %rdi
  leaq 1280(%r14), %rsi
  addq $16, %rsi
  callq ps_str
  testq %rax, %rax
  je cl_reject
  leaq 1280(%r14), %rsi
  movq 16(%rsi), %rcx⸩

/-- The block at `pg_line__qdig`. -/
def t7 : Program := ⸨prog|
pg_line__qdig:
  movzbl (%rcx), %r8d
  subl $48, %r8d
  cmpl $9, %r8d
  ja cl_reject
  addq $1, %rcx
  subq $1, %rax
  jne pg_line__qdig
  jmp pg_line__rdx⸩

/-- The block at `pg_line__bytev`. -/
def t8 : Program := ⸨prog|
pg_line__bytev:
  cmpb $34, (%rdi)
  jne cl_reject
  addq $1, %rdi
  leaq 1280(%r14), %rsi
  addq $16, %rsi
  callq ps_hex
  jmp pg_line__rdx⸩

/-- The block at `pg_line__strv`. -/
def t9 : Program := ⸨prog|
pg_line__strv:
  cmpb $34, (%rdi)
  jne cl_reject
  addq $1, %rdi
  leaq 1280(%r14), %rsi
  addq $16, %rsi
  callq ps_str⸩

/-- The block at `pg_line__rdx`. -/
def t10 : Program := ⸨prog|
pg_line__rdx:
  movq %rdx, %rbx⸩

/-- The block at `pg_line__after`. -/
def t11 : Program := ⸨prog|
pg_line__after:
  movq %rbx, %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  cmpb $44, (%rbx)
  jne pg_line__end
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  jmp pg_line__member⸩

/-- The block at `pg_line__obj`. -/
def t12 : Program := ⸨prog|
pg_line__obj:
  movl 24(%rbp), %eax
  leaq pg_line__desc(%rip), %rbp
  addq %rax, %rbp
  cmpb $123, (%rdi)
  jne cl_reject
  addq $1, %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  xorl %r13d, %r13d⸩

/-- The block at `pg_line__obool`. -/
def t15 : Program := ⸨prog|
pg_line__obool:
  callq pi_bool
  jmp pg_line__ostore⸩

/-- The block at `pg_line__obinfo`. -/
def t16 : Program := ⸨prog|
pg_line__obinfo:
  cmpb $34, (%rdi)
  jne cl_reject
  movq %rdi, %rbx
  addq $1, %rdi
  movq %rsp, %rsi
  callq ps_str
  movq %rbx, %rdi
  leaq pg_line__binfo(%rip), %rsi
  movl $4, %edx
  callq pi_key⸩

/-- The block at `pg_line__ostore`. -/
def t17 : Program := ⸨prog|
pg_line__ostore:
  movq 16(%rsp), %rcx
  movl 24(%rcx), %ecx
  leaq 1280(%r14), %rsi
  movq %rax, (%rsi,%rcx)
  jmp pg_line__oafter⸩

/-- The block at `pg_line__olist`. -/
def t18 : Program := ⸨prog|
pg_line__olist:
  callq pi_natlist
  jmp pg_line__oafter⸩

/-- The block at `pg_line__ostr`. -/
def t19 : Program := ⸨prog|
pg_line__ostr:
  cmpb $34, (%rdi)
  jne cl_reject
  addq $1, %rdi
  movq %rdi, 24(%rsp)
  callq ps_str
  jmp pg_line__oafter⸩

/-- The block at `pg_line__ohints`. -/
def t20 : Program := ⸨prog|
pg_line__ohints:
  cmpb $34, (%rdi)
  jne pg_line__ohobj
  movq %rdi, %rbx
  addq $1, %rdi
  movq %rsp, %rsi
  callq ps_str
  movq %rbx, %rdi
  leaq pg_line__hstr(%rip), %rsi
  movl $2, %edx
  callq pi_key
  leaq 1280(%r14), %rsi
  movq %rax, 56(%rsi)
  jmp pg_line__oafter⸩

/-- The block at `pg_line__ohobj`. -/
def t21 : Program := ⸨prog|
pg_line__ohobj:
  cmpb $123, (%rdi)
  jne cl_reject
  addq $1, %rdi
  callq ps_skip_ws
  movq %rdx, %rdi
  leaq pg_line__hreg(%rip), %rsi
  movl $1, %edx
  callq pi_key
  movq %rdx, %rdi
  callq ps_skip_ws
  cmpb $58, (%rdx)
  jne cl_reject
  leaq 1(%rdx), %rdi
  callq ps_skip_ws
  movq %rdx, %rdi
  callq ps_nat
  leaq 1280(%r14), %rsi
  movq $2, 56(%rsi)
  movq %rax, 64(%rsi)
  movq %rdx, %rdi
  callq ps_skip_ws
  cmpb $125, (%rdx)
  jne cl_reject
  addq $1, %rdx⸩

/-- The block at `pg_line__oafter`. -/
def t22 : Program := ⸨prog|
pg_line__oafter:
  movq %rdx, %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  cmpb $44, (%rbx)
  jne pg_line__oend
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  jmp pg_line__omem⸩

/-- The block at `pg_line__oend`. -/
def t23 : Program := ⸨prog|
pg_line__oend:
  cmpb $125, (%rbx)
  jne cl_reject
  movl 4(%rbp), %ecx
  movl %r13d, %eax
  andl %ecx, %eax
  cmpl %ecx, %eax
  jne cl_reject
  addq $1, %rbx
  leaq 1280(%r14), %rsi
  cmpq $18, 0(%rsi)
  jne pg_line__after
  testl $2, %r13d
  jne pg_line__redo
  movq $2, 56(%rsi)
  jmp pg_line__after⸩

/-- The block at `pg_line__redo`. -/
def t24 : Program := ⸨prog|
pg_line__redo:
  movq 24(%rsp), %rdi
  addq $72, %rsi
  callq ps_str
  jmp pg_line__after⸩

/-- The block at `pg_line__end`. -/
def t25 : Program := ⸨prog|
pg_line__end:
  cmpb $125, (%rbx)
  jne cl_reject
  leaq 1280(%r14), %rsi
  movq 0(%rsi), %rax
  testq %rax, %rax
  je cl_reject
  movl $1, %ecx
  cmpq $3, %rax
  jb pg_line__class
  movl $2, %ecx
  cmpq $7, %rax
  jb pg_line__class
  movl $3, %ecx
  cmpq $17, %rax
  jb pg_line__class
  cmpq $24, %rax
  je pg_line__class
  xorl %ecx, %ecx⸩

/-- The block at `pg_line__aind`. -/
def t27 : Program := ⸨prog|
pg_line__aind:
  callq pa_ind
  jmp pg_line__ret⸩

/-- The block at `pg_line__expr`. -/
def t28 : Program := ⸨prog|
pg_line__expr:
  movq 8(%rsi), %rdi
  movq 24(%rsi), %rdx
  movq 32(%rsi), %rcx
  movq 40(%rsi), %r8
  movq 48(%rsi), %r9
  movq 16(%rsi), %rsi
  cmpq $10, %rax
  je pg_line__a_app
  cmpq $12, %rax
  je pg_line__a_pi
  cmpq $11, %rax
  je pg_line__a_lam
  cmpq $9, %rax
  je pg_line__a_const
  cmpq $1, %rax
  je pg_line__a_nstr
  cmpq $2, %rax
  je pg_line__a_nnum
  cmpq $3, %rax
  je pg_line__a_lsucc
  cmpq $4, %rax
  je pg_line__a_lmax
  cmpq $5, %rax
  je pg_line__a_limax
  cmpq $6, %rax
  je pg_line__a_lparam
  cmpq $7, %rax
  je pg_line__a_bvar
  cmpq $8, %rax
  je pg_line__a_sort
  cmpq $13, %rax
  je pg_line__a_let
  cmpq $14, %rax
  je pg_line__a_proj
  cmpq $15, %rax
  je pg_line__a_natval
  cmpq $24, %rax
  je pg_line__a_byteval
  callq pa_strval
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_app`. -/
def t29 : Program := ⸨prog|
pg_line__a_app:
  callq pa_app
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_pi`. -/
def t30 : Program := ⸨prog|
pg_line__a_pi:
  callq pa_pi
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_lam`. -/
def t31 : Program := ⸨prog|
pg_line__a_lam:
  callq pa_lam
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_const`. -/
def t32 : Program := ⸨prog|
pg_line__a_const:
  callq pa_const
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_nstr`. -/
def t33 : Program := ⸨prog|
pg_line__a_nstr:
  callq pa_nstr
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_nnum`. -/
def t34 : Program := ⸨prog|
pg_line__a_nnum:
  callq pa_nnum
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_lsucc`. -/
def t35 : Program := ⸨prog|
pg_line__a_lsucc:
  callq pa_lsucc
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_lmax`. -/
def t36 : Program := ⸨prog|
pg_line__a_lmax:
  callq pa_lmax
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_limax`. -/
def t37 : Program := ⸨prog|
pg_line__a_limax:
  callq pa_limax
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_lparam`. -/
def t38 : Program := ⸨prog|
pg_line__a_lparam:
  callq pa_lparam
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_bvar`. -/
def t39 : Program := ⸨prog|
pg_line__a_bvar:
  callq pa_bvar
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_sort`. -/
def t40 : Program := ⸨prog|
pg_line__a_sort:
  callq pa_sort
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_let`. -/
def t41 : Program := ⸨prog|
pg_line__a_let:
  callq pa_let
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_proj`. -/
def t42 : Program := ⸨prog|
pg_line__a_proj:
  callq pa_proj
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_natval`. -/
def t43 : Program := ⸨prog|
pg_line__a_natval:
  callq pa_natval
  jmp pg_line__ret⸩

/-- The block at `pg_line__a_byteval`. -/
def t44 : Program := ⸨prog|
pg_line__a_byteval:
  callq pa_byteval
  jmp pg_line__ret⸩

/-- The block at `pg_line__hdr`. -/
def t46 : Program := ⸨prog|
pg_line__hdr:
  testl $256, %r12d
  je cl_reject⸩

/-- The block at `pg_line__ret`. -/
def t47 : Program := ⸨prog|
pg_line__ret:
  movq 16(%rsp), %rdx
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

end ConLecheX86.Hand.Prove.F1.PgTmplCode
