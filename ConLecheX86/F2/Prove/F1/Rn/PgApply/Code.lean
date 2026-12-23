import X86WP.Policy
import ConLecheX86.Prove.F1.PgCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.F2.Prove.F1.Rn.PgApply

/-- The block at `pg_apply`. -/
def a1 : Program := ⸨prog|
pg_apply:
  subq $8, %rsp
  movq %rdi, %rsi
  movq 0(%rsi), %rax
  cmpq $17, %rax
  jb pg_apply__expr
  cmpq $24, %rax
  je pg_apply__expr
  cmpq $22, %rax
  je pg_apply__aind
  callq pa_decl
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__aind`. -/
def a2 : Program := ⸨prog|
pg_apply__aind:
  callq pa_ind
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__expr`. -/
def a3 : Program := ⸨prog|
pg_apply__expr:
  movq 8(%rsi), %rdi
  movq 24(%rsi), %rdx
  movq 32(%rsi), %rcx
  movq 40(%rsi), %r8
  movq 48(%rsi), %r9
  movq 16(%rsi), %rsi
  cmpq $10, %rax
  je pg_apply__a_app
  cmpq $12, %rax
  je pg_apply__a_pi
  cmpq $11, %rax
  je pg_apply__a_lam
  cmpq $9, %rax
  je pg_apply__a_const
  cmpq $1, %rax
  je pg_apply__a_nstr
  cmpq $2, %rax
  je pg_apply__a_nnum
  cmpq $3, %rax
  je pg_apply__a_lsucc
  cmpq $4, %rax
  je pg_apply__a_lmax
  cmpq $5, %rax
  je pg_apply__a_limax
  cmpq $6, %rax
  je pg_apply__a_lparam
  cmpq $7, %rax
  je pg_apply__a_bvar
  cmpq $8, %rax
  je pg_apply__a_sort
  cmpq $13, %rax
  je pg_apply__a_let
  cmpq $14, %rax
  je pg_apply__a_proj
  cmpq $15, %rax
  je pg_apply__a_natval
  cmpq $24, %rax
  je pg_apply__a_byteval
  callq pa_strval
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_app`. -/
def a4 : Program := ⸨prog|
pg_apply__a_app:
  callq pa_app
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_pi`. -/
def a5 : Program := ⸨prog|
pg_apply__a_pi:
  callq pa_pi
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_lam`. -/
def a6 : Program := ⸨prog|
pg_apply__a_lam:
  callq pa_lam
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_const`. -/
def a7 : Program := ⸨prog|
pg_apply__a_const:
  callq pa_const
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_nstr`. -/
def a8 : Program := ⸨prog|
pg_apply__a_nstr:
  callq pa_nstr
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_nnum`. -/
def a9 : Program := ⸨prog|
pg_apply__a_nnum:
  callq pa_nnum
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_lsucc`. -/
def a10 : Program := ⸨prog|
pg_apply__a_lsucc:
  callq pa_lsucc
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_lmax`. -/
def a11 : Program := ⸨prog|
pg_apply__a_lmax:
  callq pa_lmax
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_limax`. -/
def a12 : Program := ⸨prog|
pg_apply__a_limax:
  callq pa_limax
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_lparam`. -/
def a13 : Program := ⸨prog|
pg_apply__a_lparam:
  callq pa_lparam
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_bvar`. -/
def a14 : Program := ⸨prog|
pg_apply__a_bvar:
  callq pa_bvar
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_sort`. -/
def a15 : Program := ⸨prog|
pg_apply__a_sort:
  callq pa_sort
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_let`. -/
def a16 : Program := ⸨prog|
pg_apply__a_let:
  callq pa_let
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_proj`. -/
def a17 : Program := ⸨prog|
pg_apply__a_proj:
  callq pa_proj
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_natval`. -/
def a18 : Program := ⸨prog|
pg_apply__a_natval:
  callq pa_natval
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__a_byteval`. -/
def a19 : Program := ⸨prog|
pg_apply__a_byteval:
  callq pa_byteval
  jmp pg_apply__ret⸩

/-- The block at `pg_apply__ret`. -/
def a20 : Program := ⸨prog|
pg_apply__ret:
  addq $8, %rsp
  retq⸩

/-- The whole routine. -/
def code : Program := a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11 ++ a12 ++ a13 ++ a14 ++ a15 ++ a16 ++ a17 ++ a18 ++ a19 ++ a20

end ConLecheX86.F2.Prove.F1.Rn.PgApply
