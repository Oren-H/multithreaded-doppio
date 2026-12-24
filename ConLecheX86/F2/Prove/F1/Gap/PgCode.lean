import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.Hand.Prove.F1.PgTmplCode

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

/-- The block at `pg_line`. -/
def hEntryG : Program := ⸨prog|
pg_line:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movl %esi, %r12d
  andl $1, %r12d
  shll $8, %r12d
  xorl %r13d, %r13d⸩

/-- The block at `pg_line__t_in`. -/
def hTInG : Program := ⸨prog|
pg_line__t_in:
  cmpw $14882, 4(%rbx)
  jne pg_line__general
  cmpb $48, 6(%rbx)
  jb pg_line__general
  leaq 6(%rbx), %rdi
  movl $257, %esi
  callq ps_id
  movq %rax, 8(%rbp)
  movabsq $8879447490289672748, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__t_num
  cmpl $1701998626, 8(%rdx)
  jne pg_line__rezero
  cmpw $14882, 12(%rdx)
  jne pg_line__rezero
  cmpb $48, 14(%rdx)
  jb pg_line__rezero
  leaq 14(%rdx), %rdi
  movl $1, %esi
  callq ps_id
  movq %rax, 16(%rbp)
  movabsq $2466321620914086444, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  leaq 8(%rdx), %rdi
  leaq 24(%rbp), %rsi
  callq ps_str
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $1, 0(%rbp)
  orl $1, %r12d
  cmpb $10, 1(%rbx)
  jne pg_line__end
  leaq 2(%rbx), %rdx
  movq %rdx, 16(%rsp)
  movq 8(%rbp), %rdi
  movq 24(%rbp), %rdx
  movq 32(%rbp), %rcx
  movq 16(%rbp), %rsi
  callq pa_nstr
  jmp pg_line__ret⸩

/-- The block at `pg_line__t_num`. -/
def hTNumG : Program := ⸨prog|
pg_line__t_num:
  movabsq $8879447468831285804, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpl $975333666, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 12(%rdx)
  jb pg_line__rezero
  leaq 12(%rdx), %rdi
  callq ps_nat
  movq %rax, 24(%rbp)
  cmpl $1919951404, (%rdx)
  jne pg_line__rezero
  cmpl $975332722, 3(%rdx)
  jne pg_line__rezero
  cmpb $48, 7(%rdx)
  jb pg_line__rezero
  leaq 7(%rdx), %rdi
  movl $1, %esi
  callq ps_id
  movq %rax, 16(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $2, 0(%rbp)
  orl $1, %r12d
  cmpb $10, 1(%rbx)
  jne pg_line__end
  leaq 2(%rbx), %rdx
  movq %rdx, 16(%rsp)
  movq 8(%rbp), %rdi
  movq 24(%rbp), %rdx
  movq 16(%rbp), %rsi
  callq pa_nnum
  jmp pg_line__ret⸩

/-- The block at `pg_line__t_const`. -/
def hTConstG : Program := ⸨prog|
pg_line__t_const:
  movabsq $2478507435164334906, %rcx
  cmpq %rcx, 8(%rbx)
  jne pg_line__general
  cmpb $58, 16(%rbx)
  jne pg_line__general
  cmpb $48, 17(%rbx)
  jb pg_line__general
  leaq 17(%rbx), %rdi
  movl $1, %esi
  callq ps_id
  movq %rax, 16(%rbp)
  cmpl $1937056300, (%rdx)
  jne pg_line__rezero
  cmpw $14882, 4(%rdx)
  jne pg_line__rezero
  cmpb $91, 6(%rdx)
  jne pg_line__rezero
  leaq 6(%rdx), %rdi
  leaq 24(%rbp), %rsi
  movq 64(%r14), %rax
  movq %rax, 32(%rsp)
  movl $2, %edx
  callq pi_natlist
  cmpl $1763847293, (%rdx)
  jne pg_line__rezero_f
  cmpw $8805, 4(%rdx)
  jne pg_line__rezero_f
  cmpb $58, 6(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 7(%rdx)
  jb pg_line__rezero_f
  leaq 7(%rdx), %rdi
  movl $259, %esi
  callq ps_id
  cmpb $125, (%rdx)
  jne pg_line__rezero_f
  movq %rax, 8(%rbp)
  movq %rdx, %rbx
  movq $9, 0(%rbp)
  orl $3, %r12d
  cmpb $10, 1(%rbx)
  jne pg_line__end
  leaq 2(%rbx), %rdx
  movq %rdx, 16(%rsp)
  movq 8(%rbp), %rdi
  movq 24(%rbp), %rdx
  movq 32(%rbp), %rcx
  movq 16(%rbp), %rsi
  callq pa_const
  jmp pg_line__ret⸩

/-- The block at `pg_line__t_thm`. -/
def hTThmG : Program := ⸨prog|
pg_line__t_thm:
  cmpl $1819042082, 8(%rbx)
  jne pg_line__general
  cmpw $14882, 12(%rbx)
  jne pg_line__general
  cmpb $91, 14(%rbx)
  jne pg_line__general
  leaq 14(%rbx), %rdi
  movq %rsp, %rsi
  movq 64(%r14), %rax
  movq %rax, 32(%rsp)
  movl $1, %edx
  callq pi_natlist
  movq (%rsp), %rax
  movq %rax, 760(%r14)
  movabsq $5795118379701117484, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  movabsq $4189037517031498064, %rcx
  cmpq %rcx, 7(%rdx)
  jne pg_line__rezero_f
  cmpb $91, 15(%rdx)
  jne pg_line__rezero_f
  leaq 15(%rdx), %rdi
  leaq 24(%rbp), %rsi
  movl $1, %edx
  callq pi_natlist
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  movl $1, %esi
  callq ps_id
  movq %rax, 16(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $19, 0(%rbp)
  jmp pg_line__end⸩

/-- The block at `pg_line__t_def`. -/
def hTDefG : Program := ⸨prog|
pg_line__t_def:
  cmpl $1819042082, 8(%rbx)
  jne pg_line__general
  cmpw $14882, 12(%rbx)
  jne pg_line__general
  cmpb $91, 14(%rbx)
  jne pg_line__general
  leaq 14(%rbx), %rdi
  movq %rsp, %rsi
  movq 64(%r14), %rax
  movq %rax, 32(%rsp)
  movl $1, %edx
  callq pi_natlist
  movq (%rsp), %rax
  movq %rax, 760(%r14)
  movabsq $2482455837174932012, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  movabsq $2478516299763838754, %rcx
  cmpq %rcx, 9(%rdx)
  je pg_line__t_def_hs
  movabsq $2483283786492698914, %rcx
  cmpq %rcx, 9(%rdx)
  jne pg_line__t_def_hr
  movq $1, 56(%rbp)⸩

/-- The block at `pg_line__t_def_lp`. -/
def hTDefLpG : Program := ⸨prog|
pg_line__t_def_lp:
  movabsq $5795118379701117484, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  movabsq $4189037517031498064, %rcx
  cmpq %rcx, 7(%rdx)
  jne pg_line__rezero_f
  cmpb $91, 15(%rdx)
  jne pg_line__rezero_f
  leaq 15(%rdx), %rdi
  leaq 24(%rbp), %rsi
  movl $1, %edx
  callq pi_natlist
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  movl $1, %esi
  callq ps_id
  movq %rax, 16(%rbp)
  movabsq $8751731466283721260, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpl $574235257, 7(%rdx)
  jne pg_line__rezero_f
  leaq 11(%rdx), %rdi
  leaq 72(%rbp), %rsi
  callq ps_str
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $18, 0(%rbp)
  jmp pg_line__end⸩

/-- The block at `pg_line__t_ie`. -/
def hTIeG : Program := ⸨prog|
pg_line__t_ie:
  cmpw $14882, 4(%rbx)
  jne pg_line__general
  cmpb $48, 6(%rbx)
  jb pg_line__general
  leaq 6(%rbx), %rdi
  movl $259, %esi
  callq ps_id
  movq %rax, 8(%rbp)
  movabsq $4188986969628090924, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  movabsq $4189044075680375419, %rcx
  cmpq %rcx, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 16(%rdx)
  jb pg_line__rezero
  leaq 16(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 40(%rbp)
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  movl $1, %esi
  callq ps_id
  movq %rax, 16(%rbp)
  movabsq $8098989930374373932, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpw $14882, 8(%rdx)
  jne pg_line__rezero
  cmpb $33, 10(%rdx)
  jb pg_line__rezero
  leaq 10(%rdx), %rdi
  callq pi_bool
  movq %rax, 48(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- The block at `pg_line__member`. -/
def t1G : Program := ⸨prog|
pg_line__member:
  movq %rbx, %rdi
  leaq pg_line__keys(%rip), %rsi
  movl $27, %edx
  callq pi_key
  movq %rdx, %rbx
  shlq $5, %rax
  leaq pg_line__keys(%rip), %rbp
  addq %rax, %rbp
  movq %rbx, %rdi
  callq ps_skip_ws
  cmpb $58, (%rdx)
  jne cl_reject
  leaq 1(%rdx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  movl 16(%rbp), %eax
  movl 20(%rbp), %ecx
  cmpl $1, %eax
  jne pg_line__payload
  testl $3, %r12d
  jne cl_reject
  orl %ecx, %r12d
  movq %rbx, %rdi
  leal 256(%rcx), %esi
  callq ps_id
  leaq 1280(%r14), %rsi
  movq %rax, 8(%rsi)
  jmp pg_line__rdx⸩

/-- The block at `pg_line__nat`. -/
def t4G : Program := ⸨prog|
pg_line__nat:
  movl 28(%rbp), %esi
  testl %esi, %esi
  je pg_line__num
  callq ps_id
  jmp pg_line__numd⸩

/-- The block at `pg_line__num`. -/
def t4num : Program := ⸨prog|
pg_line__num:
  callq ps_nat⸩

/-- The block at `pg_line__numd`. -/
def t4numd : Program := ⸨prog|
pg_line__numd:
  leaq 1280(%r14), %rsi
  movq %rax, 16(%rsi)
  jmp pg_line__rdx⸩

/-- The block at `pg_line__pair`. -/
def t5G : Program := ⸨prog|
pg_line__pair:
  movq %rsp, %rsi
  movl $2, %edx
  callq pi_natlist
  cmpq $2, 8(%rsp)
  jne cl_reject
  movq (%rsp), %rax
  leaq 1280(%r14), %rsi
  movq (%rax), %rcx
  movq %rcx, 16(%rsi)
  movq 8(%rax), %rcx
  movq %rcx, 24(%rsi)
  movq %rax, 760(%r14)
  jmp pg_line__rdx⸩

/-- The block at `pg_line__omem`. -/
def t13G : Program := ⸨prog|
pg_line__omem:
  movq %rbx, %rdi
  leaq 16(%rbp), %rsi
  movl (%rbp), %edx
  callq pi_key
  movq %rdx, %rbx
  shlq $5, %rax
  leaq 16(%rbp, %rax), %rax
  movq %rax, 16(%rsp)
  movl 16(%rax), %ecx
  testl %ecx, %r13d
  jne cl_reject
  orl %ecx, %r13d
  movq %rbx, %rdi
  callq ps_skip_ws
  cmpb $58, (%rdx)
  jne cl_reject
  leaq 1(%rdx), %rdi
  callq ps_skip_ws
  movq %rdx, %rdi
  movq 16(%rsp), %rax
  movl 24(%rax), %esi
  leaq 1280(%r14), %rcx
  addq %rcx, %rsi
  movl 28(%rax), %edx
  movl 20(%rax), %eax
  cmpl $1, %eax
  je pg_line__onat
  cmpl $2, %eax
  je pg_line__obool
  cmpl $3, %eax
  je pg_line__olist
  cmpl $4, %eax
  je pg_line__ostr
  cmpl $5, %eax
  je pg_line__obinfo
  cmpl $6, %eax
  je pg_line__ohints
  movq %rsp, %rsi
  callq pi_natlist
  movq (%rsp), %rax
  movq %rax, 760(%r14)
  jmp pg_line__oafter⸩

/-- The block at `pg_line__onat`. -/
def t14G : Program := ⸨prog|
pg_line__onat:
  movl %edx, %esi
  testl %edx, %edx
  je pg_line__onum
  callq ps_id
  jmp pg_line__ostore⸩

/-- The block at `pg_line__onum`. -/
def t14num : Program := ⸨prog|
pg_line__onum:
  callq ps_nat
  jmp pg_line__ostore⸩

/-- The block at `pg_line__class`. -/
def t26G : Program := ⸨prog|
pg_line__class:
  movl %r12d, %edx
  andl $3, %edx
  cmpl %ecx, %edx
  jne cl_reject
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  cmpb $10, (%rdx)
  jne cl_reject
  addq $1, %rdx
  movq %rdx, 16(%rsp)
  leaq 1280(%r14), %rsi
  movq 0(%rsi), %rax
  cmpq $23, %rax
  je pg_line__hdr
  testl $256, %r12d
  jne cl_reject
  cmpq $17, %rax
  jb pg_line__expr
  cmpq $24, %rax
  je pg_line__expr
  movq %rsi, %rdi
  cmpq $22, %rax
  je pg_line__aind
  callq pa_decl
  jmp pg_line__ret⸩

/-- The blocks from `pg_line__member` on. -/
def tail : Program := t1G ++ t2 ++ t3 ++ t4G ++ t4num ++ t4numd ++ t5G ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13G ++ t14G ++ t14num ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26G ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34 ++ t35 ++ t36 ++ t37 ++ t38 ++ t39 ++ t40 ++ t41 ++ t42 ++ t43 ++ t44 ++ t46 ++ t47

/-- The blocks before `pg_line__member`. -/
def head : Program := hEntryG ++ hZero ++ hTInG ++ hTNumG ++ hTConstG ++ hTThmG ++ hTDefG ++ hTDefHs ++ hTDefHr ++ hTDefLpG ++ hTIeG ++ hRezeroF ++ hRezero ++ hGeneral

/-- `pg_line`. -/
def code : Program := hEntryG ++ hZero ++ hTInG ++ hTNumG ++ hTConstG ++ hTThmG ++ hTDefG ++ hTDefHs ++ hTDefHr ++ hTDefLpG ++ hTIeG ++ hRezeroF ++ hRezero ++ hGeneral ++ t1G ++ t2 ++ t3 ++ t4G ++ t4num ++ t4numd ++ t5G ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13G ++ t14G ++ t14num ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26G ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34 ++ t35 ++ t36 ++ t37 ++ t38 ++ t39 ++ t40 ++ t41 ++ t42 ++ t43 ++ t44 ++ t46 ++ t47

theorem code_eq_head_tail : code = head ++ tail := by
  simp only [code, head, tail, List.append_assoc]

/-- The placement of `tail` inside a placement of `code`. -/
theorem tail_of_code [XHost] {k : Nat} (hk : XInfixAt code k) : XInfixAt tail (k + head.length) := by
  rw [code_eq_head_tail] at hk
  exact XInfixAt.append_right hk

end ConLecheX86.F2.Prove.F1.Gap.PgL
