import ConLecheX86.Prove.F1.PgCuts
import X86WP.Policy

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.Hand.Prove.F1.PgTmplCode

/-- The block at `pg_line`. -/
def hEntry : Program := ⸨prog|
pg_line:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movl %esi, %r12d
  andl $3, %r12d
  shll $8, %r12d
  xorl %r13d, %r13d⸩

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

/-- The block at `pg_line__t_in`. -/
def hTIn : Program := ⸨prog|
pg_line__t_in:
  cmpw $14882, 4(%rbx)
  jne pg_line__general
  cmpb $48, 6(%rbx)
  jb pg_line__general
  leaq 6(%rbx), %rdi
  callq ps_nat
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
  callq ps_nat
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
def hTNum : Program := ⸨prog|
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
  callq ps_nat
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
def hTConst : Program := ⸨prog|
pg_line__t_const:
  movabsq $2478507435164334906, %rcx
  cmpq %rcx, 8(%rbx)
  jne pg_line__general
  cmpb $58, 16(%rbx)
  jne pg_line__general
  cmpb $48, 17(%rbx)
  jb pg_line__general
  leaq 17(%rbx), %rdi
  callq ps_nat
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
  callq ps_nat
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
def hTThm : Program := ⸨prog|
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
  callq pi_natlist
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 16(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $19, 0(%rbp)
  jmp pg_line__end⸩

/-- The block at `pg_line__t_def`. -/
def hTDef : Program := ⸨prog|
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

/-- The block at `pg_line__t_def_lp`. -/
def hTDefLp : Program := ⸨prog|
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
  callq pi_natlist
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  callq ps_nat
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
  callq ps_nat
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $18, 0(%rbp)
  jmp pg_line__end⸩

/-- The block at `pg_line__t_ie`. -/
def hTIe : Program := ⸨prog|
pg_line__t_ie:
  cmpw $14882, 4(%rbx)
  jne pg_line__general
  cmpb $48, 6(%rbx)
  jb pg_line__general
  leaq 6(%rbx), %rdi
  callq ps_nat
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
  callq ps_nat
  movq %rax, 40(%rbp)
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  callq ps_nat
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
  callq ps_nat
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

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

/-- The block at `pg_line__member`. -/
def t1 : Program := ⸨prog|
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
  callq ps_nat
  leaq 1280(%r14), %rsi
  movq %rax, 8(%rsi)
  jmp pg_line__rdx⸩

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

/-- The block at `pg_line__nat`. -/
def t4 : Program := ⸨prog|
pg_line__nat:
  callq ps_nat
  leaq 1280(%r14), %rsi
  movq %rax, 16(%rsi)
  jmp pg_line__rdx⸩

/-- The block at `pg_line__pair`. -/
def t5 : Program := ⸨prog|
pg_line__pair:
  movq %rsp, %rsi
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

/-- The block at `pg_line__omem`. -/
def t13 : Program := ⸨prog|
pg_line__omem:
  movq %rbx, %rdi
  leaq 16(%rbp), %rsi
  movl (%rbp), %edx
  callq pi_key
  movq %rdx, %rbx
  shlq $5, %rax
  leaq 16(%rbp,%rax), %rax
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
def t14 : Program := ⸨prog|
pg_line__onat:
  callq ps_nat
  jmp pg_line__ostore⸩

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

/-- The block at `pg_line__class`. -/
def t26 : Program := ⸨prog|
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
  testl $768, %r12d
  jne pg_line__bits
  cmpq $17, %rax
  jb pg_line__expr
  cmpq $24, %rax
  je pg_line__expr
  movq %rsi, %rdi
  cmpq $22, %rax
  je pg_line__aind
  callq pa_decl
  jmp pg_line__ret⸩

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

/-- The block at `pg_line__bits`. -/
def t45 : Program := ⸨prog|
pg_line__bits:
  testl $256, %r12d
  jne cl_reject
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

/-- The blocks from `pg_line__member` on. -/
def tail : Program := t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34 ++ t35 ++ t36 ++ t37 ++ t38 ++ t39 ++ t40 ++ t41 ++ t42 ++ t43 ++ t44 ++ t45 ++ t46 ++ t47

/-- The blocks before `pg_line__member`. -/
def head : Program := hEntry ++ hZero ++ hTIn ++ hTNum ++ hTConst ++ hTThm ++ hTDef ++ hTDefHs ++ hTDefHr ++ hTDefLp ++ hTIe ++ hRezeroF ++ hRezero ++ hGeneral

/-- `pg_line`'s code: the head blocks, then the blocks from `pg_line__member` on. -/
def code : Program := hEntry ++ hZero ++ hTIn ++ hTNum ++ hTConst ++ hTThm ++ hTDef ++ hTDefHs ++ hTDefHr ++ hTDefLp ++ hTIe ++ hRezeroF ++ hRezero ++ hGeneral ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34 ++ t35 ++ t36 ++ t37 ++ t38 ++ t39 ++ t40 ++ t41 ++ t42 ++ t43 ++ t44 ++ t45 ++ t46 ++ t47

theorem code_eq_head_tail : code = head ++ tail := by
  simp only [code, head, tail, List.append_assoc]

/-- The placement of `tail` inside a placement of `code`. -/
theorem tail_of_code [XHost] {k : Nat} (hk : XInfixAt code k) : XInfixAt tail (k + head.length) := by
  rw [code_eq_head_tail] at hk
  exact XInfixAt.append_right hk

end ConLecheX86.Hand.Prove.F1.PgTmplCode
