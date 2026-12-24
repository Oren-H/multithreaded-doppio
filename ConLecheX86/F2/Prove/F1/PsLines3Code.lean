import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- `ps_lines__app_re:` (2 instructions). -/
def c_app_re : Program := ⸨prog|
ps_lines__app_re:
  cmpl 2425088(%r14), %r10d
  je ps_lines__x_go⸩

/-- `ps_lines__x_set:` (7 instructions). -/
def c_x_set : Program := ⸨prog|
ps_lines__x_set:
  cmpl $0, %r10d
  jg ps_lines__z_nine
  cmpl $-2, %r10d
  jl ps_lines__app_on
  movl %r10d, 2425088(%r14)
  movq 2425232(%r14,%r10,8), %rax
  movq %rax, 2425120(%r14)⸩

/-- `ps_lines__x_go:` (11 instructions). -/
def c_x_go : Program := ⸨prog|
ps_lines__x_go:
  movabsq $4189024344361564986, %rcx
  cmpq %rcx, 6(%rbx)
  jne ps_lines__gen
  leaq 3(%r11), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__app_on
  subq $20, 24(%rsp)
  jl ps_lines__x_noroom
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  jmp ps_lines__x_on⸩

/-- `ps_lines__x_noroom:` (2 instructions). -/
def c_x_noroom : Program := ⸨prog|
ps_lines__x_noroom:
  movq $0, 24(%rsp)
  jmp ps_lines__app_on⸩

/-- `ps_lines__x_arg:` (31 instructions). -/
def c_x_arg : Program := ⸨prog|
ps_lines__x_arg:
  cmpb $44, (%rdx)
  jne ps_lines__x_tab
  movq 14(%rbx,%r10), %rsi
  xorq 2425120(%r14), %rsi
  cmpb $48, 14(%rbx)
  je ps_lines__x_slow
  movq 2425128(%r14), %rcx
  addq %rsi, %rcx
  orq %rsi, %rcx
  andq 2425136(%r14), %rcx
  jne ps_lines__x_tab
  imulq $2561, %rsi, %rsi
  shrq $8, %rsi
  andq 2425144(%r14), %rsi
  imulq $6553601, %rsi, %rsi
  shrq $16, %rsi
  andq 2425152(%r14), %rsi
  imulq 2425160(%r14), %rsi
  shrq $32, %rsi
  cmpq %r9, %rsi
  jae ps_lines__x_gen
  movl -536868800(%r8,%rsi,4), %ecx
  movl (%r8,%rsi,4), %esi
  cmpq %r12, 6(%rdx,%r10)
  jne ps_lines__x_fnum2
  movq (%rdx), %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__x_fnum2
  jmp ps_lines_more__x_prev
  xorl %eax, %eax
  retq⸩

/-- `ps_lines__x_tab:` (9 instructions). -/
def c_x_tab : Program := ⸨prog|
ps_lines__x_tab:
  movq 14(%rbx), %rax
  movabsq $-7046029254386353131, %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2097152(%r14,%rcx,8), %rax
  jne ps_lines_more__x_short
  movl 2129924(%r14,%rcx,8), %edx
  movl 2129920(%r14,%rcx,8), %esi
  movl 3112960(%r14,%rcx,4), %ecx⸩

def c_x_tabin : Program := ⸨prog|
ps_lines__x_tab_in:
  leaq 14(%rbx,%rdx), %rdx
  movq (%rdx), %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__x_fnum2
  cmpq %r12, 6(%rdx,%r10)
  jne ps_lines__x_fnum2
  jmp ps_lines_more__x_prev
  xorl %eax, %eax
  retq⸩

/-- `ps_lines__x_on:` (29 instructions). -/
def c_x_on : Program := ⸨prog|
ps_lines__x_on:
  leaq 22(%rbx,%r10), %rdx
  cmpq %r12, 14(%rbx,%r10)
  jne ps_lines__x_arg
  movl %r11d, %esi
  movq (%rdx), %rax
  xorq 0(%rsp), %rax
  shlq $16, %rax
  jne ps_lines__x_ffar
  movq 6(%rdx,%r10), %rdi
  xorq 2425120(%r14), %rdi
  cmpb $48, 6(%rdx)
  je ps_lines__x_slow
  movq 2425128(%r14), %rcx
  addq %rdi, %rcx
  orq %rdi, %rcx
  andq 2425136(%r14), %rcx
  jne ps_lines__x_fshort1
  imulq $2561, %rdi, %rdi
  shrq $8, %rdi
  andq 2425144(%r14), %rdi
  imulq $6553601, %rdi, %rdi
  shrq $16, %rdi
  andq 2425152(%r14), %rdi
  imulq 2425160(%r14), %rdi
  shrq $32, %rdi
  cmpq %r9, %rdi
  jae ps_lines__x_gen
  movl -536868800(%r8,%rdi,4), %ecx
  movl (%r8,%rdi,4), %edi⸩

/-- `ps_lines__x_ie1:` (13 instructions). -/
def c_x_ie1 : Program := ⸨prog|
ps_lines__x_ie1:
  orl -536868804(%r8,%r9,4), %ecx
  movl %ecx, -536868800(%r8,%r9,4)
  cmpq %rbp, 14(%rdx,%r10)
  jne ps_lines__x_out
  cmpq %r13, 21(%rdx,%r10,2)
  jne ps_lines__x_out
  movq 29(%rdx,%r10,2), %rax
  cmpq 2425168(%r14), %rax
  jne ps_lines__x_end
  movq 37(%rdx,%r10,2), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__x_end_old
  leaq 31(%rdx,%r10,2), %rbx⸩

/-- `ps_lines__x_mk:` (25 instructions). -/
def c_x_mk : Program := ⸨prog|
ps_lines__x_mk:
  movl %edi, 16(%r15,%r11,4)
  movl %esi, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__x_on⸩

/-- `ps_lines__x_wrap:` (11 instructions). -/
def c_x_wrap : Program := ⸨prog|
ps_lines__x_wrap:
  movq %r13, %rcx
  shrq $48, %rcx
  cmpb $57, %cl
  je ps_lines__x_carry
  addq 2425112(%r14), %r13
  subq $20, 24(%rsp)
  jge ps_lines__x_on
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__x_noroom⸩

/-- `ps_lines__x_carry:` (6 instructions). -/
def c_x_carry : Program := ⸨prog|
ps_lines__x_carry:
  movabsq $72057594037927936, %rcx
  subq %rcx, %r13
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__carry⸩

/-- `ps_lines__x_fnum2:` (26 instructions). -/
def c_x_fnum2 : Program := ⸨prog|
ps_lines__x_fnum2:
  movl %ecx, -536868800(%r8,%r9,4)
  movq (%rdx), %rax
  xorq 0(%rsp), %rax
  shlq $16, %rax
  jne ps_lines__x_ffar2
  movq 6(%rdx,%r10), %rdi
  xorq 2425120(%r14), %rdi
  cmpb $48, 6(%rdx)
  je ps_lines__x_slow
  movq 2425128(%r14), %rcx
  addq %rdi, %rcx
  orq %rdi, %rcx
  andq 2425136(%r14), %rcx
  jne ps_lines__x_fshort2
  imulq $2561, %rdi, %rdi
  shrq $8, %rdi
  andq 2425144(%r14), %rdi
  imulq $6553601, %rdi, %rdi
  shrq $16, %rdi
  andq 2425152(%r14), %rdi
  imulq 2425160(%r14), %rdi
  shrq $32, %rdi
  cmpq %r9, %rdi
  jae ps_lines__x_gen
  movl -536868800(%r8,%rdi,4), %ecx
  movl (%r8,%rdi,4), %edi⸩

/-- `ps_lines__x_ie2:` (12 instructions). -/
def c_x_ie2 : Program := ⸨prog|
ps_lines__x_ie2:
  orl %ecx, -536868800(%r8,%r9,4)
  cmpq %rbp, 14(%rdx,%r10)
  jne ps_lines__x_out
  cmpq %r13, 21(%rdx,%r10,2)
  jne ps_lines__x_out
  movq 29(%rdx,%r10,2), %rax
  cmpq 2425168(%r14), %rax
  jne ps_lines__x_end
  movq 37(%rdx,%r10,2), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__x_end_old
  leaq 31(%rdx,%r10,2), %rbx⸩

/-- `ps_lines__x_any:` (8 instructions). -/
def c_x_any : Program := ⸨prog|
ps_lines__x_any:
  movl %edi, %eax
  cmpl %esi, %eax
  cmovbl %esi, %eax
  cmpl %r11d, %eax
  je ps_lines__x_mk
  jmp ps_lines_more__x_look
  xorl %eax, %eax
  xorl %eax, %eax⸩

/-- `ps_lines__x_nmade:` (9 instructions). -/
def c_x_nmade : Program := ⸨prog|
ps_lines__x_nmade:
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__x_on
  jmp ps_lines__x_wrap⸩

/-- `ps_lines__x_nfar:` (9 instructions). -/
def c_x_nfar : Program := ⸨prog|
ps_lines__x_nfar:
  cmpl $256, %ecx
  ja ps_lines__x_non
  movabsq $11400714819323198485, %rax
  imulq %rax, %r11
  movq %r11, %rax
  cmpl $248, %ecx
  jb ps_lines__x_nfarw
  mulq 144(%r14)
  jmp ps_lines__x_nlook⸩

/-- `ps_lines__x_nfarw:` (2 instructions). -/
def c_x_nfarw : Program := ⸨prog|
ps_lines__x_nfarw:
  mulq 2320(%r14)
  jmp ps_lines__x_nlook⸩

/-- `ps_lines__x_nfirst:` (3 instructions). -/
def c_x_nfirst : Program := ⸨prog|
ps_lines__x_nfirst:
  movl %r11d, 20(%rsp)
  movq %r9, %r11
  movl $260, %ecx⸩

/-- `ps_lines__x_nsame:` (5 instructions). -/
def c_x_nsame : Program := ⸨prog|
ps_lines__x_nsame:
  cmpq %r9, 4(%r15,%rax,4)
  je ps_lines__x_found
  subl $1, %ecx
  testb $3, %cl
  je ps_lines__x_nfar⸩

/-- `ps_lines__x_non:` (2 instructions). -/
def c_x_non : Program := ⸨prog|
ps_lines__x_non:
  addq $1, %rdx
  andq 2304(%r14), %rdx⸩

/-- `ps_lines__x_nlook:` (5 instructions). -/
def c_x_nlook : Program := ⸨prog|
ps_lines__x_nlook:
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__x_nsame
  movl 20(%rsp), %r11d
  jmp ps_lines__x_nmiss⸩

/-- `ps_lines__x_nold:` (6 instructions). -/
def c_x_nold : Program := ⸨prog|
ps_lines__x_nold:
  movq %r9, 1064(%r14)
  movq %rsi, %r9
  shlq $32, %r9
  orq %rdi, %r9
  cmpq %r9, 4(%r15,%rax,4)
  je ps_lines__x_nbeh⸩

/-- `ps_lines__x_ntab:` (7 instructions). -/
def c_x_ntab : Program := ⸨prog|
ps_lines__x_ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__x_nfirst⸩

/-- `ps_lines__x_nmiss:` (21 instructions). -/
def c_x_nmiss : Program := ⸨prog|
ps_lines__x_nmiss:
  addq $3, %r11
  movl %r11d, (%r8,%rdx,4)
  movq %r9, 4(%r15,%r11,4)
  subq $1, 152(%r14)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 0(%r15,%r11,4)
  jmp ps_lines__x_nmade⸩

/-- `ps_lines__x_nbeh:` (7 instructions). -/
def c_x_nbeh : Program := ⸨prog|
ps_lines__x_nbeh:
  movzbl -12(%r15,%rax,4), %ecx
  subl $5, %ecx
  cmpl $2, %ecx
  ja ps_lines__x_ntab
  cmpb $5, 0(%r15,%rax,4)
  jne ps_lines__x_ntab
  movl %r11d, 20(%rsp)⸩

/-- `ps_lines__x_found:` (9 instructions). -/
def c_x_found : Program := ⸨prog|
ps_lines__x_found:
  movl 20(%rsp), %ecx
  leaq 3(%rcx), %rcx
  movq %rcx, 72(%r14)
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  movl %eax, (%r8,%r9,4)
  addq $1, 1064(%r14)
  movl %eax, %r11d
  jmp ps_lines__step⸩

/-- `ps_lines__x_fshort1:` (25 instructions). -/
def c_x_fshort1 : Program := ⸨prog|
ps_lines__x_fshort1:
  movq %rcx, %rax
  negq %rax
  andq %rax, %rcx
  bsrq %rcx, %rcx
  shrl $3, %ecx
  addl %r10d, %ecx
  cmpl $1, %ecx
  jle ps_lines__x_ffar
  movq -2(%rdx,%rcx), %rdi
  xorq 2425168(%r14,%rcx,8), %rdi
  imulq $2561, %rdi, %rdi
  shrq $8, %rdi
  andq 2425144(%r14), %rdi
  imulq $6553601, %rdi, %rdi
  shrq $16, %rdi
  andq 2425152(%r14), %rdi
  imulq 2425160(%r14), %rdi
  shrq $32, %rdi
  leaq -8(%rdx,%rcx), %rdx
  subq %r10, %rdx
  cmpq %r9, %rdi
  jae ps_lines__x_gen
  movl -536868800(%r8,%rdi,4), %ecx
  movl (%r8,%rdi,4), %edi
  jmp ps_lines__x_ie1⸩

/-- `ps_lines__x_fshort2:` (25 instructions). -/
def c_x_fshort2 : Program := ⸨prog|
ps_lines__x_fshort2:
  movq %rcx, %rax
  negq %rax
  andq %rax, %rcx
  bsrq %rcx, %rcx
  shrl $3, %ecx
  addl %r10d, %ecx
  cmpl $1, %ecx
  jle ps_lines__x_ffar2
  movq -2(%rdx,%rcx), %rdi
  xorq 2425168(%r14,%rcx,8), %rdi
  imulq $2561, %rdi, %rdi
  shrq $8, %rdi
  andq 2425144(%r14), %rdi
  imulq $6553601, %rdi, %rdi
  shrq $16, %rdi
  andq 2425152(%r14), %rdi
  imulq 2425160(%r14), %rdi
  shrq $32, %rdi
  leaq -8(%rdx,%rcx), %rdx
  subq %r10, %rdx
  cmpq %r9, %rdi
  jae ps_lines__x_gen
  movl -536868800(%r8,%rdi,4), %ecx
  movl (%r8,%rdi,4), %edi
  jmp ps_lines__x_ie2⸩

/-- `ps_lines__x_ffar2:` (3 instructions). -/
def c_x_ffar2 : Program := ⸨prog|
ps_lines__x_ffar2:
  movl -536868800(%r8,%r9,4), %ecx
  movl %ecx, 4032(%r14)
  jmp ps_lines__x_ffar3⸩

/-- `ps_lines__x_ffar:` (2 instructions). -/
def c_x_ffar : Program := ⸨prog|
ps_lines__x_ffar:
  movl -536868804(%r8,%r9,4), %ecx
  movl %ecx, 4032(%r14)⸩

/-- `ps_lines__x_ffar3:` (6 instructions). -/
def c_x_ffar3 : Program := ⸨prog|
ps_lines__x_ffar3:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  leaq 14(%rbx), %rdi
  movq (%rdx), %rax
  jmp ps_lines__fnread⸩

/-- `ps_lines__x_out:` (7 instructions). -/
def c_x_out : Program := ⸨prog|
ps_lines__x_out:
  movl -536868800(%r8,%r9,4), %ecx
  movl %ecx, 4032(%r14)
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  leaq 14(%rdx,%r10), %rdx
  jmp ps_lines__app_ie⸩

/-- `ps_lines__kl:` (15 instructions). -/
def c_kl : Program := ⸨prog|
ps_lines__kl:
  cmpq %r13, 6(%rbx,%r10)
  jne ps_lines__kl_slow
  movq 14(%rbx,%r10), %rax
  cmpq 2425256(%r14), %rax
  jne ps_lines__kl_slow
  movq 22(%rbx,%r10), %rax
  cmpq 2425264(%r14), %rax
  jne ps_lines__kl_slow
  movq 30(%rbx,%r10), %rax
  cmpq 2425272(%r14), %rax
  jne ps_lines__kl_k2
  movq 38(%rbx,%r10), %rax
  cmpq 2425280(%r14), %rax
  jne ps_lines__kl_slow
  leaq 52(%rbx,%r10), %rdx⸩

/-- `ps_lines__kl_body:` (16 instructions). -/
def c_kl_body : Program := ⸨prog|
ps_lines__kl_body:
  movq -8(%rdx), %rax
  cmpq 2425288(%r14), %rax
  jne ps_lines__kl_slow
  cmpq %r12, (%rdx,%r10)
  jne ps_lines__kl_slow
  addq %r10, %rdx
  movq 8(%rdx), %rax
  cmpq 2425296(%r14), %rax
  jne ps_lines__kl_slow
  movq 16(%rdx), %rax
  movq 2425560(%r14), %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2428928(%r14,%rcx,8), %rax
  jne ps_lines__kl_nmiss
  movl 2461696(%r14,%rcx,4), %ecx⸩

/-- `ps_lines__kl_name:` (15 instructions). -/
def c_kl_name : Program := ⸨prog|
ps_lines__kl_name:
  addq %rcx, %rdx
  movq 16(%rdx), %rax
  cmpq 2425304(%r14), %rax
  jne ps_lines__kl_slow
  movq 24(%rdx), %rax
  movq 2425560(%r14), %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2097152(%r14,%rcx,8), %rax
  jne ps_lines__kl_tmiss
  movl 2129920(%r14,%rcx,8), %edi
  movl 3112960(%r14,%rcx,4), %esi
  orl -536868804(%r8,%r9,4), %esi
  movl %esi, -536868800(%r8,%r9,4)
  movl 2129924(%r14,%rcx,8), %ecx⸩

/-- `ps_lines__kl_type:` (35 instructions). -/
def c_kl_type : Program := ⸨prog|
ps_lines__kl_type:
  addq %rcx, %rdx
  cmpb $125, 24(%rdx)
  jne ps_lines__kl_slow
  movq 25(%rdx), %rax
  cmpq 2425240(%r14), %rax
  jne ps_lines__kl_app
  leaq 27(%rdx), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 6(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__kl
  jmp ps_lines__kl_wrap⸩

/-- `ps_lines__kl_app:` (34 instructions). -/
def c_kl_app : Program := ⸨prog|
ps_lines__kl_app:
  cmpq 2425168(%r14), %rax
  jne ps_lines__kl_oth
  movq 33(%rdx), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__kl_slow
  leaq 27(%rdx), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 6(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__x_on
  jmp ps_lines__x_wrap⸩

/-- `ps_lines__kl_oth:` (30 instructions). -/
def c_kl_oth : Program := ⸨prog|
ps_lines__kl_oth:
  cmpw $2685, %ax
  jne ps_lines__kl_slow
  leaq 27(%rdx), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 6(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__step⸩

/-- `ps_lines__kl_k2:` (7 instructions). -/
def c_kl_k2 : Program := ⸨prog|
ps_lines__kl_k2:
  cmpq 2425312(%r14), %rax
  jne ps_lines__kl_k3
  movq 38(%rbx,%r10), %rax
  cmpq 2425320(%r14), %rax
  jne ps_lines__kl_slow
  leaq 53(%rbx,%r10), %rdx
  jmp ps_lines__kl_body⸩

/-- `ps_lines__kl_k3:` (10 instructions). -/
def c_kl_k3 : Program := ⸨prog|
ps_lines__kl_k3:
  cmpq 2425328(%r14), %rax
  jne ps_lines__kl_k4
  movq 38(%rbx,%r10), %rax
  cmpq 2425336(%r14), %rax
  jne ps_lines__kl_slow
  movq 41(%rbx,%r10), %rax
  cmpq 2425344(%r14), %rax
  jne ps_lines__kl_slow
  leaq 57(%rbx,%r10), %rdx
  jmp ps_lines__kl_body⸩

/-- `ps_lines__kl_k4:` (10 instructions). -/
def c_kl_k4 : Program := ⸨prog|
ps_lines__kl_k4:
  cmpq 2425352(%r14), %rax
  jne ps_lines__kl_slow
  movq 38(%rbx,%r10), %rax
  cmpq 2425360(%r14), %rax
  jne ps_lines__kl_slow
  movq 43(%rbx,%r10), %rax
  cmpq 2425344(%r14), %rax
  jne ps_lines__kl_slow
  leaq 59(%rbx,%r10), %rdx
  jmp ps_lines__kl_body⸩

/-- `ps_lines__kl_nmiss:` (16 instructions). -/
def c_kl_nmiss : Program := ⸨prog|
ps_lines__kl_nmiss:
  movq %rax, %rsi
  xorq 2425232(%r14), %rsi
  movq 2425128(%r14), %rdi
  addq %rsi, %rdi
  orq %rsi, %rdi
  andq 2425136(%r14), %rdi
  je ps_lines__kl_slow
  bswapq %rdi
  bsrq %rdi, %rdi
  xorl $63, %edi
  shrl $3, %edi
  je ps_lines__kl_slow
  cmpb $48, %al
  jne ps_lines__kl_nput
  cmpl $1, %edi
  jne ps_lines__kl_slow⸩

/-- `ps_lines__kl_nput:` (4 instructions). -/
def c_kl_nput : Program := ⸨prog|
ps_lines__kl_nput:
  movq %rax, 2428928(%r14,%rcx,8)
  movl %edi, 2461696(%r14,%rcx,4)
  movl %edi, %ecx
  jmp ps_lines__kl_name⸩

/-- `ps_lines__kl_tmiss:` (30 instructions). -/
def c_kl_tmiss : Program := ⸨prog|
ps_lines__kl_tmiss:
  movq 24(%rdx,%r10), %rsi
  xorq 2425120(%r14), %rsi
  cmpb $48, 24(%rdx)
  je ps_lines__kl_slow
  movq 2425128(%r14), %rdi
  addq %rsi, %rdi
  orq %rsi, %rdi
  andq 2425136(%r14), %rdi
  jne ps_lines__kl_slow
  imulq $2561, %rsi, %rsi
  shrq $8, %rsi
  andq 2425144(%r14), %rsi
  imulq $6553601, %rsi, %rsi
  shrq $16, %rsi
  andq 2425152(%r14), %rsi
  imulq 2425160(%r14), %rsi
  shrq $32, %rsi
  cmpq %r9, %rsi
  jae ps_lines__kl_slow
  movl (%r8,%rsi,4), %edi
  movl -536868800(%r8,%rsi,4), %esi
  movl %esi, -536868800(%r8,%r9,4)
  leal 8(%r10), %esi
  cmpq %rsi, 2424888(%r14)
  jb ps_lines__kl_tput
  movq %rax, 2097152(%r14,%rcx,8)
  movl %edi, 2129920(%r14,%rcx,8)
  movl %esi, 2129924(%r14,%rcx,8)
  movl -536868800(%r8,%r9,4), %eax
  movl %eax, 3112960(%r14,%rcx,4)⸩

/-- `ps_lines__kl_tput:` (4 instructions). -/
def c_kl_tput : Program := ⸨prog|
ps_lines__kl_tput:
  movl -536868804(%r8,%r9,4), %eax
  orl %eax, -536868800(%r8,%r9,4)
  movl %esi, %ecx
  jmp ps_lines__kl_type⸩

/-- `ps_lines__kl_slow:` (4 instructions). -/
def c_kl_slow : Program := ⸨prog|
ps_lines__kl_slow:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__lam_old⸩

/-- `ps_lines__kp:` (13 instructions). -/
def c_kp : Program := ⸨prog|
ps_lines__kp:
  movq 6(%rbx), %rax
  cmpq 2425368(%r14), %rax
  jne ps_lines__kp_slow
  movq 14(%rbx), %rax
  cmpq 2425376(%r14), %rax
  jne ps_lines__kp_slow
  movq 22(%rbx), %rax
  cmpq 2425384(%r14), %rax
  jne ps_lines__kp_k2
  movq 30(%rbx), %rax
  cmpq 2425392(%r14), %rax
  jne ps_lines__kp_slow
  leaq 42(%rbx), %rdx⸩

/-- `ps_lines__kp_body:` (16 instructions). -/
def c_kp_body : Program := ⸨prog|
ps_lines__kp_body:
  movq -8(%rdx), %rax
  cmpq 2425288(%r14), %rax
  jne ps_lines__kp_slow
  cmpq %r12, (%rdx,%r10)
  jne ps_lines__kp_slow
  addq %r10, %rdx
  movq 8(%rdx), %rax
  cmpq 2425296(%r14), %rax
  jne ps_lines__kp_slow
  movq 16(%rdx), %rax
  movq 2425560(%r14), %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2428928(%r14,%rcx,8), %rax
  jne ps_lines__kp_nmiss
  movl 2461696(%r14,%rcx,4), %ecx⸩

/-- `ps_lines__kp_name:` (15 instructions). -/
def c_kp_name : Program := ⸨prog|
ps_lines__kp_name:
  addq %rcx, %rdx
  movq 16(%rdx), %rax
  cmpq 2425304(%r14), %rax
  jne ps_lines__kp_slow
  movq 24(%rdx), %rax
  movq 2425560(%r14), %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2097152(%r14,%rcx,8), %rax
  jne ps_lines__kp_tmiss
  movl 2129920(%r14,%rcx,8), %edi
  movl 3112960(%r14,%rcx,4), %esi
  orl -536868804(%r8,%r9,4), %esi
  movl %esi, -536868800(%r8,%r9,4)
  movl 2129924(%r14,%rcx,8), %ecx⸩

/-- `ps_lines__kp_type:` (37 instructions). -/
def c_kp_type : Program := ⸨prog|
ps_lines__kp_type:
  addq %rcx, %rdx
  cmpq %rbp, 24(%rdx)
  jne ps_lines__kp_slow
  cmpq %r13, 31(%rdx,%r10)
  jne ps_lines__kp_slow
  movq 39(%rdx,%r10), %rax
  cmpq 2425248(%r14), %rax
  jne ps_lines__kp_app
  leaq 41(%rdx,%r10), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__kp
  jmp ps_lines__kp_wrap⸩

/-- `ps_lines__kp_app:` (34 instructions). -/
def c_kp_app : Program := ⸨prog|
ps_lines__kp_app:
  cmpq 2425168(%r14), %rax
  jne ps_lines__kp_lam
  movq 47(%rdx,%r10), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__kp_slow
  leaq 41(%rdx,%r10), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__x_on
  jmp ps_lines__x_wrap⸩

/-- `ps_lines__kp_lam:` (31 instructions). -/
def c_kp_lam : Program := ⸨prog|
ps_lines__kp_lam:
  cmpq 2425240(%r14), %rax
  jne ps_lines__kp_oth
  leaq 41(%rdx,%r10), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__kl
  jmp ps_lines__kl_wrap⸩

/-- `ps_lines__kp_oth:` (30 instructions). -/
def c_kp_oth : Program := ⸨prog|
ps_lines__kp_oth:
  cmpw $2685, %ax
  jne ps_lines__kp_slow
  leaq 41(%rdx,%r10), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__step⸩

/-- `ps_lines__kp_k2:` (7 instructions). -/
def c_kp_k2 : Program := ⸨prog|
ps_lines__kp_k2:
  cmpq 2425400(%r14), %rax
  jne ps_lines__kp_k3
  movq 30(%rbx), %rax
  cmpq 2425408(%r14), %rax
  jne ps_lines__kp_slow
  leaq 43(%rbx), %rdx
  jmp ps_lines__kp_body⸩

/-- `ps_lines__kp_k3:` (10 instructions). -/
def c_kp_k3 : Program := ⸨prog|
ps_lines__kp_k3:
  cmpq 2425416(%r14), %rax
  jne ps_lines__kp_k4
  movq 30(%rbx), %rax
  cmpq 2425424(%r14), %rax
  jne ps_lines__kp_slow
  movq 31(%rbx), %rax
  cmpq 2425344(%r14), %rax
  jne ps_lines__kp_slow
  leaq 47(%rbx), %rdx
  jmp ps_lines__kp_body⸩

/-- `ps_lines__kp_k4:` (10 instructions). -/
def c_kp_k4 : Program := ⸨prog|
ps_lines__kp_k4:
  cmpq 2425432(%r14), %rax
  jne ps_lines__kp_slow
  movq 30(%rbx), %rax
  cmpq 2425440(%r14), %rax
  jne ps_lines__kp_slow
  movq 33(%rbx), %rax
  cmpq 2425344(%r14), %rax
  jne ps_lines__kp_slow
  leaq 49(%rbx), %rdx
  jmp ps_lines__kp_body⸩

/-- `ps_lines__kp_nmiss:` (16 instructions). -/
def c_kp_nmiss : Program := ⸨prog|
ps_lines__kp_nmiss:
  movq %rax, %rsi
  xorq 2425232(%r14), %rsi
  movq 2425128(%r14), %rdi
  addq %rsi, %rdi
  orq %rsi, %rdi
  andq 2425136(%r14), %rdi
  je ps_lines__kp_slow
  bswapq %rdi
  bsrq %rdi, %rdi
  xorl $63, %edi
  shrl $3, %edi
  je ps_lines__kp_slow
  cmpb $48, %al
  jne ps_lines__kp_nput
  cmpl $1, %edi
  jne ps_lines__kp_slow⸩

/-- `ps_lines__kp_nput:` (4 instructions). -/
def c_kp_nput : Program := ⸨prog|
ps_lines__kp_nput:
  movq %rax, 2428928(%r14,%rcx,8)
  movl %edi, 2461696(%r14,%rcx,4)
  movl %edi, %ecx
  jmp ps_lines__kp_name⸩

/-- `ps_lines__kp_tmiss:` (30 instructions). -/
def c_kp_tmiss : Program := ⸨prog|
ps_lines__kp_tmiss:
  movq 24(%rdx,%r10), %rsi
  xorq 2425120(%r14), %rsi
  cmpb $48, 24(%rdx)
  je ps_lines__kp_slow
  movq 2425128(%r14), %rdi
  addq %rsi, %rdi
  orq %rsi, %rdi
  andq 2425136(%r14), %rdi
  jne ps_lines__kp_slow
  imulq $2561, %rsi, %rsi
  shrq $8, %rsi
  andq 2425144(%r14), %rsi
  imulq $6553601, %rsi, %rsi
  shrq $16, %rsi
  andq 2425152(%r14), %rsi
  imulq 2425160(%r14), %rsi
  shrq $32, %rsi
  cmpq %r9, %rsi
  jae ps_lines__kp_slow
  movl (%r8,%rsi,4), %edi
  movl -536868800(%r8,%rsi,4), %esi
  movl %esi, -536868800(%r8,%r9,4)
  leal 8(%r10), %esi
  cmpq %rsi, 2424888(%r14)
  jb ps_lines__kp_tput
  movq %rax, 2097152(%r14,%rcx,8)
  movl %edi, 2129920(%r14,%rcx,8)
  movl %esi, 2129924(%r14,%rcx,8)
  movl -536868800(%r8,%r9,4), %eax
  movl %eax, 3112960(%r14,%rcx,4)⸩

/-- `ps_lines__kp_tput:` (4 instructions). -/
def c_kp_tput : Program := ⸨prog|
ps_lines__kp_tput:
  movl -536868804(%r8,%r9,4), %eax
  orl %eax, -536868800(%r8,%r9,4)
  movl %esi, %ecx
  jmp ps_lines__kp_type⸩

/-- `ps_lines__kp_slow:` (4 instructions). -/
def c_kp_slow : Program := ⸨prog|
ps_lines__kp_slow:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__pi_old⸩

/-- `ps_lines__kl_wrap:` (12 instructions). -/
def c_kl_wrap : Program := ⸨prog|
ps_lines__kl_wrap:
  movq %r13, %rcx
  shrq $48, %rcx
  cmpb $57, %cl
  je ps_lines__x_carry
  addq 2425112(%r14), %r13
  subq $20, 24(%rsp)
  jge ps_lines__kl
  movq $0, 24(%rsp)
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__next⸩

/-- `ps_lines__kp_wrap:` (12 instructions). -/
def c_kp_wrap : Program := ⸨prog|
ps_lines__kp_wrap:
  movq %r13, %rcx
  shrq $48, %rcx
  cmpb $57, %cl
  je ps_lines__x_carry
  addq 2425112(%r14), %r13
  subq $20, 24(%rsp)
  jge ps_lines__kp
  movq $0, 24(%rsp)
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__next⸩

/-- `ps_lines__x_end:` (34 instructions). -/
def c_x_end : Program := ⸨prog|
ps_lines__x_end:
  cmpq 2425240(%r14), %rax
  jne ps_lines__x_end_pi
  movl %edi, %eax
  cmpl %esi, %eax
  cmovbl %esi, %eax
  cmpl %r11d, %eax
  jne ps_lines__x_end_old
  leaq 31(%rdx,%r10,2), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %esi, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__kl
  jmp ps_lines__kl_wrap⸩

/-- `ps_lines__x_end_pi:` (34 instructions). -/
def c_x_end_pi : Program := ⸨prog|
ps_lines__x_end_pi:
  cmpq 2425248(%r14), %rax
  jne ps_lines__x_end_old
  movl %edi, %eax
  cmpl %esi, %eax
  cmovbl %esi, %eax
  cmpl %r11d, %eax
  jne ps_lines__x_end_old
  leaq 31(%rdx,%r10,2), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %esi, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__kp
  jmp ps_lines__kp_wrap⸩

/-- `ps_lines__x_end_old:` (9 instructions). -/
def c_x_end_old : Program := ⸨prog|
ps_lines__x_end_old:
  cmpw $2685, 29(%rdx,%r10,2)
  jne ps_lines__x_out
  movl -536868800(%r8,%r9,4), %ecx
  movl %ecx, 4032(%r14)
  leaq 31(%rdx,%r10,2), %rbx
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__app_mk⸩

/-- `ps_lines__x_gen:` (4 instructions). -/
def c_x_gen : Program := ⸨prog|
ps_lines__x_gen:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__gen⸩

/-- `ps_lines__x_slow:` (4 instructions). -/
def c_x_slow : Program := ⸨prog|
ps_lines__x_slow:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__app_on⸩

/-- `ps_lines__z_nine:` (2 instructions). -/
def c_z_nine : Program := ⸨prog|
ps_lines__z_nine:
  cmpl $1, %r10d
  jne ps_lines__app_on⸩

/-- `ps_lines__z_go:` (11 instructions). -/
def c_z_go : Program := ⸨prog|
ps_lines__z_go:
  movabsq $4189024344361564986, %rcx
  cmpq %rcx, 6(%rbx)
  jne ps_lines__gen
  leaq 3(%r11), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__app_on
  subq $20, 24(%rsp)
  jl ps_lines__z_noroom
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  jmp ps_lines__z_on⸩

/-- `ps_lines__z_noroom:` (2 instructions). -/
def c_z_noroom : Program := ⸨prog|
ps_lines__z_noroom:
  movq $0, 24(%rsp)
  jmp ps_lines__app_on⸩

/-- `ps_lines__z_arg:` (35 instructions). -/
def c_z_arg : Program := ⸨prog|
ps_lines__z_arg:
  cmpb $44, (%rdx)
  jne ps_lines__z_tab
  movq 14(%rbx,%r10), %rsi
  xorq 2425232(%r14), %rsi
  movzbl 14(%rbx), %eax
  subl $49, %eax
  cmpl $8, %eax
  ja ps_lines__z_slow
  movq 2425128(%r14), %rcx
  addq %rsi, %rcx
  orq %rsi, %rcx
  andq 2425136(%r14), %rcx
  jne ps_lines__z_tab
  imulq $2561, %rsi, %rsi
  shrq $8, %rsi
  andq 2425144(%r14), %rsi
  imulq $6553601, %rsi, %rsi
  shrq $16, %rsi
  andq 2425152(%r14), %rsi
  imulq 2425160(%r14), %rsi
  shrq $32, %rsi
  imull $100000000, %eax, %eax
  leal 100000000(%rsi,%rax), %esi
  cmpq %r9, %rsi
  jae ps_lines__z_gen
  movl -536868800(%r8,%rsi,4), %ecx
  movl (%r8,%rsi,4), %esi
  cmpq %r12, 6(%rdx,%r10)
  jne ps_lines__z_fnum2
  movq (%rdx), %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__z_fnum2
  jmp ps_lines_more__z_prev
  xorl %eax, %eax
  retq⸩

/-- `ps_lines__z_tab:` (9 instructions). -/
def c_z_tab : Program := ⸨prog|
ps_lines__z_tab:
  movq 14(%rbx), %rax
  movabsq $-7046029254386353131, %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2097152(%r14,%rcx,8), %rax
  jne ps_lines_more__z_short
  movl 2129924(%r14,%rcx,8), %edx
  movl 2129920(%r14,%rcx,8), %esi
  movl 3112960(%r14,%rcx,4), %ecx⸩

def c_z_tabin : Program := ⸨prog|
ps_lines__z_tab_in:
  leaq 14(%rbx,%rdx), %rdx
  movq (%rdx), %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__z_fnum2
  cmpq %r12, 6(%rdx,%r10)
  jne ps_lines__z_fnum2
  jmp ps_lines_more__z_prev
  xorl %eax, %eax
  retq⸩

/-- `ps_lines__z_on:` (36 instructions). -/
def c_z_on : Program := ⸨prog|
ps_lines__z_on:
  leaq 22(%rbx,%r10), %rdx
  cmpq %r12, 14(%rbx,%r10)
  jne ps_lines__z_arg
  movzbl 14(%rbx), %eax
  cmpb 15(%rsp), %al
  jne ps_lines__z_arg
  movl %r11d, %esi
  movq (%rdx), %rax
  xorq 0(%rsp), %rax
  shlq $16, %rax
  jne ps_lines__z_ffar
  movq 6(%rdx,%r10), %rdi
  xorq 2425232(%r14), %rdi
  movzbl 6(%rdx), %eax
  subl $49, %eax
  cmpl $8, %eax
  ja ps_lines__z_slow
  movq 2425128(%r14), %rcx
  addq %rdi, %rcx
  orq %rdi, %rcx
  andq 2425136(%r14), %rcx
  jne ps_lines__z_fshort1
  imulq $2561, %rdi, %rdi
  shrq $8, %rdi
  andq 2425144(%r14), %rdi
  imulq $6553601, %rdi, %rdi
  shrq $16, %rdi
  andq 2425152(%r14), %rdi
  imulq 2425160(%r14), %rdi
  shrq $32, %rdi
  imull $100000000, %eax, %eax
  leal 100000000(%rdi,%rax), %edi
  cmpq %r9, %rdi
  jae ps_lines__z_gen
  movl -536868800(%r8,%rdi,4), %ecx
  movl (%r8,%rdi,4), %edi⸩

/-- `ps_lines__z_ie1:` (13 instructions). -/
def c_z_ie1 : Program := ⸨prog|
ps_lines__z_ie1:
  orl -536868804(%r8,%r9,4), %ecx
  movl %ecx, -536868800(%r8,%r9,4)
  cmpq %rbp, 14(%rdx,%r10)
  jne ps_lines__z_out
  cmpq %r13, 21(%rdx,%r10,2)
  jne ps_lines__z_out
  movq 29(%rdx,%r10,2), %rax
  cmpq 2425168(%r14), %rax
  jne ps_lines__z_end
  movq 37(%rdx,%r10,2), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__z_end_old
  leaq 31(%rdx,%r10,2), %rbx⸩

/-- `ps_lines__z_mk:` (25 instructions). -/
def c_z_mk : Program := ⸨prog|
ps_lines__z_mk:
  movl %edi, 16(%r15,%r11,4)
  movl %esi, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__z_on⸩

/-- `ps_lines__z_wrap:` (11 instructions). -/
def c_z_wrap : Program := ⸨prog|
ps_lines__z_wrap:
  movq %r13, %rcx
  shrq $48, %rcx
  cmpb $57, %cl
  je ps_lines__z_carry
  addq 2425112(%r14), %r13
  subq $20, 24(%rsp)
  jge ps_lines__z_on
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__z_noroom⸩

/-- `ps_lines__z_carry:` (6 instructions). -/
def c_z_carry : Program := ⸨prog|
ps_lines__z_carry:
  movabsq $72057594037927936, %rcx
  subq %rcx, %r13
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__carry⸩

/-- `ps_lines__z_fnum2:` (30 instructions). -/
def c_z_fnum2 : Program := ⸨prog|
ps_lines__z_fnum2:
  movl %ecx, -536868800(%r8,%r9,4)
  movq (%rdx), %rax
  xorq 0(%rsp), %rax
  shlq $16, %rax
  jne ps_lines__z_ffar2
  movq 6(%rdx,%r10), %rdi
  xorq 2425232(%r14), %rdi
  movzbl 6(%rdx), %eax
  subl $49, %eax
  cmpl $8, %eax
  ja ps_lines__z_slow
  movq 2425128(%r14), %rcx
  addq %rdi, %rcx
  orq %rdi, %rcx
  andq 2425136(%r14), %rcx
  jne ps_lines__z_fshort2
  imulq $2561, %rdi, %rdi
  shrq $8, %rdi
  andq 2425144(%r14), %rdi
  imulq $6553601, %rdi, %rdi
  shrq $16, %rdi
  andq 2425152(%r14), %rdi
  imulq 2425160(%r14), %rdi
  shrq $32, %rdi
  imull $100000000, %eax, %eax
  leal 100000000(%rdi,%rax), %edi
  cmpq %r9, %rdi
  jae ps_lines__z_gen
  movl -536868800(%r8,%rdi,4), %ecx
  movl (%r8,%rdi,4), %edi⸩

/-- `ps_lines__z_ie2:` (12 instructions). -/
def c_z_ie2 : Program := ⸨prog|
ps_lines__z_ie2:
  orl %ecx, -536868800(%r8,%r9,4)
  cmpq %rbp, 14(%rdx,%r10)
  jne ps_lines__z_out
  cmpq %r13, 21(%rdx,%r10,2)
  jne ps_lines__z_out
  movq 29(%rdx,%r10,2), %rax
  cmpq 2425168(%r14), %rax
  jne ps_lines__z_end
  movq 37(%rdx,%r10,2), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__z_end_old
  leaq 31(%rdx,%r10,2), %rbx⸩

/-- `ps_lines__z_any:` (8 instructions). -/
def c_z_any : Program := ⸨prog|
ps_lines__z_any:
  movl %edi, %eax
  cmpl %esi, %eax
  cmovbl %esi, %eax
  cmpl %r11d, %eax
  je ps_lines__z_mk
  jmp ps_lines_more__z_look
  xorl %eax, %eax
  xorl %eax, %eax⸩

/-- `ps_lines__z_nmade:` (9 instructions). -/
def c_z_nmade : Program := ⸨prog|
ps_lines__z_nmade:
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__z_on
  jmp ps_lines__z_wrap⸩

/-- `ps_lines__z_nfar:` (9 instructions). -/
def c_z_nfar : Program := ⸨prog|
ps_lines__z_nfar:
  cmpl $256, %ecx
  ja ps_lines__z_non
  movabsq $11400714819323198485, %rax
  imulq %rax, %r11
  movq %r11, %rax
  cmpl $248, %ecx
  jb ps_lines__z_nfarw
  mulq 144(%r14)
  jmp ps_lines__z_nlook⸩

/-- `ps_lines__z_nfarw:` (2 instructions). -/
def c_z_nfarw : Program := ⸨prog|
ps_lines__z_nfarw:
  mulq 2320(%r14)
  jmp ps_lines__z_nlook⸩

/-- `ps_lines__z_nfirst:` (3 instructions). -/
def c_z_nfirst : Program := ⸨prog|
ps_lines__z_nfirst:
  movl %r11d, 20(%rsp)
  movq %r9, %r11
  movl $260, %ecx⸩

/-- `ps_lines__z_nsame:` (5 instructions). -/
def c_z_nsame : Program := ⸨prog|
ps_lines__z_nsame:
  cmpq %r9, 4(%r15,%rax,4)
  je ps_lines__z_found
  subl $1, %ecx
  testb $3, %cl
  je ps_lines__z_nfar⸩

/-- `ps_lines__z_non:` (2 instructions). -/
def c_z_non : Program := ⸨prog|
ps_lines__z_non:
  addq $1, %rdx
  andq 2304(%r14), %rdx⸩

/-- `ps_lines__z_nlook:` (5 instructions). -/
def c_z_nlook : Program := ⸨prog|
ps_lines__z_nlook:
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__z_nsame
  movl 20(%rsp), %r11d
  jmp ps_lines__z_nmiss⸩

/-- `ps_lines__z_nold:` (6 instructions). -/
def c_z_nold : Program := ⸨prog|
ps_lines__z_nold:
  movq %r9, 1064(%r14)
  movq %rsi, %r9
  shlq $32, %r9
  orq %rdi, %r9
  cmpq %r9, 4(%r15,%rax,4)
  je ps_lines__z_nbeh⸩

/-- `ps_lines__z_ntab:` (7 instructions). -/
def c_z_ntab : Program := ⸨prog|
ps_lines__z_ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__z_nfirst⸩

/-- `ps_lines__z_nmiss:` (21 instructions). -/
def c_z_nmiss : Program := ⸨prog|
ps_lines__z_nmiss:
  addq $3, %r11
  movl %r11d, (%r8,%rdx,4)
  movq %r9, 4(%r15,%r11,4)
  subq $1, 152(%r14)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 0(%r15,%r11,4)
  jmp ps_lines__z_nmade⸩

/-- `ps_lines__z_nbeh:` (7 instructions). -/
def c_z_nbeh : Program := ⸨prog|
ps_lines__z_nbeh:
  movzbl -12(%r15,%rax,4), %ecx
  subl $5, %ecx
  cmpl $2, %ecx
  ja ps_lines__z_ntab
  cmpb $5, 0(%r15,%rax,4)
  jne ps_lines__z_ntab
  movl %r11d, 20(%rsp)⸩

/-- `ps_lines__z_found:` (9 instructions). -/
def c_z_found : Program := ⸨prog|
ps_lines__z_found:
  movl 20(%rsp), %ecx
  leaq 3(%rcx), %rcx
  movq %rcx, 72(%r14)
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  movl %eax, (%r8,%r9,4)
  addq $1, 1064(%r14)
  movl %eax, %r11d
  jmp ps_lines__step⸩

/-- `ps_lines__z_fshort1:` (25 instructions). -/
def c_z_fshort1 : Program := ⸨prog|
ps_lines__z_fshort1:
  movq %rcx, %rax
  negq %rax
  andq %rax, %rcx
  bsrq %rcx, %rcx
  shrl $3, %ecx
  addl %r10d, %ecx
  cmpl $1, %ecx
  jle ps_lines__z_ffar
  movq -2(%rdx,%rcx), %rdi
  xorq 2425168(%r14,%rcx,8), %rdi
  imulq $2561, %rdi, %rdi
  shrq $8, %rdi
  andq 2425144(%r14), %rdi
  imulq $6553601, %rdi, %rdi
  shrq $16, %rdi
  andq 2425152(%r14), %rdi
  imulq 2425160(%r14), %rdi
  shrq $32, %rdi
  leaq -8(%rdx,%rcx), %rdx
  subq %r10, %rdx
  cmpq %r9, %rdi
  jae ps_lines__z_gen
  movl -536868800(%r8,%rdi,4), %ecx
  movl (%r8,%rdi,4), %edi
  jmp ps_lines__z_ie1⸩

/-- `ps_lines__z_fshort2:` (25 instructions). -/
def c_z_fshort2 : Program := ⸨prog|
ps_lines__z_fshort2:
  movq %rcx, %rax
  negq %rax
  andq %rax, %rcx
  bsrq %rcx, %rcx
  shrl $3, %ecx
  addl %r10d, %ecx
  cmpl $1, %ecx
  jle ps_lines__z_ffar2
  movq -2(%rdx,%rcx), %rdi
  xorq 2425168(%r14,%rcx,8), %rdi
  imulq $2561, %rdi, %rdi
  shrq $8, %rdi
  andq 2425144(%r14), %rdi
  imulq $6553601, %rdi, %rdi
  shrq $16, %rdi
  andq 2425152(%r14), %rdi
  imulq 2425160(%r14), %rdi
  shrq $32, %rdi
  leaq -8(%rdx,%rcx), %rdx
  subq %r10, %rdx
  cmpq %r9, %rdi
  jae ps_lines__z_gen
  movl -536868800(%r8,%rdi,4), %ecx
  movl (%r8,%rdi,4), %edi
  jmp ps_lines__z_ie2⸩

/-- `ps_lines__z_ffar2:` (3 instructions). -/
def c_z_ffar2 : Program := ⸨prog|
ps_lines__z_ffar2:
  movl -536868800(%r8,%r9,4), %ecx
  movl %ecx, 4032(%r14)
  jmp ps_lines__z_ffar3⸩

/-- `ps_lines__z_ffar:` (2 instructions). -/
def c_z_ffar : Program := ⸨prog|
ps_lines__z_ffar:
  movl -536868804(%r8,%r9,4), %ecx
  movl %ecx, 4032(%r14)⸩

/-- `ps_lines__z_ffar3:` (6 instructions). -/
def c_z_ffar3 : Program := ⸨prog|
ps_lines__z_ffar3:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  leaq 14(%rbx), %rdi
  movq (%rdx), %rax
  jmp ps_lines__fnread⸩

/-- `ps_lines__z_out:` (7 instructions). -/
def c_z_out : Program := ⸨prog|
ps_lines__z_out:
  movl -536868800(%r8,%r9,4), %ecx
  movl %ecx, 4032(%r14)
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  leaq 14(%rdx,%r10), %rdx
  jmp ps_lines__app_ie⸩

/-- `ps_lines__ql:` (18 instructions). -/
def c_ql : Program := ⸨prog|
ps_lines__ql:
  cmpq %r13, 6(%rbx,%r10)
  jne ps_lines__ql_slow
  movzbl 6(%rbx), %eax
  cmpb 15(%rsp), %al
  jne ps_lines__ql_slow
  movq 14(%rbx,%r10), %rax
  cmpq 2425256(%r14), %rax
  jne ps_lines__ql_slow
  movq 22(%rbx,%r10), %rax
  cmpq 2425264(%r14), %rax
  jne ps_lines__ql_slow
  movq 30(%rbx,%r10), %rax
  cmpq 2425272(%r14), %rax
  jne ps_lines__ql_k2
  movq 38(%rbx,%r10), %rax
  cmpq 2425280(%r14), %rax
  jne ps_lines__ql_slow
  leaq 52(%rbx,%r10), %rdx⸩

/-- `ps_lines__ql_body:` (19 instructions). -/
def c_ql_body : Program := ⸨prog|
ps_lines__ql_body:
  movq -8(%rdx), %rax
  cmpq 2425288(%r14), %rax
  jne ps_lines__ql_slow
  cmpq %r12, (%rdx,%r10)
  jne ps_lines__ql_slow
  movzbl (%rdx), %eax
  cmpb 15(%rsp), %al
  jne ps_lines__ql_slow
  addq %r10, %rdx
  movq 8(%rdx), %rax
  cmpq 2425296(%r14), %rax
  jne ps_lines__ql_slow
  movq 16(%rdx), %rax
  movq 2425560(%r14), %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2428928(%r14,%rcx,8), %rax
  jne ps_lines__ql_nmiss
  movl 2461696(%r14,%rcx,4), %ecx⸩

/-- `ps_lines__ql_name:` (15 instructions). -/
def c_ql_name : Program := ⸨prog|
ps_lines__ql_name:
  addq %rcx, %rdx
  movq 16(%rdx), %rax
  cmpq 2425304(%r14), %rax
  jne ps_lines__ql_slow
  movq 24(%rdx), %rax
  movq 2425560(%r14), %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2097152(%r14,%rcx,8), %rax
  jne ps_lines__ql_tmiss
  movl 2129920(%r14,%rcx,8), %edi
  movl 3112960(%r14,%rcx,4), %esi
  orl -536868804(%r8,%r9,4), %esi
  movl %esi, -536868800(%r8,%r9,4)
  movl 2129924(%r14,%rcx,8), %ecx⸩

/-- `ps_lines__ql_type:` (35 instructions). -/
def c_ql_type : Program := ⸨prog|
ps_lines__ql_type:
  addq %rcx, %rdx
  cmpb $125, 24(%rdx)
  jne ps_lines__ql_slow
  movq 25(%rdx), %rax
  cmpq 2425240(%r14), %rax
  jne ps_lines__ql_app
  leaq 27(%rdx), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 6(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__ql
  jmp ps_lines__ql_wrap⸩

/-- `ps_lines__ql_app:` (34 instructions). -/
def c_ql_app : Program := ⸨prog|
ps_lines__ql_app:
  cmpq 2425168(%r14), %rax
  jne ps_lines__ql_oth
  movq 33(%rdx), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__ql_slow
  leaq 27(%rdx), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 6(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__z_on
  jmp ps_lines__z_wrap⸩

/-- `ps_lines__ql_oth:` (30 instructions). -/
def c_ql_oth : Program := ⸨prog|
ps_lines__ql_oth:
  cmpw $2685, %ax
  jne ps_lines__ql_slow
  leaq 27(%rdx), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 6(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__step⸩

/-- `ps_lines__ql_k2:` (7 instructions). -/
def c_ql_k2 : Program := ⸨prog|
ps_lines__ql_k2:
  cmpq 2425312(%r14), %rax
  jne ps_lines__ql_k3
  movq 38(%rbx,%r10), %rax
  cmpq 2425320(%r14), %rax
  jne ps_lines__ql_slow
  leaq 53(%rbx,%r10), %rdx
  jmp ps_lines__ql_body⸩

/-- `ps_lines__ql_k3:` (10 instructions). -/
def c_ql_k3 : Program := ⸨prog|
ps_lines__ql_k3:
  cmpq 2425328(%r14), %rax
  jne ps_lines__ql_k4
  movq 38(%rbx,%r10), %rax
  cmpq 2425336(%r14), %rax
  jne ps_lines__ql_slow
  movq 41(%rbx,%r10), %rax
  cmpq 2425344(%r14), %rax
  jne ps_lines__ql_slow
  leaq 57(%rbx,%r10), %rdx
  jmp ps_lines__ql_body⸩

/-- `ps_lines__ql_k4:` (10 instructions). -/
def c_ql_k4 : Program := ⸨prog|
ps_lines__ql_k4:
  cmpq 2425352(%r14), %rax
  jne ps_lines__ql_slow
  movq 38(%rbx,%r10), %rax
  cmpq 2425360(%r14), %rax
  jne ps_lines__ql_slow
  movq 43(%rbx,%r10), %rax
  cmpq 2425344(%r14), %rax
  jne ps_lines__ql_slow
  leaq 59(%rbx,%r10), %rdx
  jmp ps_lines__ql_body⸩

/-- `ps_lines__ql_nmiss:` (16 instructions). -/
def c_ql_nmiss : Program := ⸨prog|
ps_lines__ql_nmiss:
  movq %rax, %rsi
  xorq 2425232(%r14), %rsi
  movq 2425128(%r14), %rdi
  addq %rsi, %rdi
  orq %rsi, %rdi
  andq 2425136(%r14), %rdi
  je ps_lines__ql_slow
  bswapq %rdi
  bsrq %rdi, %rdi
  xorl $63, %edi
  shrl $3, %edi
  je ps_lines__ql_slow
  cmpb $48, %al
  jne ps_lines__ql_nput
  cmpl $1, %edi
  jne ps_lines__ql_slow⸩

/-- `ps_lines__ql_nput:` (4 instructions). -/
def c_ql_nput : Program := ⸨prog|
ps_lines__ql_nput:
  movq %rax, 2428928(%r14,%rcx,8)
  movl %edi, 2461696(%r14,%rcx,4)
  movl %edi, %ecx
  jmp ps_lines__ql_name⸩

/-- `ps_lines__ql_tmiss:` (1 instructions). -/
def c_ql_tmiss : Program := ⸨prog|
ps_lines__ql_tmiss:
  jmp ps_lines__ql_slow⸩

/-- `ps_lines__ql_slow:` (4 instructions). -/
def c_ql_slow : Program := ⸨prog|
ps_lines__ql_slow:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__lam_old⸩

/-- `ps_lines__qp:` (13 instructions). -/
def c_qp : Program := ⸨prog|
ps_lines__qp:
  movq 6(%rbx), %rax
  cmpq 2425368(%r14), %rax
  jne ps_lines__qp_slow
  movq 14(%rbx), %rax
  cmpq 2425376(%r14), %rax
  jne ps_lines__qp_slow
  movq 22(%rbx), %rax
  cmpq 2425384(%r14), %rax
  jne ps_lines__qp_k2
  movq 30(%rbx), %rax
  cmpq 2425392(%r14), %rax
  jne ps_lines__qp_slow
  leaq 42(%rbx), %rdx⸩

/-- `ps_lines__qp_body:` (19 instructions). -/
def c_qp_body : Program := ⸨prog|
ps_lines__qp_body:
  movq -8(%rdx), %rax
  cmpq 2425288(%r14), %rax
  jne ps_lines__qp_slow
  cmpq %r12, (%rdx,%r10)
  jne ps_lines__qp_slow
  movzbl (%rdx), %eax
  cmpb 15(%rsp), %al
  jne ps_lines__qp_slow
  addq %r10, %rdx
  movq 8(%rdx), %rax
  cmpq 2425296(%r14), %rax
  jne ps_lines__qp_slow
  movq 16(%rdx), %rax
  movq 2425560(%r14), %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2428928(%r14,%rcx,8), %rax
  jne ps_lines__qp_nmiss
  movl 2461696(%r14,%rcx,4), %ecx⸩

/-- `ps_lines__qp_name:` (15 instructions). -/
def c_qp_name : Program := ⸨prog|
ps_lines__qp_name:
  addq %rcx, %rdx
  movq 16(%rdx), %rax
  cmpq 2425304(%r14), %rax
  jne ps_lines__qp_slow
  movq 24(%rdx), %rax
  movq 2425560(%r14), %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2097152(%r14,%rcx,8), %rax
  jne ps_lines__qp_tmiss
  movl 2129920(%r14,%rcx,8), %edi
  movl 3112960(%r14,%rcx,4), %esi
  orl -536868804(%r8,%r9,4), %esi
  movl %esi, -536868800(%r8,%r9,4)
  movl 2129924(%r14,%rcx,8), %ecx⸩

/-- `ps_lines__qp_type:` (37 instructions). -/
def c_qp_type : Program := ⸨prog|
ps_lines__qp_type:
  addq %rcx, %rdx
  cmpq %rbp, 24(%rdx)
  jne ps_lines__qp_slow
  cmpq %r13, 31(%rdx,%r10)
  jne ps_lines__qp_slow
  movq 39(%rdx,%r10), %rax
  cmpq 2425248(%r14), %rax
  jne ps_lines__qp_app
  leaq 41(%rdx,%r10), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__qp
  jmp ps_lines__qp_wrap⸩

/-- `ps_lines__qp_app:` (34 instructions). -/
def c_qp_app : Program := ⸨prog|
ps_lines__qp_app:
  cmpq 2425168(%r14), %rax
  jne ps_lines__qp_lam
  movq 47(%rdx,%r10), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__qp_slow
  leaq 41(%rdx,%r10), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__z_on
  jmp ps_lines__z_wrap⸩

/-- `ps_lines__qp_lam:` (31 instructions). -/
def c_qp_lam : Program := ⸨prog|
ps_lines__qp_lam:
  cmpq 2425240(%r14), %rax
  jne ps_lines__qp_oth
  leaq 41(%rdx,%r10), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__ql
  jmp ps_lines__ql_wrap⸩

/-- `ps_lines__qp_oth:` (30 instructions). -/
def c_qp_oth : Program := ⸨prog|
ps_lines__qp_oth:
  cmpw $2685, %ax
  jne ps_lines__qp_slow
  leaq 41(%rdx,%r10), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__step⸩

/-- `ps_lines__qp_k2:` (7 instructions). -/
def c_qp_k2 : Program := ⸨prog|
ps_lines__qp_k2:
  cmpq 2425400(%r14), %rax
  jne ps_lines__qp_k3
  movq 30(%rbx), %rax
  cmpq 2425408(%r14), %rax
  jne ps_lines__qp_slow
  leaq 43(%rbx), %rdx
  jmp ps_lines__qp_body⸩

/-- `ps_lines__qp_k3:` (10 instructions). -/
def c_qp_k3 : Program := ⸨prog|
ps_lines__qp_k3:
  cmpq 2425416(%r14), %rax
  jne ps_lines__qp_k4
  movq 30(%rbx), %rax
  cmpq 2425424(%r14), %rax
  jne ps_lines__qp_slow
  movq 31(%rbx), %rax
  cmpq 2425344(%r14), %rax
  jne ps_lines__qp_slow
  leaq 47(%rbx), %rdx
  jmp ps_lines__qp_body⸩

/-- `ps_lines__qp_k4:` (10 instructions). -/
def c_qp_k4 : Program := ⸨prog|
ps_lines__qp_k4:
  cmpq 2425432(%r14), %rax
  jne ps_lines__qp_slow
  movq 30(%rbx), %rax
  cmpq 2425440(%r14), %rax
  jne ps_lines__qp_slow
  movq 33(%rbx), %rax
  cmpq 2425344(%r14), %rax
  jne ps_lines__qp_slow
  leaq 49(%rbx), %rdx
  jmp ps_lines__qp_body⸩

/-- `ps_lines__qp_nmiss:` (16 instructions). -/
def c_qp_nmiss : Program := ⸨prog|
ps_lines__qp_nmiss:
  movq %rax, %rsi
  xorq 2425232(%r14), %rsi
  movq 2425128(%r14), %rdi
  addq %rsi, %rdi
  orq %rsi, %rdi
  andq 2425136(%r14), %rdi
  je ps_lines__qp_slow
  bswapq %rdi
  bsrq %rdi, %rdi
  xorl $63, %edi
  shrl $3, %edi
  je ps_lines__qp_slow
  cmpb $48, %al
  jne ps_lines__qp_nput
  cmpl $1, %edi
  jne ps_lines__qp_slow⸩

/-- `ps_lines__qp_nput:` (4 instructions). -/
def c_qp_nput : Program := ⸨prog|
ps_lines__qp_nput:
  movq %rax, 2428928(%r14,%rcx,8)
  movl %edi, 2461696(%r14,%rcx,4)
  movl %edi, %ecx
  jmp ps_lines__qp_name⸩

/-- `ps_lines__qp_tmiss:` (1 instructions). -/
def c_qp_tmiss : Program := ⸨prog|
ps_lines__qp_tmiss:
  jmp ps_lines__qp_slow⸩

/-- `ps_lines__qp_slow:` (4 instructions). -/
def c_qp_slow : Program := ⸨prog|
ps_lines__qp_slow:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__pi_old⸩

/-- `ps_lines__ql_wrap:` (12 instructions). -/
def c_ql_wrap : Program := ⸨prog|
ps_lines__ql_wrap:
  movq %r13, %rcx
  shrq $48, %rcx
  cmpb $57, %cl
  je ps_lines__z_carry
  addq 2425112(%r14), %r13
  subq $20, 24(%rsp)
  jge ps_lines__ql
  movq $0, 24(%rsp)
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__next⸩

/-- `ps_lines__qp_wrap:` (12 instructions). -/
def c_qp_wrap : Program := ⸨prog|
ps_lines__qp_wrap:
  movq %r13, %rcx
  shrq $48, %rcx
  cmpb $57, %cl
  je ps_lines__z_carry
  addq 2425112(%r14), %r13
  subq $20, 24(%rsp)
  jge ps_lines__qp
  movq $0, 24(%rsp)
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__next⸩

/-- `ps_lines__z_end:` (34 instructions). -/
def c_z_end : Program := ⸨prog|
ps_lines__z_end:
  cmpq 2425240(%r14), %rax
  jne ps_lines__z_end_pi
  movl %edi, %eax
  cmpl %esi, %eax
  cmovbl %esi, %eax
  cmpl %r11d, %eax
  jne ps_lines__z_end_old
  leaq 31(%rdx,%r10,2), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %esi, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__ql
  jmp ps_lines__ql_wrap⸩

/-- `ps_lines__z_end_pi:` (34 instructions). -/
def c_z_end_pi : Program := ⸨prog|
ps_lines__z_end_pi:
  cmpq 2425248(%r14), %rax
  jne ps_lines__z_end_old
  movl %edi, %eax
  cmpl %esi, %eax
  cmovbl %esi, %eax
  cmpl %r11d, %eax
  jne ps_lines__z_end_old
  leaq 31(%rdx,%r10,2), %rbx
  movl %edi, 16(%r15,%r11,4)
  movl %esi, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)
  addq $3, %r11
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__qp
  jmp ps_lines__qp_wrap⸩

/-- `ps_lines__z_end_old:` (9 instructions). -/
def c_z_end_old : Program := ⸨prog|
ps_lines__z_end_old:
  cmpw $2685, 29(%rdx,%r10,2)
  jne ps_lines__z_out
  movl -536868800(%r8,%r9,4), %ecx
  movl %ecx, 4032(%r14)
  leaq 31(%rdx,%r10,2), %rbx
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__app_mk⸩

/-- `ps_lines__z_gen:` (4 instructions). -/
def c_z_gen : Program := ⸨prog|
ps_lines__z_gen:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__gen⸩

/-- `ps_lines__z_slow:` (4 instructions). -/
def c_z_slow : Program := ⸨prog|
ps_lines__z_slow:
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)
  jmp ps_lines__app_on⸩

/-- The blocks of the loop, in the text's order: they stand at the end of the routine. -/
def lcode : Program :=
  c_app_re ++ c_x_set ++ c_x_go ++ c_x_noroom ++ c_x_arg ++ c_x_tab ++ c_x_tabin ++ c_x_on ++ c_x_ie1 ++ c_x_mk ++ c_x_wrap ++
  c_x_carry ++ c_x_fnum2 ++ c_x_ie2 ++ c_x_any ++ c_x_nmade ++ c_x_nfar ++ c_x_nfarw ++ c_x_nfirst ++ c_x_nsame ++
  c_x_non ++ c_x_nlook ++ c_x_nold ++ c_x_ntab ++ c_x_nmiss ++ c_x_nbeh ++ c_x_found ++ c_x_fshort1 ++ c_x_fshort2 ++
  c_x_ffar2 ++ c_x_ffar ++ c_x_ffar3 ++ c_x_out ++ c_kl ++ c_kl_body ++ c_kl_name ++ c_kl_type ++ c_kl_app ++
  c_kl_oth ++ c_kl_k2 ++ c_kl_k3 ++ c_kl_k4 ++ c_kl_nmiss ++ c_kl_nput ++ c_kl_tmiss ++ c_kl_tput ++ c_kl_slow ++
  c_kp ++ c_kp_body ++ c_kp_name ++ c_kp_type ++ c_kp_app ++ c_kp_lam ++ c_kp_oth ++ c_kp_k2 ++ c_kp_k3 ++ c_kp_k4 ++
  c_kp_nmiss ++ c_kp_nput ++ c_kp_tmiss ++ c_kp_tput ++ c_kp_slow ++ c_kl_wrap ++ c_kp_wrap ++ c_x_end ++ c_x_end_pi ++
  c_x_end_old ++ c_x_gen ++ c_x_slow ++ c_z_nine ++ c_z_go ++ c_z_noroom ++ c_z_arg ++ c_z_tab ++ c_z_tabin ++ c_z_on ++ c_z_ie1 ++
  c_z_mk ++ c_z_wrap ++ c_z_carry ++ c_z_fnum2 ++ c_z_ie2 ++ c_z_any ++ c_z_nmade ++ c_z_nfar ++ c_z_nfarw ++
  c_z_nfirst ++ c_z_nsame ++ c_z_non ++ c_z_nlook ++ c_z_nold ++ c_z_ntab ++ c_z_nmiss ++ c_z_nbeh ++ c_z_found ++
  c_z_fshort1 ++ c_z_fshort2 ++ c_z_ffar2 ++ c_z_ffar ++ c_z_ffar3 ++ c_z_out ++ c_ql ++ c_ql_body ++ c_ql_name ++
  c_ql_type ++ c_ql_app ++ c_ql_oth ++ c_ql_k2 ++ c_ql_k3 ++ c_ql_k4 ++ c_ql_nmiss ++ c_ql_nput ++ c_ql_tmiss ++
  c_ql_slow ++ c_qp ++ c_qp_body ++ c_qp_name ++ c_qp_type ++ c_qp_app ++ c_qp_lam ++ c_qp_oth ++ c_qp_k2 ++ c_qp_k3 ++
  c_qp_k4 ++ c_qp_nmiss ++ c_qp_nput ++ c_qp_tmiss ++ c_qp_slow ++ c_ql_wrap ++ c_qp_wrap ++ c_z_end ++ c_z_end_pi ++
  c_z_end_old ++ c_z_gen ++ c_z_slow

end ConLecheX86.F2.Prove.F1.PsLines2
