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

/-- `ps_lines__x_go:` (8 instructions). -/
def c_x_go : Program := ⸨prog|
ps_lines__x_go:
  movabsq $4189024344361564986, %rcx
  cmpq %rcx, 6(%rbx)
  jne ps_lines__gen
  subq $10, 24(%rsp)
  jl ps_lines__x_noroom
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  jmp ps_lines__x_on⸩

/-- `ps_lines__x_noroom:` (2 instructions). -/
def c_x_noroom : Program := ⸨prog|
ps_lines__x_noroom:
  movq $0, 24(%rsp)
  jmp ps_lines__app_on⸩

/-- `ps_lines__x_arg:` (29 instructions). -/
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
  movl (%r8,%rsi,4), %esi
  cmpq %r12, 6(%rdx,%r10)
  jne ps_lines__x_fnum2
  movq (%rdx), %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__x_fnum2
  movl %r11d, %edi
  jmp ps_lines__x_ie1⸩

/-- `ps_lines__x_tab:` (16 instructions). -/
def c_x_tab : Program := ⸨prog|
ps_lines__x_tab:
  movq 14(%rbx), %rax
  movabsq $-7046029254386353131, %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2097152(%r14,%rcx,8), %rax
  jne ps_lines__x_slow
  movl 2129924(%r14,%rcx,8), %edx
  movl 2129920(%r14,%rcx,8), %esi
  leaq 14(%rbx,%rdx), %rdx
  movq (%rdx), %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__x_fnum2
  cmpq %r12, 6(%rdx,%r10)
  jne ps_lines__x_fnum2
  movl %r11d, %edi
  jmp ps_lines__x_ie1⸩

/-- `ps_lines__x_on:` (28 instructions). -/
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
  movl (%r8,%rdi,4), %edi⸩

/-- `ps_lines__x_ie1:` (40 instructions). -/
def c_x_ie1 : Program := ⸨prog|
ps_lines__x_ie1:
  cmpq %rbp, 14(%rdx,%r10)
  jne ps_lines__x_out
  cmpq %r13, 21(%rdx,%r10,2)
  jne ps_lines__x_out
  movq 29(%rdx,%r10,2), %rax
  cmpq 2425168(%r14), %rax
  jne ps_lines__x_end
  movq 37(%rdx,%r10,2), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__x_end
  leaq 31(%rdx,%r10,2), %rbx
  leaq 3(%r11), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__x_any
  movl %edi, 4(%r15,%rax,4)
  movl %esi, 8(%r15,%rax,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%rsi,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %r11d
  cmpl %esi, %edi
  cmovbl %esi, %r11d
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %r11w
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)
  movl %eax, (%r8,%r9,4)
  addq $1, %r9
  movl %eax, %r11d
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__x_on⸩

/-- `ps_lines__x_wrap:` (9 instructions). -/
def c_x_wrap : Program := ⸨prog|
ps_lines__x_wrap:
  movq %r13, %rcx
  shrq $48, %rcx
  cmpb $57, %cl
  je ps_lines__x_carry
  addq 2425112(%r14), %r13
  subq $10, 24(%rsp)
  jge ps_lines__x_on
  movq %r9, 1064(%r14)
  jmp ps_lines__x_noroom⸩

/-- `ps_lines__x_carry:` (4 instructions). -/
def c_x_carry : Program := ⸨prog|
ps_lines__x_carry:
  movabsq $72057594037927936, %rcx
  subq %rcx, %r13
  movq %r9, 1064(%r14)
  jmp ps_lines__carry⸩

/-- `ps_lines__x_fnum2:` (24 instructions). -/
def c_x_fnum2 : Program := ⸨prog|
ps_lines__x_fnum2:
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
  movl (%r8,%rdi,4), %edi⸩

/-- `ps_lines__x_ie2:` (11 instructions). -/
def c_x_ie2 : Program := ⸨prog|
ps_lines__x_ie2:
  cmpq %rbp, 14(%rdx,%r10)
  jne ps_lines__x_out
  cmpq %r13, 21(%rdx,%r10,2)
  jne ps_lines__x_out
  movq 29(%rdx,%r10,2), %rax
  cmpq 2425168(%r14), %rax
  jne ps_lines__x_end
  movq 37(%rdx,%r10,2), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__x_end
  leaq 31(%rdx,%r10,2), %rbx⸩

/-- `ps_lines__x_any:` (33 instructions). -/
def c_x_any : Program := ⸨prog|
ps_lines__x_any:
  movl %edi, %eax
  cmpl %esi, %eax
  cmovbl %esi, %eax
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__x_nold
  movl %edi, 4(%r15,%rax,4)
  movl %esi, 8(%r15,%rax,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%rsi,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %r11d
  cmpl %esi, %edi
  cmovbl %esi, %r11d
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %r11w
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)
  movl %eax, (%r8,%r9,4)
  addq $1, %r9
  movl %eax, %r11d
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__x_on
  jmp ps_lines__x_wrap⸩

/-- `ps_lines__x_nmade:` (10 instructions). -/
def c_x_nmade : Program := ⸨prog|
ps_lines__x_nmade:
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  movl %eax, (%r8,%r9,4)
  addq $1, %r9
  movl %eax, %r11d
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__x_on
  jmp ps_lines__x_wrap⸩

/-- `ps_lines__x_nsame:` (8 instructions). -/
def c_x_nsame : Program := ⸨prog|
ps_lines__x_nsame:
  cmpq %r9, 4(%r15,%rax,4)
  je ps_lines__x_nmade
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__x_nsame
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
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__x_nsame⸩

/-- `ps_lines__x_nmiss:` (22 instructions). -/
def c_x_nmiss : Program := ⸨prog|
ps_lines__x_nmiss:
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%rsi,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %r11d
  cmpl %esi, %edi
  cmovbl %esi, %r11d
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %r11w
  subq $1, 152(%r14)
  movq 72(%r14), %rax
  addq $3, 72(%r14)
  movl %eax, (%r8,%rdx,4)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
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
  jmp ps_lines__x_nmade⸩

/-- `ps_lines__x_fshort1:` (24 instructions). -/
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
  movl (%r8,%rdi,4), %edi
  jmp ps_lines__x_ie1⸩

/-- `ps_lines__x_fshort2:` (24 instructions). -/
def c_x_fshort2 : Program := ⸨prog|
ps_lines__x_fshort2:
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
  movl (%r8,%rdi,4), %edi
  jmp ps_lines__x_ie2⸩

/-- `ps_lines__x_ffar:` (4 instructions). -/
def c_x_ffar : Program := ⸨prog|
ps_lines__x_ffar:
  movq %r9, 1064(%r14)
  leaq 14(%rbx), %rdi
  movq (%rdx), %rax
  jmp ps_lines__fnread⸩

/-- `ps_lines__x_out:` (3 instructions). -/
def c_x_out : Program := ⸨prog|
ps_lines__x_out:
  movq %r9, 1064(%r14)
  leaq 14(%rdx,%r10), %rdx
  jmp ps_lines__app_ie⸩

/-- `ps_lines__x_end:` (5 instructions). -/
def c_x_end : Program := ⸨prog|
ps_lines__x_end:
  cmpw $2685, 29(%rdx,%r10,2)
  jne ps_lines__x_out
  leaq 31(%rdx,%r10,2), %rbx
  movq %r9, 1064(%r14)
  jmp ps_lines__app_mk⸩

/-- `ps_lines__x_gen:` (2 instructions). -/
def c_x_gen : Program := ⸨prog|
ps_lines__x_gen:
  movq %r9, 1064(%r14)
  jmp ps_lines__gen⸩

/-- `ps_lines__x_slow:` (2 instructions). -/
def c_x_slow : Program := ⸨prog|
ps_lines__x_slow:
  movq %r9, 1064(%r14)
  jmp ps_lines__app_on⸩

/-- `ps_lines__z_nine:` (2 instructions). -/
def c_z_nine : Program := ⸨prog|
ps_lines__z_nine:
  cmpl $1, %r10d
  jne ps_lines__app_on⸩

/-- `ps_lines__z_go:` (8 instructions). -/
def c_z_go : Program := ⸨prog|
ps_lines__z_go:
  movabsq $4189024344361564986, %rcx
  cmpq %rcx, 6(%rbx)
  jne ps_lines__gen
  subq $10, 24(%rsp)
  jl ps_lines__z_noroom
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  jmp ps_lines__z_on⸩

/-- `ps_lines__z_noroom:` (2 instructions). -/
def c_z_noroom : Program := ⸨prog|
ps_lines__z_noroom:
  movq $0, 24(%rsp)
  jmp ps_lines__app_on⸩

/-- `ps_lines__z_arg:` (33 instructions). -/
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
  movl (%r8,%rsi,4), %esi
  cmpq %r12, 6(%rdx,%r10)
  jne ps_lines__z_fnum2
  movq (%rdx), %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__z_fnum2
  movl %r11d, %edi
  jmp ps_lines__z_ie1⸩

/-- `ps_lines__z_tab:` (16 instructions). -/
def c_z_tab : Program := ⸨prog|
ps_lines__z_tab:
  movq 14(%rbx), %rax
  movabsq $-7046029254386353131, %rcx
  imulq %rax, %rcx
  shrq $52, %rcx
  cmpq 2097152(%r14,%rcx,8), %rax
  jne ps_lines__z_slow
  movl 2129924(%r14,%rcx,8), %edx
  movl 2129920(%r14,%rcx,8), %esi
  leaq 14(%rbx,%rdx), %rdx
  movq (%rdx), %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__z_fnum2
  cmpq %r12, 6(%rdx,%r10)
  jne ps_lines__z_fnum2
  movl %r11d, %edi
  jmp ps_lines__z_ie1⸩

/-- `ps_lines__z_on:` (35 instructions). -/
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
  movl (%r8,%rdi,4), %edi⸩

/-- `ps_lines__z_ie1:` (40 instructions). -/
def c_z_ie1 : Program := ⸨prog|
ps_lines__z_ie1:
  cmpq %rbp, 14(%rdx,%r10)
  jne ps_lines__z_out
  cmpq %r13, 21(%rdx,%r10,2)
  jne ps_lines__z_out
  movq 29(%rdx,%r10,2), %rax
  cmpq 2425168(%r14), %rax
  jne ps_lines__z_end
  movq 37(%rdx,%r10,2), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__z_end
  leaq 31(%rdx,%r10,2), %rbx
  leaq 3(%r11), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__z_any
  movl %edi, 4(%r15,%rax,4)
  movl %esi, 8(%r15,%rax,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%rsi,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %r11d
  cmpl %esi, %edi
  cmovbl %esi, %r11d
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %r11w
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)
  movl %eax, (%r8,%r9,4)
  addq $1, %r9
  movl %eax, %r11d
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__z_on⸩

/-- `ps_lines__z_wrap:` (9 instructions). -/
def c_z_wrap : Program := ⸨prog|
ps_lines__z_wrap:
  movq %r13, %rcx
  shrq $48, %rcx
  cmpb $57, %cl
  je ps_lines__z_carry
  addq 2425112(%r14), %r13
  subq $10, 24(%rsp)
  jge ps_lines__z_on
  movq %r9, 1064(%r14)
  jmp ps_lines__z_noroom⸩

/-- `ps_lines__z_carry:` (4 instructions). -/
def c_z_carry : Program := ⸨prog|
ps_lines__z_carry:
  movabsq $72057594037927936, %rcx
  subq %rcx, %r13
  movq %r9, 1064(%r14)
  jmp ps_lines__carry⸩

/-- `ps_lines__z_fnum2:` (28 instructions). -/
def c_z_fnum2 : Program := ⸨prog|
ps_lines__z_fnum2:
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
  movl (%r8,%rdi,4), %edi⸩

/-- `ps_lines__z_ie2:` (11 instructions). -/
def c_z_ie2 : Program := ⸨prog|
ps_lines__z_ie2:
  cmpq %rbp, 14(%rdx,%r10)
  jne ps_lines__z_out
  cmpq %r13, 21(%rdx,%r10,2)
  jne ps_lines__z_out
  movq 29(%rdx,%r10,2), %rax
  cmpq 2425168(%r14), %rax
  jne ps_lines__z_end
  movq 37(%rdx,%r10,2), %rax
  cmpq 2425176(%r14), %rax
  jne ps_lines__z_end
  leaq 31(%rdx,%r10,2), %rbx⸩

/-- `ps_lines__z_any:` (33 instructions). -/
def c_z_any : Program := ⸨prog|
ps_lines__z_any:
  movl %edi, %eax
  cmpl %esi, %eax
  cmovbl %esi, %eax
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__z_nold
  movl %edi, 4(%r15,%rax,4)
  movl %esi, 8(%r15,%rax,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%rsi,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %r11d
  cmpl %esi, %edi
  cmovbl %esi, %r11d
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %r11w
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)
  movl %eax, (%r8,%r9,4)
  addq $1, %r9
  movl %eax, %r11d
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__z_on
  jmp ps_lines__z_wrap⸩

/-- `ps_lines__z_nmade:` (10 instructions). -/
def c_z_nmade : Program := ⸨prog|
ps_lines__z_nmade:
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  movl %eax, (%r8,%r9,4)
  addq $1, %r9
  movl %eax, %r11d
  movq %r13, %r12
  addq 2425096(%r14), %r13
  cmpq 2425104(%r14), %r13
  jb ps_lines__z_on
  jmp ps_lines__z_wrap⸩

/-- `ps_lines__z_nsame:` (8 instructions). -/
def c_z_nsame : Program := ⸨prog|
ps_lines__z_nsame:
  cmpq %r9, 4(%r15,%rax,4)
  je ps_lines__z_nmade
  addq $1, %rdx
  andq 2304(%r14), %rdx
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__z_nsame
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
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__z_nsame⸩

/-- `ps_lines__z_nmiss:` (22 instructions). -/
def c_z_nmiss : Program := ⸨prog|
ps_lines__z_nmiss:
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%rsi,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %r11d
  cmpl %esi, %edi
  cmovbl %esi, %r11d
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %r11w
  subq $1, 152(%r14)
  movq 72(%r14), %rax
  addq $3, 72(%r14)
  movl %eax, (%r8,%rdx,4)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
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
  jmp ps_lines__z_nmade⸩

/-- `ps_lines__z_fshort1:` (24 instructions). -/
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
  movl (%r8,%rdi,4), %edi
  jmp ps_lines__z_ie1⸩

/-- `ps_lines__z_fshort2:` (24 instructions). -/
def c_z_fshort2 : Program := ⸨prog|
ps_lines__z_fshort2:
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
  movl (%r8,%rdi,4), %edi
  jmp ps_lines__z_ie2⸩

/-- `ps_lines__z_ffar:` (4 instructions). -/
def c_z_ffar : Program := ⸨prog|
ps_lines__z_ffar:
  movq %r9, 1064(%r14)
  leaq 14(%rbx), %rdi
  movq (%rdx), %rax
  jmp ps_lines__fnread⸩

/-- `ps_lines__z_out:` (3 instructions). -/
def c_z_out : Program := ⸨prog|
ps_lines__z_out:
  movq %r9, 1064(%r14)
  leaq 14(%rdx,%r10), %rdx
  jmp ps_lines__app_ie⸩

/-- `ps_lines__z_end:` (5 instructions). -/
def c_z_end : Program := ⸨prog|
ps_lines__z_end:
  cmpw $2685, 29(%rdx,%r10,2)
  jne ps_lines__z_out
  leaq 31(%rdx,%r10,2), %rbx
  movq %r9, 1064(%r14)
  jmp ps_lines__app_mk⸩

/-- `ps_lines__z_gen:` (2 instructions). -/
def c_z_gen : Program := ⸨prog|
ps_lines__z_gen:
  movq %r9, 1064(%r14)
  jmp ps_lines__gen⸩

/-- `ps_lines__z_slow:` (2 instructions). -/
def c_z_slow : Program := ⸨prog|
ps_lines__z_slow:
  movq %r9, 1064(%r14)
  jmp ps_lines__app_on⸩

/-- The blocks of the loop, in the text's order: they stand at the end of the routine. -/
def lcode : Program :=
  c_app_re ++ c_x_set ++ c_x_go ++ c_x_noroom ++ c_x_arg ++ c_x_tab ++ c_x_on ++ c_x_ie1 ++ c_x_wrap ++ c_x_carry ++
  c_x_fnum2 ++ c_x_ie2 ++ c_x_any ++ c_x_nmade ++ c_x_nsame ++ c_x_nold ++ c_x_ntab ++ c_x_nmiss ++ c_x_nbeh ++
  c_x_fshort1 ++ c_x_fshort2 ++ c_x_ffar ++ c_x_out ++ c_x_end ++ c_x_gen ++ c_x_slow ++ c_z_nine ++ c_z_go ++
  c_z_noroom ++ c_z_arg ++ c_z_tab ++ c_z_on ++ c_z_ie1 ++ c_z_wrap ++ c_z_carry ++ c_z_fnum2 ++ c_z_ie2 ++
  c_z_any ++ c_z_nmade ++ c_z_nsame ++ c_z_nold ++ c_z_ntab ++ c_z_nmiss ++ c_z_nbeh ++ c_z_fshort1 ++ c_z_fshort2 ++
  c_z_ffar ++ c_z_out ++ c_z_end ++ c_z_gen ++ c_z_slow

end ConLecheX86.F2.Prove.F1.PsLines2
