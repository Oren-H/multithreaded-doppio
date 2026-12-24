import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- `ps_lines:` (23 instructions). -/
def c_entry : Program := ⸨prog|
ps_lines:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movq %rsi, 32(%rsp)
  movabsq $-217555421224404, %rax
  movq %rax, 0(%rsp)
  movabsq $-55694226437821315, %rax
  movq %rax, 8(%rsp)
  movq %rax, %rbp
  movl $0, 16(%rsp)
  movq $0, 24(%rsp)
  xorl %r12d, %r12d
  xorl %r13d, %r13d
  xorl %r11d, %r11d
  xorl %ecx, %ecx
  movq %rsi, %rax
  subq %rdi, %rax
  cmpq $131072, %rax
  jb ps_lines__small
  movl $8, %ecx⸩

/-- `ps_lines__small:` (100 instructions). -/
def c_small : Program := ⸨prog|
ps_lines__small:
  movq %rcx, 2424888(%r14)
  movq $1, 2097152(%r14)
  movq $1, 2162688(%r14)
  movq $1, 2359296(%r14)
  movq $0, 2424832(%r14)
  movq $0, 2424840(%r14)
  movl $-6, 2424848(%r14)
  movl $99, 2425088(%r14)
  movabsq $72057594037927936, %rax
  movq %rax, 2425096(%r14)
  movabsq $4179340454199820288, %rax
  movq %rax, 2425104(%r14)
  movabsq $-720294465402568704, %rax
  movq %rax, 2425112(%r14)
  movabsq $8536140394893047414, %rax
  movq %rax, 2425128(%r14)
  movabsq $-9187201950435737472, %rax
  movq %rax, 2425136(%r14)
  movabsq $71777214294589695, %rax
  movq %rax, 2425144(%r14)
  movabsq $281470681808895, %rax
  movq %rax, 2425152(%r14)
  movabsq $42949672960001, %rax
  movq %rax, 2425160(%r14)
  movabsq $2481606957173770877, %rax
  movq %rax, 2425168(%r14)
  movabsq $4189024344361564986, %rax
  movq %rax, 2425176(%r14)
  movabsq $3472339232258138668, %rax
  movq %rax, 2425184(%r14)
  movabsq $3472328338946549282, %rax
  movq %rax, 2425192(%r14)
  movabsq $3472328296394550886, %rax
  movq %rax, 2425200(%r14)
  movabsq $3472328296228332142, %rax
  movq %rax, 2425208(%r14)
  movabsq $3472328296227682850, %rax
  movq %rax, 2425216(%r14)
  movabsq $3472328296227680314, %rax
  movq %rax, 2425224(%r14)
  movabsq $3472328296227680304, %rax
  movq %rax, 2425232(%r14)
  movabsq $4189022105632443005, %rax
  movq %rax, 2425240(%r14)
  movabsq $7021797253479860861, %rax
  movq %rax, 2425248(%r14)
  movabsq $8879447468495610412, %rax
  movq %rax, 2425256(%r14)
  movabsq $5292403994137289250, %rax
  movq %rax, 2425264(%r14)
  movabsq $7306002128582960750, %rax
  movq %rax, 2425272(%r14)
  movabsq $2462380979696001382, %rax
  movq %rax, 2425280(%r14)
  movabsq $4189044075680375340, %rax
  movq %rax, 2425288(%r14)
  movabsq $4189022123868430892, %rax
  movq %rax, 2425296(%r14)
  movabsq $4189022137156379180, %rax
  movq %rax, 2425304(%r14)
  movabsq $7883870255769937518, %rax
  movq %rax, 2425312(%r14)
  movabsq $3180232282865233008, %rax
  movq %rax, 2425320(%r14)
  movabsq $7955927849807865454, %rax
  movq %rax, 2425328(%r14)
  movabsq $7163375912435151987, %rax
  movq %rax, 2425336(%r14)
  movabsq $2482725170279379053, %rax
  movq %rax, 2425344(%r14)
  movabsq $8391088163802539630, %rax
  movq %rax, 2425352(%r14)
  movabsq $7813865515740522866, %rax
  movq %rax, 2425360(%r14)
  movabsq $7071349854538394732, %rax
  movq %rax, 2425368(%r14)
  movabsq $7380917594983001705, %rax
  movq %rax, 2425376(%r14)
  movabsq $7018408550048866927, %rax
  movq %rax, 2425384(%r14)
  movabsq $8026015058879605877, %rax
  movq %rax, 2425392(%r14)
  movabsq $7813865651801039471, %rax
  movq %rax, 2425400(%r14)
  movabsq $7071262891418674025, %rax
  movq %rax, 2425408(%r14)
  movabsq $8391171928546222703, %rax
  movq %rax, 2425416(%r14)
  movabsq $8388345085396282697, %rax
  movq %rax, 2425424(%r14)
  movabsq $7598263559171744367, %rax
  movq %rax, 2425432(%r14)
  movabsq $7163375912435151971, %rax
  movq %rax, 2425440(%r14)
  movabsq $-7046029254386353131, %rax
  movq %rax, 2425560(%r14)
  movq $1, 2428928(%r14)
  cmpl $0, 3696(%r14)
  jne ps_lines__gaps
  jmp ps_lines__next⸩

/-- `ps_lines__gen:` (16 instructions). -/
def c_gen : Program := ⸨prog|
ps_lines__gen:
  movl 1064(%r14), %ecx
  movl %ecx, 20(%rsp)
  movq 1048(%r14), %rcx
  movq %rcx, 2424864(%r14)
  movq %rbx, %rdi
  xorl %esi, %esi
  movq $0, 24(%rsp)
  callq pg_line
  movq %rdx, %rbx
  cmpl $0, 3696(%r14)
  jne ps_lines__gaps
  movq 1048(%r14), %rcx
  cmpq 2424864(%r14), %rcx
  jne ps_lines__gen_new
  cmpq $0, 2424840(%r14)
  jne ps_lines__gen_n⸩

/-- `ps_lines__gen_new:` (3 instructions). -/
def c_gen_new : Program := ⸨prog|
ps_lines__gen_new:
  movq $0, 2424832(%r14)
  movq $0, 2424840(%r14)
  movl $-6, 2424848(%r14)⸩

/-- `ps_lines__gen_n:` (9 instructions). -/
def c_gen_n : Program := ⸨prog|
ps_lines__gen_n:
  movq 1064(%r14), %rcx
  testq %rcx, %rcx
  je ps_lines__next
  movq 1040(%r14), %rdx
  movl -4(%rdx,%rcx,4), %r11d
  movl $0, 4032(%r14)
  cmpl 20(%rsp), %ecx
  jne ps_lines__step
  jmp ps_lines__next⸩

/-- `ps_lines__app:` (3 instructions). -/
def c_app : Program := ⸨prog|
ps_lines__app:
  movslq 16(%rsp), %r10
  testq %rbp, %rbp
  jns ps_lines__app_re⸩

/-- `ps_lines__app_on:` (6 instructions). -/
def c_app_on : Program := ⸨prog|
ps_lines__app_on:
  movabsq $4189024344361564986, %rcx
  cmpq %rcx, 6(%rbx)
  jne ps_lines__gen
  leaq 14(%rbx), %rdi
  cmpq %r12, (%rdi,%r10)
  je ps_lines__arg_prev⸩

/-- `ps_lines__arg_tab:` (11 instructions). -/
def c_arg_tab : Program := ⸨prog|
ps_lines__arg_tab:
  movq (%rdi), %rax
  movabsq $-7046029254386353131, %r9
  imulq %rax, %r9
  shrq $52, %r9
  cmpq 2097152(%r14,%r9,8), %rax
  jne ps_lines__arg_miss
  movl 2129924(%r14,%r9,8), %edx
  movl 2129920(%r14,%r9,8), %esi
  movl 3112960(%r14,%r9,4), %ecx
  orl %ecx, 4032(%r14)
  addq %rdi, %rdx⸩

/-- `ps_lines__fn:` (10 instructions). -/
def c_fn : Program := ⸨prog|
ps_lines__fn:
  movq (%rdx), %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__fnread
  cmpq %r12, 6(%rdx,%r10)
  jne ps_lines__fnnum
  movq 1064(%r14), %rax
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask4_no
  movq 1040(%r14), %rcx
  movl -536868804(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask4:` (3 instructions). -/
def c_xmask4 : Program := ⸨prog|
ps_lines__xmask4:
  orl %ecx, 4032(%r14)
  movl %r11d, %edi
  leaq 14(%rdx,%r10), %rdx⸩

/-- `ps_lines__app_ie:` (36 instructions). -/
def c_app_ie : Program := ⸨prog|
ps_lines__app_ie:
  cmpq %rbp, (%rdx)
  jne ps_lines__app_ieread
  cmpq %r13, 7(%rdx,%r10)
  jne ps_lines__app_ieread
  movq 15(%rdx,%r10), %rax
  movabsq $2481606957173770877, %rcx
  cmpq %rcx, %rax
  jne ps_lines__app_end
  subq $1, 24(%rsp)
  jl ps_lines__app_cnt
  leaq 17(%rdx,%r10), %rbx
  movl %edi, %eax
  cmpl %esi, %eax
  cmovbl %esi, %eax
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__run_old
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
  movl %r11d, 0(%r15,%rax,4)⸩

/-- `ps_lines__run_made:` (6 instructions). -/
def c_run_made : Program := ⸨prog|
ps_lines__run_made:
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae ps_lines__xmask1
  movl 4032(%r14), %r8d
  movl %r8d, -536868800(%rdx,%rcx,4)⸩

/-- `ps_lines__xmask1:` (13 instructions). -/
def c_xmask1 : Program := ⸨prog|
ps_lines__xmask1:
  movl %eax, (%rdx,%rcx,4)
  movl $0, 4032(%r14)
  addq $1, 1064(%r14)
  movl %eax, %r11d
  movq %r13, %r12
  movabsq $72057594037927936, %rcx
  addq %rcx, %r13
  movabsq $4179340454199820288, %rcx
  cmpq %rcx, %r13
  jb ps_lines__app_re
  movabsq $72057594037927936, %rcx
  subq %rcx, %r13
  jmp ps_lines__carry⸩

/-- `ps_lines__run_far:` (9 instructions). -/
def c_run_far : Program := ⸨prog|
ps_lines__run_far:
  cmpl $256, %ecx
  ja ps_lines__run_on
  movabsq $11400714819323198485, %rax
  imulq %rax, %r11
  movq %r11, %rax
  cmpl $248, %ecx
  jb ps_lines__run_farw
  mulq 144(%r14)
  jmp ps_lines__run_look⸩

/-- `ps_lines__run_farw:` (2 instructions). -/
def c_run_farw : Program := ⸨prog|
ps_lines__run_farw:
  mulq 2320(%r14)
  jmp ps_lines__run_look⸩

/-- `ps_lines__run_first:` (2 instructions). -/
def c_run_first : Program := ⸨prog|
ps_lines__run_first:
  movq %r9, %r11
  movl $260, %ecx⸩

/-- `ps_lines__run_same:` (5 instructions). -/
def c_run_same : Program := ⸨prog|
ps_lines__run_same:
  cmpq %r9, 4(%r15,%rax,4)
  je ps_lines__run_made
  subl $1, %ecx
  testb $3, %cl
  je ps_lines__run_far⸩

/-- `ps_lines__run_on:` (2 instructions). -/
def c_run_on : Program := ⸨prog|
ps_lines__run_on:
  addq $1, %rdx
  andq 2304(%r14), %rdx⸩

/-- `ps_lines__run_look:` (4 instructions). -/
def c_run_look : Program := ⸨prog|
ps_lines__run_look:
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__run_same
  jmp ps_lines__run_miss⸩

/-- `ps_lines__run_old:` (5 instructions). -/
def c_run_old : Program := ⸨prog|
ps_lines__run_old:
  movq %rsi, %r9
  shlq $32, %r9
  orq %rdi, %r9
  cmpq %r9, 4(%r15,%rax,4)
  je ps_lines__run_beh⸩

/-- `ps_lines__run_tab:` (7 instructions). -/
def c_run_tab : Program := ⸨prog|
ps_lines__run_tab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  testl %eax, %eax
  jne ps_lines__run_first⸩

/-- `ps_lines__run_miss:` (22 instructions). -/
def c_run_miss : Program := ⸨prog|
ps_lines__run_miss:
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
  jmp ps_lines__run_made⸩

/-- `ps_lines__run_beh:` (7 instructions). -/
def c_run_beh : Program := ⸨prog|
ps_lines__run_beh:
  movzbl -12(%r15,%rax,4), %ecx
  subl $5, %ecx
  cmpl $2, %ecx
  ja ps_lines__run_tab
  cmpb $5, 0(%r15,%rax,4)
  jne ps_lines__run_tab
  jmp ps_lines__run_made⸩

/-- `ps_lines__app_cnt:` (25 instructions). -/
def c_app_cnt : Program := ⸨prog|
ps_lines__app_cnt:
  movq 32(%rsp), %rax
  subq %rbx, %rax
  shrq $6, %rax
  xorl %ecx, %ecx
  movq 88(%r14), %r8
  subq 72(%r14), %r8
  cmovbq %rcx, %r8
  shrq $2, %r8
  cmpq %r8, %rax
  cmovaq %r8, %rax
  movq 152(%r14), %r8
  cmpq %r8, %rax
  cmovaq %r8, %rax
  movq 1072(%r14), %r8
  subq 1064(%r14), %r8
  cmovbq %rcx, %r8
  cmpq %r8, %rax
  cmovaq %r8, %rax
  movq 4048(%r14), %r8
  subq 1064(%r14), %r8
  jbe ps_lines__done
  cmpq %r8, %rax
  cmovaq %r8, %rax
  subq $8, %rax
  movq %rax, 24(%rsp)⸩

/-- `ps_lines__app_end:` (3 instructions). -/
def c_app_end : Program := ⸨prog|
ps_lines__app_end:
  cmpw $2685, 15(%rdx,%r10)
  jne ps_lines__gen
  leaq 17(%rdx,%r10), %rbx⸩

/-- `ps_lines__app_mk:` (1 instructions). -/
def c_app_mk : Program := ⸨prog|
ps_lines__app_mk:
  callq st_mk_app⸩

/-- `ps_lines__made:` (9 instructions). -/
def c_made : Program := ⸨prog|
ps_lines__made:
  subq $3, 24(%rsp)
  movq 1064(%r14), %rcx
  cmpq 1072(%r14), %rcx
  jae cl_decline
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae ps_lines__xmask2
  movl 4032(%r14), %r8d
  movl %r8d, -536868800(%rdx,%rcx,4)⸩

/-- `ps_lines__xmask2:` (4 instructions). -/
def c_xmask2 : Program := ⸨prog|
ps_lines__xmask2:
  movl %eax, (%rdx,%rcx,4)
  movl $0, 4032(%r14)
  addq $1, 1064(%r14)
  movl %eax, %r11d⸩

/-- `ps_lines__step:` (6 instructions). -/
def c_step : Program := ⸨prog|
ps_lines__step:
  movq %r13, %r12
  movabsq $4107282860161892352, %rcx
  cmpq %rcx, %r13
  jae ps_lines__carry
  movabsq $72057594037927936, %rcx
  addq %rcx, %r13⸩

/-- `ps_lines__next:` (17 instructions). -/
def c_next : Program := ⸨prog|
ps_lines__next:
  cmpq 32(%rsp), %rbx
  je ps_lines__done
  movq (%rbx), %rax
  movabsq $8879447481631449723, %rcx
  cmpq %rcx, %rax
  je ps_lines__app
  cmpl $1701388923, %eax
  je ps_lines__lam
  movabsq $7812726597704098427, %rcx
  cmpq %rcx, %rax
  je ps_lines__pi
  cmpl $1852383867, %eax
  je ps_lines__nm
  movabsq $2482736212740350587, %rcx
  cmpq %rcx, %rax
  je ps_lines__cst
  jmp ps_lines__gen⸩

/-- `ps_lines__done:` (5 instructions). -/
def c_done : Program := ⸨prog|
ps_lines__done:
  cmpq $0, 2424888(%r14)
  je ps_lines__out
  xorl %eax, %eax
  leaq 2097152(%r14), %rcx
  leaq 2129920(%r14), %rdx⸩

/-- `ps_lines__wipe:` (13 instructions). -/
def c_wipe : Program := ⸨prog|
ps_lines__wipe:
  movq %rax, 0(%rcx)
  movq %rax, 8(%rcx)
  movq %rax, 16(%rcx)
  movq %rax, 24(%rcx)
  movq %rax, 32(%rcx)
  movq %rax, 40(%rcx)
  movq %rax, 48(%rcx)
  movq %rax, 56(%rcx)
  addq $64, %rcx
  cmpq %rdx, %rcx
  jne ps_lines__wipe
  leaq 2162688(%r14), %rcx
  leaq 2170880(%r14), %rdx⸩

/-- `ps_lines__wipe_namt:` (13 instructions). -/
def c_wipe_namt : Program := ⸨prog|
ps_lines__wipe_namt:
  movq %rax, 0(%rcx)
  movq %rax, 8(%rcx)
  movq %rax, 16(%rcx)
  movq %rax, 24(%rcx)
  movq %rax, 32(%rcx)
  movq %rax, 40(%rcx)
  movq %rax, 48(%rcx)
  movq %rax, 56(%rcx)
  addq $64, %rcx
  cmpq %rdx, %rcx
  jne ps_lines__wipe_namt
  leaq 2359296(%r14), %rcx
  leaq 2367488(%r14), %rdx⸩

/-- `ps_lines__wipe_lstt:` (11 instructions). -/
def c_wipe_lstt : Program := ⸨prog|
ps_lines__wipe_lstt:
  movq %rax, 0(%rcx)
  movq %rax, 8(%rcx)
  movq %rax, 16(%rcx)
  movq %rax, 24(%rcx)
  movq %rax, 32(%rcx)
  movq %rax, 40(%rcx)
  movq %rax, 48(%rcx)
  movq %rax, 56(%rcx)
  addq $64, %rcx
  cmpq %rdx, %rcx
  jne ps_lines__wipe_lstt⸩

/-- `ps_lines__out:` (19 instructions). -/
def c_out : Program := ⸨prog|
ps_lines__out:
  movq %rbx, %rdi
  movq 32(%rsp), %rsi
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  cmpq %rsi, %rdi
  jne ps_plain
  retq
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq⸩

/-- `ps_lines__arg_prev:` (8 instructions). -/
def c_arg_prev : Program := ⸨prog|
ps_lines__arg_prev:
  movzbl (%rdi), %eax
  cmpb 15(%rsp), %al
  jne ps_lines__arg_tab
  movq 1064(%r14), %rax
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask3_no
  movq 1040(%r14), %rcx
  movl -536868804(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask3:` (4 instructions). -/
def c_xmask3 : Program := ⸨prog|
ps_lines__xmask3:
  orl %ecx, 4032(%r14)
  movl %r11d, %esi
  leaq 8(%rdi,%r10), %rdx
  jmp ps_lines__fn⸩

/-- `ps_lines__arg_miss:` (31 instructions). -/
def c_arg_miss : Program := ⸨prog|
ps_lines__arg_miss:
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__arg_rd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__arg_rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__arg_rd_val:` (7 instructions). -/
def c_arg_rd_val : Program := ⸨prog|
ps_lines__arg_rd_val:
  cmpq 1064(%r14), %rax
  jae ps_lines__gen
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %r8d
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask7_no
  movl -536868800(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask7:` (16 instructions). -/
def c_xmask7 : Program := ⸨prog|
ps_lines__xmask7:
  orl %ecx, 4032(%r14)
  movl %ecx, 4044(%r14)
  cmpl $1852187180, (%rdx)
  jne ps_lines__gen
  cmpw $14882, 4(%rdx)
  jne ps_lines__gen
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq 2424888(%r14), %rcx
  ja ps_lines__arg_put
  movq (%rdi), %rax
  movq %rax, 2097152(%r14,%r9,8)
  movl %r8d, 2129920(%r14,%r9,8)
  movl %ecx, 2129924(%r14,%r9,8)
  movl 4044(%r14), %eax
  movl %eax, 3112960(%r14,%r9,4)⸩

/-- `ps_lines__arg_put:` (2 instructions). -/
def c_arg_put : Program := ⸨prog|
ps_lines__arg_put:
  movl %r8d, %esi
  jmp ps_lines__fn⸩

/-- `ps_lines__fnread:` (3 instructions). -/
def c_fnread : Program := ⸨prog|
ps_lines__fnread:
  xorq 0(%rsp), %rax
  shlq $16, %rax
  jne ps_lines__arg_redo⸩

/-- `ps_lines__fnnum:` (32 instructions). -/
def c_fnnum : Program := ⸨prog|
ps_lines__fnnum:
  leaq 6(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__fn_rd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__fn_rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__fn_rd_val:` (7 instructions). -/
def c_fn_rd_val : Program := ⸨prog|
ps_lines__fn_rd_val:
  cmpq 1064(%r14), %rax
  jae ps_lines__gen
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %edi
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask8_no
  movl -536868800(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask8:` (2 instructions). -/
def c_xmask8 : Program := ⸨prog|
ps_lines__xmask8:
  orl %ecx, 4032(%r14)
  jmp ps_lines__app_ie⸩

/-- `ps_lines__arg_redo:` (5 instructions). -/
def c_arg_redo : Program := ⸨prog|
ps_lines__arg_redo:
  movq (%rdi), %rax
  movabsq $-7046029254386353131, %r9
  imulq %rax, %r9
  shrq $52, %r9
  jmp ps_lines__arg_miss⸩

/-- `ps_lines__app_ieread:` (37 instructions). -/
def c_app_ieread : Program := ⸨prog|
ps_lines__app_ieread:
  cmpl $1763847293, (%rdx)
  jne ps_lines__gen
  cmpl $975332713, 3(%rdx)
  jne ps_lines__gen
  movl %edi, %r8d
  leaq 7(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__app_ierd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__app_ierd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__app_ierd_val:` (17 instructions). -/
def c_app_ierd_val : Program := ⸨prog|
ps_lines__app_ierd_val:
  cmpq 1064(%r14), %rax
  jne ps_lines__gen
  cmpw $2685, (%rdx)
  jne ps_lines__gen
  leaq 2(%rdx), %rbx
  movq %rdx, %rcx
  subq %rdi, %rcx
  subq $8, %rcx
  leaq 5(%rcx), %rax
  cmpq $6, %rax
  ja ps_lines__app_dead
  movq (%rdi,%rcx), %r13
  movl %ecx, 16(%rsp)
  movzwl (%rdi), %eax
  movb %al, 15(%rsp)
  movq 8(%rsp), %rbp
  movw %ax, 6(%rsp)⸩

/-- `ps_lines__app_learnt:` (2 instructions). -/
def c_app_learnt : Program := ⸨prog|
ps_lines__app_learnt:
  movl %r8d, %edi
  jmp ps_lines__app_mk⸩

/-- `ps_lines__app_dead:` (7 instructions). -/
def c_app_dead : Program := ⸨prog|
ps_lines__app_dead:
  xorl %r12d, %r12d
  xorl %r13d, %r13d
  movl $0, 16(%rsp)
  movb $-1, 15(%rsp)
  movq 8(%rsp), %rbp
  movw $-1, 6(%rsp)
  jmp ps_lines__app_learnt⸩

/-- `ps_lines__carry:` (7 instructions). -/
def c_carry : Program := ⸨prog|
ps_lines__carry:
  movq %r13, %rcx
  shrq $48, %rcx
  cmpb $57, %cl
  je ps_lines__carry1
  movabsq $-648236871364640768, %rcx
  addq %rcx, %r13
  jmp ps_lines__next⸩

/-- `ps_lines__carry1:` (7 instructions). -/
def c_carry1 : Program := ⸨prog|
ps_lines__carry1:
  movq %r13, %rcx
  shrq $40, %rcx
  cmpb $57, %cl
  je ps_lines__carry2
  movabsq $-651050521620119552, %rcx
  addq %rcx, %r13
  jmp ps_lines__next⸩

/-- `ps_lines__carry2:` (7 instructions). -/
def c_carry2 : Program := ⸨prog|
ps_lines__carry2:
  movq %r13, %rcx
  shrq $32, %rcx
  cmpb $57, %cl
  je ps_lines__carry3
  movabsq $-651061512441430016, %rcx
  addq %rcx, %r13
  jmp ps_lines__next⸩

/-- `ps_lines__carry3:` (7 instructions). -/
def c_carry3 : Program := ⸨prog|
ps_lines__carry3:
  xorl %r12d, %r12d
  xorl %r13d, %r13d
  movl $0, 16(%rsp)
  movb $-1, 15(%rsp)
  movq 8(%rsp), %rbp
  movw $-1, 6(%rsp)
  jmp ps_lines__next⸩

/-- `ps_lines__lam:` (15 instructions). -/
def c_lam : Program := ⸨prog|
ps_lines__lam:
  cmpw $14882, 4(%rbx)
  jne ps_lines__gen
  movslq 16(%rsp), %r10
  cmpl 2425088(%r14), %r10d
  jne ps_lines__lam_nine
  testq %rbp, %rbp
  js ps_lines__lam_old
  leaq 3(%r11), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__lam_old
  subq $20, 24(%rsp)
  jl ps_lines__lam_old
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  jmp ps_lines__kl⸩

/-- `ps_lines__lam_nine:` (12 instructions). -/
def c_lam_nine : Program := ⸨prog|
ps_lines__lam_nine:
  cmpl $1, %r10d
  jne ps_lines__lam_old
  testq %rbp, %rbp
  js ps_lines__lam_old
  leaq 3(%r11), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__lam_old
  subq $20, 24(%rsp)
  jl ps_lines__lam_old
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  jmp ps_lines__ql⸩

/-- `ps_lines__lam_old:` (6 instructions). -/
def c_lam_old : Program := ⸨prog|
ps_lines__lam_old:
  cmpq %r13, 6(%rbx,%r10)
  jne ps_lines__lam_ieread
  movzbl 6(%rbx), %eax
  cmpb 15(%rsp), %al
  jne ps_lines__lam_ieread
  leaq 14(%rbx,%r10), %rdx⸩

/-- `ps_lines__lam_keys:` (15 instructions). -/
def c_lam_keys : Program := ⸨prog|
ps_lines__lam_keys:
  movabsq $8879447468495610412, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  movabsq $7306085894398835514, %rcx
  cmpq %rcx, 6(%rdx)
  jne ps_lines__gen
  movabsq $2466321607793985906, %rcx
  cmpq %rcx, 14(%rdx)
  jne ps_lines__gen
  leaq 22(%rdx), %rdi
  movabsq $2482728545989059940, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__lambi1
  leaq 8(%rdi), %rdx
  jmp ps_lines__lam_body⸩

/-- `ps_lines__lambi1:` (7 instructions). -/
def c_lambi1 : Program := ⸨prog|
ps_lines__lambi1:
  movabsq $8388345085396282729, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__lambi2
  cmpb $34, 8(%rdi)
  jne ps_lines__gen
  leaq 9(%rdi), %rdx
  jmp ps_lines__lam_body⸩

/-- `ps_lines__lambi2:` (9 instructions). -/
def c_lambi2 : Program := ⸨prog|
ps_lines__lambi2:
  movabsq $7813865515741572713, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__lambi3
  cmpl $1953063785, 8(%rdi)
  jne ps_lines__gen
  cmpb $34, 12(%rdi)
  jne ps_lines__gen
  leaq 13(%rdi), %rdx
  jmp ps_lines__lam_body⸩

/-- `ps_lines__lambi3:` (8 instructions). -/
def c_lambi3 : Program := ⸨prog|
ps_lines__lambi3:
  movabsq $7874953393753715827, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__gen
  cmpl $1667853424, 8(%rdi)
  jne ps_lines__gen
  cmpl $578054499, 11(%rdi)
  jne ps_lines__gen
  leaq 15(%rdi), %rdx⸩

/-- `ps_lines__lam_body:` (13 instructions). -/
def c_lam_body : Program := ⸨prog|
ps_lines__lam_body:
  movabsq $4189044075680375340, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  cmpq %r12, 8(%rdx,%r10)
  jne ps_lines__lam_bread
  movzbl 8(%rdx), %eax
  cmpb 15(%rsp), %al
  jne ps_lines__lam_bread
  movq 1064(%r14), %rax
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask5_no
  movq 1040(%r14), %rcx
  movl -536868804(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask5:` (3 instructions). -/
def c_xmask5 : Program := ⸨prog|
ps_lines__xmask5:
  orl %ecx, 4032(%r14)
  movl %r11d, %esi
  leaq 16(%rdx,%r10), %rdx⸩

/-- `ps_lines__lam_name:` (19 instructions). -/
def c_lam_name : Program := ⸨prog|
ps_lines__lam_name:
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__gen
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__lam_nm_zero⸩

/-- `ps_lines__lam_nm_val:` (6 instructions). -/
def c_lam_nm_val : Program := ⸨prog|
ps_lines__lam_nm_val:
  shrl $3, %ecx
  leaq (%rdi,%rcx), %rdx
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  leaq 8(%rdx), %rdi⸩

/-- `ps_lines__lam_ty_tab:` (15 instructions). -/
def c_lam_ty_tab : Program := ⸨prog|
ps_lines__lam_ty_tab:
  movq (%rdi), %rax
  movabsq $-7046029254386353131, %r9
  imulq %rax, %r9
  shrq $52, %r9
  cmpq 2097152(%r14,%r9,8), %rax
  jne ps_lines__lam_ty_miss
  movl 2129924(%r14,%r9,8), %edx
  addq %rdi, %rdx
  movl 2129920(%r14,%r9,8), %edi
  movl 3112960(%r14,%r9,4), %ecx
  orl %ecx, 4032(%r14)
  cmpw $32125, (%rdx)
  jne ps_lines__lam_ty_redo
  cmpb $10, 2(%rdx)
  jne ps_lines__lam_ty_redo⸩

/-- `ps_lines__lam_end:` (3 instructions). -/
def c_lam_end : Program := ⸨prog|
ps_lines__lam_end:
  leaq 3(%rdx), %rbx
  callq st_mk_lam
  jmp ps_lines__made⸩

/-- `ps_lines__lam_ieread:` (32 instructions). -/
def c_lam_ieread : Program := ⸨prog|
ps_lines__lam_ieread:
  leaq 6(%rbx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__lam_ierd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__lam_ierd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__lam_ierd_val:` (10 instructions). -/
def c_lam_ierd_val : Program := ⸨prog|
ps_lines__lam_ierd_val:
  cmpq 1064(%r14), %rax
  jne ps_lines__gen
  xorl %r12d, %r12d
  xorl %r13d, %r13d
  movl $0, 16(%rsp)
  movb $-1, 15(%rsp)
  movq 8(%rsp), %rbp
  movw $-1, 6(%rsp)
  xorl %r10d, %r10d
  jmp ps_lines__lam_keys⸩

/-- `ps_lines__lam_bread:` (32 instructions). -/
def c_lam_bread : Program := ⸨prog|
ps_lines__lam_bread:
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__lam_brd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__lam_brd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__lam_brd_val:` (7 instructions). -/
def c_lam_brd_val : Program := ⸨prog|
ps_lines__lam_brd_val:
  cmpq 1064(%r14), %rax
  jae ps_lines__gen
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %esi
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask9_no
  movl -536868800(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask9:` (2 instructions). -/
def c_xmask9 : Program := ⸨prog|
ps_lines__xmask9:
  orl %ecx, 4032(%r14)
  jmp ps_lines__lam_name⸩

/-- `ps_lines__lam_ty_miss:` (31 instructions). -/
def c_lam_ty_miss : Program := ⸨prog|
ps_lines__lam_ty_miss:
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__lam_ty_rd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__lam_ty_rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__lam_ty_rd_val:` (7 instructions). -/
def c_lam_ty_rd_val : Program := ⸨prog|
ps_lines__lam_ty_rd_val:
  cmpq 1064(%r14), %rax
  jae ps_lines__gen
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %r8d
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask10_no
  movl -536868800(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask10:` (16 instructions). -/
def c_xmask10 : Program := ⸨prog|
ps_lines__xmask10:
  orl %ecx, 4032(%r14)
  movl %ecx, 4044(%r14)
  cmpw $32125, (%rdx)
  jne ps_lines__gen
  cmpb $10, 2(%rdx)
  jne ps_lines__gen
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq 2424888(%r14), %rcx
  ja ps_lines__lam_ty_put
  movq (%rdi), %rax
  movq %rax, 2097152(%r14,%r9,8)
  movl %r8d, 2129920(%r14,%r9,8)
  movl %ecx, 2129924(%r14,%r9,8)
  movl 4044(%r14), %eax
  movl %eax, 3112960(%r14,%r9,4)⸩

/-- `ps_lines__lam_ty_put:` (2 instructions). -/
def c_lam_ty_put : Program := ⸨prog|
ps_lines__lam_ty_put:
  movl %r8d, %edi
  jmp ps_lines__lam_end⸩

/-- `ps_lines__lam_ty_redo:` (6 instructions). -/
def c_lam_ty_redo : Program := ⸨prog|
ps_lines__lam_ty_redo:
  leaq -8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $-7046029254386353131, %r9
  imulq %rax, %r9
  shrq $52, %r9
  jmp ps_lines__lam_ty_miss⸩

/-- `ps_lines__pi:` (13 instructions). -/
def c_pi : Program := ⸨prog|
ps_lines__pi:
  movslq 16(%rsp), %r10
  cmpl 2425088(%r14), %r10d
  jne ps_lines__pi_nine
  testq %rbp, %rbp
  js ps_lines__pi_old
  leaq 3(%r11), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__pi_old
  subq $20, 24(%rsp)
  jl ps_lines__pi_old
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  jmp ps_lines__kp⸩

/-- `ps_lines__pi_nine:` (12 instructions). -/
def c_pi_nine : Program := ⸨prog|
ps_lines__pi_nine:
  cmpl $1, %r10d
  jne ps_lines__pi_old
  testq %rbp, %rbp
  js ps_lines__pi_old
  leaq 3(%r11), %rax
  cmpq 72(%r14), %rax
  jne ps_lines__pi_old
  subq $20, 24(%rsp)
  jl ps_lines__pi_old
  movq 1064(%r14), %r9
  movq 1040(%r14), %r8
  jmp ps_lines__qp⸩

/-- `ps_lines__pi_old:` (15 instructions). -/
def c_pi_old : Program := ⸨prog|
ps_lines__pi_old:
  cmpl $574975084, 6(%rbx)
  jne ps_lines__gen
  movabsq $7306085894398835514, %rcx
  cmpq %rcx, 10(%rbx)
  jne ps_lines__gen
  movabsq $2466321607793985906, %rcx
  cmpq %rcx, 18(%rbx)
  jne ps_lines__gen
  movslq 16(%rsp), %r10
  leaq 26(%rbx), %rdi
  movabsq $2482728545989059940, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__pibi1
  leaq 8(%rdi), %rdx
  jmp ps_lines__pi_body⸩

/-- `ps_lines__pibi1:` (7 instructions). -/
def c_pibi1 : Program := ⸨prog|
ps_lines__pibi1:
  movabsq $8388345085396282729, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__pibi2
  cmpb $34, 8(%rdi)
  jne ps_lines__gen
  leaq 9(%rdi), %rdx
  jmp ps_lines__pi_body⸩

/-- `ps_lines__pibi2:` (9 instructions). -/
def c_pibi2 : Program := ⸨prog|
ps_lines__pibi2:
  movabsq $7813865515741572713, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__pibi3
  cmpl $1953063785, 8(%rdi)
  jne ps_lines__gen
  cmpb $34, 12(%rdi)
  jne ps_lines__gen
  leaq 13(%rdi), %rdx
  jmp ps_lines__pi_body⸩

/-- `ps_lines__pibi3:` (8 instructions). -/
def c_pibi3 : Program := ⸨prog|
ps_lines__pibi3:
  movabsq $7874953393753715827, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__gen
  cmpl $1667853424, 8(%rdi)
  jne ps_lines__gen
  cmpl $578054499, 11(%rdi)
  jne ps_lines__gen
  leaq 15(%rdi), %rdx⸩

/-- `ps_lines__pi_body:` (13 instructions). -/
def c_pi_body : Program := ⸨prog|
ps_lines__pi_body:
  movabsq $4189044075680375340, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  cmpq %r12, 8(%rdx,%r10)
  jne ps_lines__pi_bread
  movzbl 8(%rdx), %eax
  cmpb 15(%rsp), %al
  jne ps_lines__pi_bread
  movq 1064(%r14), %rax
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask6_no
  movq 1040(%r14), %rcx
  movl -536868804(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask6:` (3 instructions). -/
def c_xmask6 : Program := ⸨prog|
ps_lines__xmask6:
  orl %ecx, 4032(%r14)
  movl %r11d, %esi
  leaq 16(%rdx,%r10), %rdx⸩

/-- `ps_lines__pi_name:` (19 instructions). -/
def c_pi_name : Program := ⸨prog|
ps_lines__pi_name:
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__gen
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__pi_nm_zero⸩

/-- `ps_lines__pi_nm_val:` (6 instructions). -/
def c_pi_nm_val : Program := ⸨prog|
ps_lines__pi_nm_val:
  shrl $3, %ecx
  leaq (%rdi,%rcx), %rdx
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  leaq 8(%rdx), %rdi⸩

/-- `ps_lines__pi_ty_tab:` (11 instructions). -/
def c_pi_ty_tab : Program := ⸨prog|
ps_lines__pi_ty_tab:
  movq (%rdi), %rax
  movabsq $-7046029254386353131, %r9
  imulq %rax, %r9
  shrq $52, %r9
  cmpq 2097152(%r14,%r9,8), %rax
  jne ps_lines__pi_ty_miss
  movl 2129924(%r14,%r9,8), %edx
  addq %rdi, %rdx
  movl 2129920(%r14,%r9,8), %edi
  movl 3112960(%r14,%r9,4), %ecx
  orl %ecx, 4032(%r14)⸩

/-- `ps_lines__pi_ie:` (7 instructions). -/
def c_pi_ie : Program := ⸨prog|
ps_lines__pi_ie:
  cmpq %rbp, (%rdx)
  jne ps_lines__pi_ieread
  cmpq %r13, 7(%rdx,%r10)
  jne ps_lines__pi_ieread
  cmpw $2685, 15(%rdx,%r10)
  jne ps_lines__gen
  leaq 17(%rdx,%r10), %rbx⸩

/-- `ps_lines__pi_mk:` (2 instructions). -/
def c_pi_mk : Program := ⸨prog|
ps_lines__pi_mk:
  callq st_mk_pi
  jmp ps_lines__made⸩

/-- `ps_lines__pi_bread:` (32 instructions). -/
def c_pi_bread : Program := ⸨prog|
ps_lines__pi_bread:
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__pi_brd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__pi_brd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__pi_brd_val:` (7 instructions). -/
def c_pi_brd_val : Program := ⸨prog|
ps_lines__pi_brd_val:
  cmpq 1064(%r14), %rax
  jae ps_lines__gen
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %esi
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask11_no
  movl -536868800(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask11:` (2 instructions). -/
def c_xmask11 : Program := ⸨prog|
ps_lines__xmask11:
  orl %ecx, 4032(%r14)
  jmp ps_lines__pi_name⸩

/-- `ps_lines__pi_ieread:` (37 instructions). -/
def c_pi_ieread : Program := ⸨prog|
ps_lines__pi_ieread:
  cmpl $1763847293, (%rdx)
  jne ps_lines__pi_ty_redo
  cmpl $975332713, 3(%rdx)
  jne ps_lines__pi_ty_redo
  movl %edi, %r8d
  leaq 7(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__pi_ierd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__pi_ierd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__pi_ierd_val:` (17 instructions). -/
def c_pi_ierd_val : Program := ⸨prog|
ps_lines__pi_ierd_val:
  cmpq 1064(%r14), %rax
  jne ps_lines__gen
  cmpw $2685, (%rdx)
  jne ps_lines__gen
  leaq 2(%rdx), %rbx
  movq %rdx, %rcx
  subq %rdi, %rcx
  subq $8, %rcx
  leaq 5(%rcx), %rax
  cmpq $6, %rax
  ja ps_lines__pi_dead
  movq (%rdi,%rcx), %r13
  movl %ecx, 16(%rsp)
  movzwl (%rdi), %eax
  movb %al, 15(%rsp)
  movq 8(%rsp), %rbp
  movw %ax, 6(%rsp)⸩

/-- `ps_lines__pi_learnt:` (2 instructions). -/
def c_pi_learnt : Program := ⸨prog|
ps_lines__pi_learnt:
  movl %r8d, %edi
  jmp ps_lines__pi_mk⸩

/-- `ps_lines__pi_dead:` (7 instructions). -/
def c_pi_dead : Program := ⸨prog|
ps_lines__pi_dead:
  xorl %r12d, %r12d
  xorl %r13d, %r13d
  movl $0, 16(%rsp)
  movb $-1, 15(%rsp)
  movq 8(%rsp), %rbp
  movw $-1, 6(%rsp)
  jmp ps_lines__pi_learnt⸩

/-- `ps_lines__pi_ty_miss:` (31 instructions). -/
def c_pi_ty_miss : Program := ⸨prog|
ps_lines__pi_ty_miss:
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__pi_ty_rd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__pi_ty_rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__pi_ty_rd_val:` (7 instructions). -/
def c_pi_ty_rd_val : Program := ⸨prog|
ps_lines__pi_ty_rd_val:
  cmpq 1064(%r14), %rax
  jae ps_lines__gen
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %r8d
  cmpq 4048(%r14), %rax
  jae ps_lines__xmask12_no
  movl -536868800(%rcx,%rax,4), %ecx⸩

/-- `ps_lines__xmask12:` (16 instructions). -/
def c_xmask12 : Program := ⸨prog|
ps_lines__xmask12:
  orl %ecx, 4032(%r14)
  movl %ecx, 4044(%r14)
  cmpl $1763847293, (%rdx)
  jne ps_lines__gen
  cmpl $975332713, 3(%rdx)
  jne ps_lines__gen
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq 2424888(%r14), %rcx
  ja ps_lines__pi_ty_put
  movq (%rdi), %rax
  movq %rax, 2097152(%r14,%r9,8)
  movl %r8d, 2129920(%r14,%r9,8)
  movl %ecx, 2129924(%r14,%r9,8)
  movl 4044(%r14), %eax
  movl %eax, 3112960(%r14,%r9,4)⸩

/-- `ps_lines__pi_ty_put:` (2 instructions). -/
def c_pi_ty_put : Program := ⸨prog|
ps_lines__pi_ty_put:
  movl %r8d, %edi
  jmp ps_lines__pi_ie⸩

/-- `ps_lines__pi_ty_redo:` (6 instructions). -/
def c_pi_ty_redo : Program := ⸨prog|
ps_lines__pi_ty_redo:
  leaq -8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $-7046029254386353131, %r9
  imulq %rax, %r9
  shrq $52, %r9
  jmp ps_lines__pi_ty_miss⸩

/-- `ps_lines__nm:` (7 instructions). -/
def c_nm : Program := ⸨prog|
ps_lines__nm:
  cmpw $14882, 4(%rbx)
  jne ps_lines__gen
  movslq 2424848(%r14), %r10
  movq 2424832(%r14), %rax
  cmpq %rax, 6(%rbx,%r10)
  jne ps_lines__nm_read
  leaq 14(%rbx,%r10), %rdx⸩

/-- `ps_lines__nm_known:` (14 instructions). -/
def c_nm_known : Program := ⸨prog|
ps_lines__nm_known:
  movq (%rdx), %rax
  movabsq $8879447490289672748, %rcx
  cmpq %rcx, %rax
  jne ps_lines__nm_num
  movabsq $4189022145589967674, %rcx
  cmpq %rcx, 6(%rdx)
  jne ps_lines__gen
  leaq 14(%rdx), %rdi
  movq 2424840(%r14), %rax
  cmpq %rax, (%rdi,%r10)
  jne ps_lines__ns_tab
  movl 2424856(%r14), %r8d
  leaq 8(%rdi,%r10), %rdx
  jmp ps_lines__ns_pre⸩

/-- `ps_lines__ns_tab:` (9 instructions). -/
def c_ns_tab : Program := ⸨prog|
ps_lines__ns_tab:
  movq (%rdi), %rax
  movabsq $-7046029254386353131, %r9
  imulq %rax, %r9
  shrq $54, %r9
  cmpq 2162688(%r14,%r9,8), %rax
  jne ps_lines__ns_miss
  movl 2195460(%r14,%r9,8), %edx
  addq %rdi, %rdx
  movl 2195456(%r14,%r9,8), %r8d⸩

/-- `ps_lines__ns_pre:` (5 instructions). -/
def c_ns_pre : Program := ⸨prog|
ps_lines__ns_pre:
  movabsq $2466321620914086444, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  leaq 8(%rdx), %rdi
  movq %rdi, %rdx⸩

/-- `ps_lines__ns_scan:` (20 instructions). -/
def c_ns_scan : Program := ⸨prog|
ps_lines__ns_scan:
  movq (%rdx), %rax
  movabsq $6944656592455360608, %rcx
  addq %rax, %rcx
  movabsq $2459565876494606882, %rsi
  xorq %rax, %rsi
  movabsq $9187201950435737471, %r9
  addq %r9, %rsi
  andq %rsi, %rcx
  movabsq $6655295901103053916, %rsi
  xorq %rax, %rsi
  movabsq $9187201950435737471, %r9
  addq %r9, %rsi
  andq %rsi, %rcx
  notq %rcx
  orq %rax, %rcx
  movabsq $-9187201950435737472, %r9
  andq %r9, %rcx
  jne ps_lines__ns_stop
  addq $8, %rdx
  jmp ps_lines__ns_scan⸩

/-- `ps_lines__ns_stop:` (23 instructions). -/
def c_ns_stop : Program := ⸨prog|
ps_lines__ns_stop:
  bswapq %rcx
  bsrq %rcx, %rax
  xorl $63, %eax
  shrl $3, %eax
  addq %rax, %rdx
  cmpl $175996194, (%rdx)
  jne ps_lines__gen
  movq 1048(%r14), %rcx
  cmpq 1072(%r14), %rcx
  jae ps_lines__gen
  leaq 4(%rdx), %rbx
  movq %rdx, %rsi
  subq %rdi, %rsi
  movl %r8d, 20(%rsp)
  movl %r11d, 2424852(%r14)
  movq %rsi, %rax
  shrq $4, %rax
  addq $6, %rax
  subq %rax, 24(%rsp)
  callq st_intern_str
  movl 20(%rsp), %edi
  movl %eax, %esi
  callq st_mk_nstr⸩

/-- `ps_lines__nm_made:` (15 instructions). -/
def c_nm_made : Program := ⸨prog|
ps_lines__nm_made:
  movq 1048(%r14), %rcx
  movq 1024(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  movl %eax, 2424856(%r14)
  addq $1, 1048(%r14)
  movl 2424852(%r14), %r11d
  movq 2424832(%r14), %rax
  movq %rax, 2424840(%r14)
  movabsq $4107282860161892352, %rcx
  cmpq %rcx, %rax
  jae ps_lines__nm_carry
  movabsq $72057594037927936, %rcx
  addq %rcx, %rax
  movq %rax, 2424832(%r14)
  jmp ps_lines__next⸩

/-- `ps_lines__nm_carry:` (10 instructions). -/
def c_nm_carry : Program := ⸨prog|
ps_lines__nm_carry:
  movq %rax, %rcx
  shrq $48, %rcx
  subl $48, %ecx
  andl $255, %ecx
  cmpl $9, %ecx
  jae ps_lines__nm_none
  movabsq $-648236871364640768, %rcx
  addq %rcx, %rax
  movq %rax, 2424832(%r14)
  jmp ps_lines__next⸩

/-- `ps_lines__nm_none:` (4 instructions). -/
def c_nm_none : Program := ⸨prog|
ps_lines__nm_none:
  movq $0, 2424832(%r14)
  movq $0, 2424840(%r14)
  movl $-6, 2424848(%r14)
  jmp ps_lines__next⸩

/-- `ps_lines__nm_num:` (37 instructions). -/
def c_nm_num : Program := ⸨prog|
ps_lines__nm_num:
  movabsq $8879447468831285804, %rcx
  cmpq %rcx, %rax
  jne ps_lines__gen
  cmpl $975333666, 8(%rdx)
  jne ps_lines__gen
  leaq 12(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__nn_i_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__nn_i_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__nn_i_val:` (12 instructions). -/
def c_nn_i_val : Program := ⸨prog|
ps_lines__nn_i_val:
  movq %rax, %rsi
  cmpl $1919951404, (%rdx)
  jne ps_lines__gen
  cmpl $975332722, 3(%rdx)
  jne ps_lines__gen
  leaq 7(%rdx), %rdi
  movq 2424840(%r14), %rax
  cmpq %rax, (%rdi,%r10)
  jne ps_lines__nn_tab
  movl 2424856(%r14), %r8d
  leaq 8(%rdi,%r10), %rdx
  jmp ps_lines__nn_pre⸩

/-- `ps_lines__nn_tab:` (9 instructions). -/
def c_nn_tab : Program := ⸨prog|
ps_lines__nn_tab:
  movq (%rdi), %rax
  movabsq $-7046029254386353131, %r9
  imulq %rax, %r9
  shrq $54, %r9
  cmpq 2162688(%r14,%r9,8), %rax
  jne ps_lines__nn_miss
  movl 2195460(%r14,%r9,8), %edx
  addq %rdi, %rdx
  movl 2195456(%r14,%r9,8), %r8d⸩

/-- `ps_lines__nn_pre:` (13 instructions). -/
def c_nn_pre : Program := ⸨prog|
ps_lines__nn_pre:
  cmpw $32125, (%rdx)
  jne ps_lines__gen
  cmpb $10, 2(%rdx)
  jne ps_lines__gen
  movq 1048(%r14), %rcx
  cmpq 1072(%r14), %rcx
  jae ps_lines__gen
  leaq 3(%rdx), %rbx
  movl %r8d, %edi
  movl %r11d, 2424852(%r14)
  subq $3, 24(%rsp)
  callq st_mk_nnum
  jmp ps_lines__nm_made⸩

/-- `ps_lines__nm_read:` (32 instructions). -/
def c_nm_read : Program := ⸨prog|
ps_lines__nm_read:
  leaq 6(%rbx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__nm_rd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__nm_rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__nm_rd_val:` (14 instructions). -/
def c_nm_rd_val : Program := ⸨prog|
ps_lines__nm_rd_val:
  cmpq 1048(%r14), %rax
  jne ps_lines__gen
  movq %rdx, %rcx
  subq %rdi, %rcx
  subq $8, %rcx
  leaq 5(%rcx), %rax
  cmpq $5, %rax
  ja ps_lines__nm_long
  movq (%rdi,%rcx), %rax
  movq %rax, 2424832(%r14)
  movq $0, 2424840(%r14)
  movl %ecx, 2424848(%r14)
  movq $-6, %r10
  jmp ps_lines__nm_known⸩

/-- `ps_lines__nm_long:` (5 instructions). -/
def c_nm_long : Program := ⸨prog|
ps_lines__nm_long:
  movq $0, 2424832(%r14)
  movq $0, 2424840(%r14)
  movl $-6, 2424848(%r14)
  movq $-6, %r10
  jmp ps_lines__nm_known⸩

/-- `ps_lines__ns_miss:` (31 instructions). -/
def c_ns_miss : Program := ⸨prog|
ps_lines__ns_miss:
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__ns_rd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__ns_rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__ns_rd_val:` (13 instructions). -/
def c_ns_rd_val : Program := ⸨prog|
ps_lines__ns_rd_val:
  cmpq 1048(%r14), %rax
  jae ps_lines__gen
  movq 1024(%r14), %rcx
  movl (%rcx,%rax,4), %eax
  movl %eax, %r8d
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq 2424888(%r14), %rcx
  ja ps_lines__ns_put
  movq (%rdi), %rax
  movq %rax, 2162688(%r14,%r9,8)
  movl %r8d, 2195456(%r14,%r9,8)
  movl %ecx, 2195460(%r14,%r9,8)⸩

/-- `ps_lines__ns_put:` (1 instructions). -/
def c_ns_put : Program := ⸨prog|
ps_lines__ns_put:
  jmp ps_lines__ns_pre⸩

/-- `ps_lines__nn_miss:` (31 instructions). -/
def c_nn_miss : Program := ⸨prog|
ps_lines__nn_miss:
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__nn_rd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__nn_rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__nn_rd_val:` (13 instructions). -/
def c_nn_rd_val : Program := ⸨prog|
ps_lines__nn_rd_val:
  cmpq 1048(%r14), %rax
  jae ps_lines__gen
  movq 1024(%r14), %rcx
  movl (%rcx,%rax,4), %eax
  movl %eax, %r8d
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq 2424888(%r14), %rcx
  ja ps_lines__nn_put
  movq (%rdi), %rax
  movq %rax, 2162688(%r14,%r9,8)
  movl %r8d, 2195456(%r14,%r9,8)
  movl %ecx, 2195460(%r14,%r9,8)⸩

/-- `ps_lines__nn_put:` (1 instructions). -/
def c_nn_put : Program := ⸨prog|
ps_lines__nn_put:
  jmp ps_lines__nn_pre⸩

/-- `ps_lines__cst:` (38 instructions). -/
def c_cst : Program := ⸨prog|
ps_lines__cst:
  movabsq $2478507435164334906, %rcx
  cmpq %rcx, 8(%rbx)
  jne ps_lines__gen
  cmpb $58, 16(%rbx)
  jne ps_lines__gen
  movslq 16(%rsp), %r10
  leaq 17(%rbx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__cn_rd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__cn_rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__cn_rd_val:` (20 instructions). -/
def c_cn_rd_val : Program := ⸨prog|
ps_lines__cn_rd_val:
  cmpq 1048(%r14), %rax
  jae ps_lines__gen
  movq 1024(%r14), %rcx
  movl (%rcx,%rax,4), %r8d
  cmpl $1937056300, (%rdx)
  jne ps_lines__gen
  cmpl $1530536563, 3(%rdx)
  jne ps_lines__gen
  leaq 7(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $-7046029254386353131, %r9
  imulq %rax, %r9
  shrq $54, %r9
  cmpq 2359296(%r14,%r9,8), %rax
  jne ps_lines__cl_miss
  movl 2392068(%r14,%r9,8), %edx
  addq %rdi, %rdx
  movl 2392064(%r14,%r9,8), %esi
  movl 3129344(%r14,%r9,4), %ecx
  orl %ecx, 4032(%r14)⸩

/-- `ps_lines__cl_hit:` (8 instructions). -/
def c_cl_hit : Program := ⸨prog|
ps_lines__cl_hit:
  cmpq %rbp, (%rdx)
  jne ps_lines__gen
  cmpq %r13, 7(%rdx,%r10)
  jne ps_lines__gen
  cmpw $2685, 15(%rdx,%r10)
  jne ps_lines__gen
  leaq 17(%rdx,%r10), %rbx
  movl %r8d, %edi⸩

/-- `ps_lines__cst_mk:` (2 instructions). -/
def c_cst_mk : Program := ⸨prog|
ps_lines__cst_mk:
  callq st_mk_const
  jmp ps_lines__made⸩

/-- `ps_lines__cl_miss:` (6 instructions). -/
def c_cl_miss : Program := ⸨prog|
ps_lines__cl_miss:
  movl %r8d, 20(%rsp)
  movq %rdi, %r8
  xorl %esi, %esi
  leaq 1(%rdi), %rdx
  cmpb $93, (%rdi)
  je ps_lines__cl_end⸩

/-- `ps_lines__cl_next:` (31 instructions). -/
def c_cl_next : Program := ⸨prog|
ps_lines__cl_next:
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__cl_rd_eight
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__gen
  testb %al, %al
  je ps_lines__cl_rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_lines__cl_rd_val:` (7 instructions). -/
def c_cl_rd_val : Program := ⸨prog|
ps_lines__cl_rd_val:
  cmpq 1056(%r14), %rax
  jae ps_lines__gen
  movq 1032(%r14), %rcx
  movl $-2147483648, %edi
  cmpq $131072, %rax
  jae ps_lines__lmask13
  movl 57741376(%r14,%rax,4), %edi⸩

/-- `ps_lines__lmask13:` (14 instructions). -/
def c_lmask13 : Program := ⸨prog|
ps_lines__lmask13:
  orl %edi, 4032(%r14)
  movl (%rcx,%rax,4), %eax
  movl %eax, 2424896(%r14,%rsi,4)
  addq $1, %rsi
  movzbl (%rdx), %eax
  addq $1, %rdx
  cmpb $93, %al
  je ps_lines__cl_end
  cmpb $44, %al
  jne ps_lines__gen
  cmpq $32, %rsi
  jae ps_lines__gen
  movq %rdx, %rdi
  jmp ps_lines__cl_next⸩

/-- `ps_lines__cl_end:` (30 instructions). -/
def c_cl_end : Program := ⸨prog|
ps_lines__cl_end:
  movq %rdx, %rcx
  subq %r8, %rcx
  movq %rcx, 2424864(%r14)
  cmpq %rbp, (%rdx)
  jne ps_lines__gen
  cmpq %r13, 7(%rdx,%r10)
  jne ps_lines__gen
  cmpw $2685, 15(%rdx,%r10)
  jne ps_lines__gen
  leaq 17(%rdx,%r10), %rbx
  movq %r8, 2424872(%r14)
  movq %r9, 2424880(%r14)
  leaq 2424896(%r14), %rdi
  movq $0, 24(%rsp)
  callq st_mk_llist
  movl %eax, %esi
  movl 20(%rsp), %edi
  movq 2424864(%r14), %rcx
  cmpq 2424888(%r14), %rcx
  ja ps_lines__cst_mk
  movq 2424872(%r14), %rdi
  movq 2424880(%r14), %r9
  movq (%rdi), %rax
  movq %rax, 2359296(%r14,%r9,8)
  movl %esi, 2392064(%r14,%r9,8)
  movl %ecx, 2392068(%r14,%r9,8)
  movl 4032(%r14), %eax
  movl %eax, 3129344(%r14,%r9,4)
  movl 20(%rsp), %edi
  jmp ps_lines__cst_mk⸩

/-- `ps_lines__arg_rd_zero:` (5 instructions). -/
def c_arg_rd_zero : Program := ⸨prog|
ps_lines__arg_rd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__arg_rd_val⸩

/-- `ps_lines__arg_rd_eight:` (20 instructions). -/
def c_arg_rd_eight : Program := ⸨prog|
ps_lines__arg_rd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  cmpb $44, (%rdx)
  je ps_lines__arg_rd_val
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__arg_rd_val⸩

/-- `ps_lines__arg_rd_more:` (12 instructions). -/
def c_arg_rd_more : Program := ⸨prog|
ps_lines__arg_rd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__arg_rd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__arg_rd_val⸩

/-- `ps_lines__fn_rd_zero:` (5 instructions). -/
def c_fn_rd_zero : Program := ⸨prog|
ps_lines__fn_rd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__fn_rd_val⸩

/-- `ps_lines__fn_rd_eight:` (20 instructions). -/
def c_fn_rd_eight : Program := ⸨prog|
ps_lines__fn_rd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  cmpb $125, (%rdx)
  je ps_lines__fn_rd_val
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__fn_rd_val⸩

/-- `ps_lines__fn_rd_more:` (12 instructions). -/
def c_fn_rd_more : Program := ⸨prog|
ps_lines__fn_rd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__fn_rd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__fn_rd_val⸩

/-- `ps_lines__app_ierd_zero:` (5 instructions). -/
def c_app_ierd_zero : Program := ⸨prog|
ps_lines__app_ierd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__app_ierd_val⸩

/-- `ps_lines__app_ierd_eight:` (18 instructions). -/
def c_app_ierd_eight : Program := ⸨prog|
ps_lines__app_ierd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__app_ierd_val⸩

/-- `ps_lines__app_ierd_more:` (12 instructions). -/
def c_app_ierd_more : Program := ⸨prog|
ps_lines__app_ierd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__app_ierd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__app_ierd_val⸩

/-- `ps_lines__lam_nm_zero:` (3 instructions). -/
def c_lam_nm_zero : Program := ⸨prog|
ps_lines__lam_nm_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  jmp ps_lines__lam_nm_val⸩

/-- `ps_lines__lam_ierd_zero:` (5 instructions). -/
def c_lam_ierd_zero : Program := ⸨prog|
ps_lines__lam_ierd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__lam_ierd_val⸩

/-- `ps_lines__lam_ierd_eight:` (18 instructions). -/
def c_lam_ierd_eight : Program := ⸨prog|
ps_lines__lam_ierd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__lam_ierd_val⸩

/-- `ps_lines__lam_ierd_more:` (12 instructions). -/
def c_lam_ierd_more : Program := ⸨prog|
ps_lines__lam_ierd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__lam_ierd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__lam_ierd_val⸩

/-- `ps_lines__lam_brd_zero:` (5 instructions). -/
def c_lam_brd_zero : Program := ⸨prog|
ps_lines__lam_brd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__lam_brd_val⸩

/-- `ps_lines__lam_brd_eight:` (18 instructions). -/
def c_lam_brd_eight : Program := ⸨prog|
ps_lines__lam_brd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__lam_brd_val⸩

/-- `ps_lines__lam_brd_more:` (12 instructions). -/
def c_lam_brd_more : Program := ⸨prog|
ps_lines__lam_brd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__lam_brd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__lam_brd_val⸩

/-- `ps_lines__lam_ty_rd_zero:` (5 instructions). -/
def c_lam_ty_rd_zero : Program := ⸨prog|
ps_lines__lam_ty_rd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__lam_ty_rd_val⸩

/-- `ps_lines__lam_ty_rd_eight:` (18 instructions). -/
def c_lam_ty_rd_eight : Program := ⸨prog|
ps_lines__lam_ty_rd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__lam_ty_rd_val⸩

/-- `ps_lines__lam_ty_rd_more:` (12 instructions). -/
def c_lam_ty_rd_more : Program := ⸨prog|
ps_lines__lam_ty_rd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__lam_ty_rd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__lam_ty_rd_val⸩

/-- `ps_lines__pi_nm_zero:` (3 instructions). -/
def c_pi_nm_zero : Program := ⸨prog|
ps_lines__pi_nm_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  jmp ps_lines__pi_nm_val⸩

/-- `ps_lines__pi_brd_zero:` (5 instructions). -/
def c_pi_brd_zero : Program := ⸨prog|
ps_lines__pi_brd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__pi_brd_val⸩

/-- `ps_lines__pi_brd_eight:` (18 instructions). -/
def c_pi_brd_eight : Program := ⸨prog|
ps_lines__pi_brd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__pi_brd_val⸩

/-- `ps_lines__pi_brd_more:` (12 instructions). -/
def c_pi_brd_more : Program := ⸨prog|
ps_lines__pi_brd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__pi_brd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__pi_brd_val⸩

/-- `ps_lines__pi_ierd_zero:` (5 instructions). -/
def c_pi_ierd_zero : Program := ⸨prog|
ps_lines__pi_ierd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__pi_ierd_val⸩

/-- `ps_lines__pi_ierd_eight:` (18 instructions). -/
def c_pi_ierd_eight : Program := ⸨prog|
ps_lines__pi_ierd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__pi_ierd_val⸩

/-- `ps_lines__pi_ierd_more:` (12 instructions). -/
def c_pi_ierd_more : Program := ⸨prog|
ps_lines__pi_ierd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__pi_ierd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__pi_ierd_val⸩

/-- `ps_lines__pi_ty_rd_zero:` (5 instructions). -/
def c_pi_ty_rd_zero : Program := ⸨prog|
ps_lines__pi_ty_rd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__pi_ty_rd_val⸩

/-- `ps_lines__pi_ty_rd_eight:` (18 instructions). -/
def c_pi_ty_rd_eight : Program := ⸨prog|
ps_lines__pi_ty_rd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__pi_ty_rd_val⸩

/-- `ps_lines__pi_ty_rd_more:` (12 instructions). -/
def c_pi_ty_rd_more : Program := ⸨prog|
ps_lines__pi_ty_rd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__pi_ty_rd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__pi_ty_rd_val⸩

/-- `ps_lines__nn_i_zero:` (5 instructions). -/
def c_nn_i_zero : Program := ⸨prog|
ps_lines__nn_i_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__nn_i_val⸩

/-- `ps_lines__nn_i_eight:` (18 instructions). -/
def c_nn_i_eight : Program := ⸨prog|
ps_lines__nn_i_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__nn_i_val⸩

/-- `ps_lines__nn_i_more:` (12 instructions). -/
def c_nn_i_more : Program := ⸨prog|
ps_lines__nn_i_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__nn_i_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__nn_i_val⸩

/-- `ps_lines__nm_rd_zero:` (5 instructions). -/
def c_nm_rd_zero : Program := ⸨prog|
ps_lines__nm_rd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__nm_rd_val⸩

/-- `ps_lines__nm_rd_eight:` (18 instructions). -/
def c_nm_rd_eight : Program := ⸨prog|
ps_lines__nm_rd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__nm_rd_val⸩

/-- `ps_lines__nm_rd_more:` (12 instructions). -/
def c_nm_rd_more : Program := ⸨prog|
ps_lines__nm_rd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__nm_rd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__nm_rd_val⸩

/-- `ps_lines__ns_rd_zero:` (5 instructions). -/
def c_ns_rd_zero : Program := ⸨prog|
ps_lines__ns_rd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__ns_rd_val⸩

/-- `ps_lines__ns_rd_eight:` (18 instructions). -/
def c_ns_rd_eight : Program := ⸨prog|
ps_lines__ns_rd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__ns_rd_val⸩

/-- `ps_lines__ns_rd_more:` (12 instructions). -/
def c_ns_rd_more : Program := ⸨prog|
ps_lines__ns_rd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__ns_rd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__ns_rd_val⸩

/-- `ps_lines__nn_rd_zero:` (5 instructions). -/
def c_nn_rd_zero : Program := ⸨prog|
ps_lines__nn_rd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__nn_rd_val⸩

/-- `ps_lines__nn_rd_eight:` (18 instructions). -/
def c_nn_rd_eight : Program := ⸨prog|
ps_lines__nn_rd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__nn_rd_val⸩

/-- `ps_lines__nn_rd_more:` (12 instructions). -/
def c_nn_rd_more : Program := ⸨prog|
ps_lines__nn_rd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__nn_rd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__nn_rd_val⸩

/-- `ps_lines__cn_rd_zero:` (5 instructions). -/
def c_cn_rd_zero : Program := ⸨prog|
ps_lines__cn_rd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__cn_rd_val⸩

/-- `ps_lines__cn_rd_eight:` (18 instructions). -/
def c_cn_rd_eight : Program := ⸨prog|
ps_lines__cn_rd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__cn_rd_val⸩

/-- `ps_lines__cn_rd_more:` (12 instructions). -/
def c_cn_rd_more : Program := ⸨prog|
ps_lines__cn_rd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__cn_rd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__cn_rd_val⸩

/-- `ps_lines__cl_rd_zero:` (5 instructions). -/
def c_cl_rd_zero : Program := ⸨prog|
ps_lines__cl_rd_zero:
  cmpl $8, %ecx
  jne ps_lines__gen
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__cl_rd_val⸩

/-- `ps_lines__cl_rd_eight:` (18 instructions). -/
def c_cl_rd_eight : Program := ⸨prog|
ps_lines__cl_rd_eight:
  testb %al, %al
  je ps_lines__gen
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  ja ps_lines__cl_rd_val⸩

/-- `ps_lines__cl_rd_more:` (12 instructions). -/
def c_cl_rd_more : Program := ⸨prog|
ps_lines__cl_rd_more:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__cl_rd_more
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_lines__gen
  jmp ps_lines__cl_rd_val⸩

def c_unrun : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movl $0, %eax
  retq⸩

/-- The blocks, in the text's order. -/
def code : Program :=
  c_entry ++ c_small ++ c_gen ++ c_gen_new ++ c_gen_n ++ c_app ++ c_app_on ++ c_arg_tab ++ c_fn ++ c_xmask4 ++
  c_app_ie ++ c_run_made ++ c_xmask1 ++ c_run_far ++ c_run_farw ++ c_run_first ++ c_run_same ++ c_run_on ++
  c_run_look ++ c_run_old ++ c_run_tab ++ c_run_miss ++ c_run_beh ++ c_app_cnt ++ c_app_end ++ c_app_mk ++
  c_made ++ c_xmask2 ++ c_step ++ c_next ++ c_done ++ c_wipe ++ c_wipe_namt ++ c_wipe_lstt ++ c_out ++
  c_arg_prev ++ c_xmask3 ++ c_arg_miss ++ c_arg_rd_val ++ c_xmask7 ++ c_arg_put ++ c_fnread ++ c_fnnum ++
  c_fn_rd_val ++ c_xmask8 ++ c_arg_redo ++ c_app_ieread ++ c_app_ierd_val ++ c_app_learnt ++ c_app_dead ++
  c_carry ++ c_carry1 ++ c_carry2 ++ c_carry3 ++ c_lam ++ c_lam_nine ++ c_lam_old ++ c_lam_keys ++ c_lambi1 ++
  c_lambi2 ++ c_lambi3 ++ c_lam_body ++ c_xmask5 ++ c_lam_name ++ c_lam_nm_val ++ c_lam_ty_tab ++ c_lam_end ++
  c_lam_ieread ++ c_lam_ierd_val ++ c_lam_bread ++ c_lam_brd_val ++ c_xmask9 ++ c_lam_ty_miss ++
  c_lam_ty_rd_val ++ c_xmask10 ++ c_lam_ty_put ++ c_lam_ty_redo ++ c_pi ++ c_pi_nine ++ c_pi_old ++ c_pibi1 ++
  c_pibi2 ++ c_pibi3 ++ c_pi_body ++ c_xmask6 ++ c_pi_name ++ c_pi_nm_val ++ c_pi_ty_tab ++ c_pi_ie ++
  c_pi_mk ++ c_pi_bread ++ c_pi_brd_val ++ c_xmask11 ++ c_pi_ieread ++ c_pi_ierd_val ++ c_pi_learnt ++
  c_pi_dead ++ c_pi_ty_miss ++ c_pi_ty_rd_val ++ c_xmask12 ++ c_pi_ty_put ++ c_pi_ty_redo ++ c_nm ++
  c_nm_known ++ c_ns_tab ++ c_ns_pre ++ c_ns_scan ++ c_ns_stop ++ c_nm_made ++ c_nm_carry ++ c_nm_none ++
  c_nm_num ++ c_nn_i_val ++ c_nn_tab ++ c_nn_pre ++ c_nm_read ++ c_nm_rd_val ++ c_nm_long ++ c_ns_miss ++
  c_ns_rd_val ++ c_ns_put ++ c_nn_miss ++ c_nn_rd_val ++ c_nn_put ++ c_cst ++ c_cn_rd_val ++ c_cl_hit ++
  c_cst_mk ++ c_cl_miss ++ c_cl_next ++ c_cl_rd_val ++ c_lmask13 ++ c_cl_end ++ c_arg_rd_zero ++
  c_arg_rd_eight ++ c_arg_rd_more ++ c_fn_rd_zero ++ c_fn_rd_eight ++ c_fn_rd_more ++ c_app_ierd_zero ++
  c_app_ierd_eight ++ c_app_ierd_more ++ c_lam_nm_zero ++ c_lam_ierd_zero ++ c_lam_ierd_eight ++
  c_lam_ierd_more ++ c_lam_brd_zero ++ c_lam_brd_eight ++ c_lam_brd_more ++ c_lam_ty_rd_zero ++
  c_lam_ty_rd_eight ++ c_lam_ty_rd_more ++ c_pi_nm_zero ++ c_pi_brd_zero ++ c_pi_brd_eight ++ c_pi_brd_more ++
  c_pi_ierd_zero ++ c_pi_ierd_eight ++ c_pi_ierd_more ++ c_pi_ty_rd_zero ++ c_pi_ty_rd_eight ++
  c_pi_ty_rd_more ++ c_nn_i_zero ++ c_nn_i_eight ++ c_nn_i_more ++ c_nm_rd_zero ++ c_nm_rd_eight ++
  c_nm_rd_more ++ c_ns_rd_zero ++ c_ns_rd_eight ++ c_ns_rd_more ++ c_nn_rd_zero ++ c_nn_rd_eight ++
  c_nn_rd_more ++ c_cn_rd_zero ++ c_cn_rd_eight ++ c_cn_rd_more ++ c_cl_rd_zero ++ c_cl_rd_eight ++ c_cl_rd_more

/-- `ps_lines__xmask4_no:` (2 instructions). -/
def c_xmask4_no : Program := ⸨prog|
ps_lines__xmask4_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask4⸩

/-- `ps_lines__xmask3_no:` (2 instructions). -/
def c_xmask3_no : Program := ⸨prog|
ps_lines__xmask3_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask3⸩

/-- `ps_lines__xmask7_no:` (2 instructions). -/
def c_xmask7_no : Program := ⸨prog|
ps_lines__xmask7_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask7⸩

/-- `ps_lines__xmask8_no:` (2 instructions). -/
def c_xmask8_no : Program := ⸨prog|
ps_lines__xmask8_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask8⸩

/-- `ps_lines__xmask5_no:` (2 instructions). -/
def c_xmask5_no : Program := ⸨prog|
ps_lines__xmask5_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask5⸩

/-- `ps_lines__xmask9_no:` (2 instructions). -/
def c_xmask9_no : Program := ⸨prog|
ps_lines__xmask9_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask9⸩

/-- `ps_lines__xmask10_no:` (2 instructions). -/
def c_xmask10_no : Program := ⸨prog|
ps_lines__xmask10_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask10⸩

/-- `ps_lines__xmask6_no:` (2 instructions). -/
def c_xmask6_no : Program := ⸨prog|
ps_lines__xmask6_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask6⸩

/-- `ps_lines__xmask11_no:` (2 instructions). -/
def c_xmask11_no : Program := ⸨prog|
ps_lines__xmask11_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask11⸩

/-- `ps_lines__xmask12_no:` (2 instructions). -/
def c_xmask12_no : Program := ⸨prog|
ps_lines__xmask12_no:
  movl $-2147483648, %ecx
  jmp ps_lines__xmask12⸩

/-- The ten blocks, as they stand in the text. -/
def ncode : Program := c_xmask4_no ++ c_xmask3_no ++ c_xmask7_no ++ c_xmask8_no ++ c_xmask5_no ++ c_xmask9_no ++ c_xmask10_no ++ c_xmask6_no ++ c_xmask11_no ++ c_xmask12_no

/-- **The host holds the ten blocks**, wherever they stand. An instance of the lines' regions, so that their statements name the place of the lines alone. -/
class NoteOut [X86WP.XHost] : Prop where
  here : ∃ k, X86WP.XInfixAt ncode k

end ConLecheX86.F2.Prove.F1.PsLines2
