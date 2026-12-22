import ConLecheX86Text.Version9
import ConLecheX86.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesPredict
import ConLecheX86.Hand.Prove.F1.PsLinesPred2
import ConLecheX86.Hand.Prove.F1.PsLinesPred627

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView}

/-- `ps_lines:` (13 instructions). -/
def c_entry : Program := ⸨prog|
ps_lines:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq $-1, %r12
  movl $48, %r13d
  movq $0, 0(%rsp)
  movq $-1, 8(%rsp)
  movq $0, 16(%rsp)
  jmp ps_lines__next⸩

/-- `ps_lines__app:` (35 instructions). -/
def c_app : Program := ⸨prog|
ps_lines__app:
  movabsq $4189024344361564986, %rcx
  cmpq %rcx, 6(%rbx)
  jne ps_lines__gen
  leaq 14(%rbx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__n1_long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__n1_nodigit
  testb %al, %al
  je ps_lines__n1_zero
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

/-- `ps_lines__n1_ret:` (3 instructions). -/
def c_n1_ret : Program := ⸨prog|
ps_lines__n1_ret:
  movq %rax, %r8
  cmpl $1852187180, (%rdx)
  jne ps_lines__gen⸩

/-- `ps_lines__n1_sep:` (12 instructions). -/
def c_n1_sep : Program := ⸨prog|
ps_lines__n1_sep:
  cmpw $14882, 4(%rdx)
  jne ps_lines__gen
  leaq 6(%rdx), %rdi
  movq (%rdi), %rax
  bswapq %rax
  leaq -1(%r13), %rcx
  cmpq %rcx, %rax
  jne ps_lines__t6m_fn
  cmpb $48, %r13b
  je ps_lines__t6m_fn
  leaq -1(%r12), %rax
  leaq 8(%rdi), %rdx⸩

/-- `ps_lines__t6j_fn:` (3 instructions). -/
def c_t6j_fn : Program := ⸨prog|
ps_lines__t6j_fn:
  movq %rax, %r9
  cmpl $1763847293, (%rdx)
  jne ps_lines__gen⸩

/-- `ps_lines__m1_sep:` (15 instructions). -/
def c_m1_sep : Program := ⸨prog|
ps_lines__m1_sep:
  cmpl $975332713, 3(%rdx)
  jne ps_lines__gen
  leaq 7(%rdx), %rdi
  movq (%rdi), %rax
  bswapq %rax
  cmpq %r13, %rax
  jne ps_lines__t6m_app
  testq %r12, %r12
  js ps_lines__t6m_app
  movq %r12, %rax
  leaq 8(%rdi), %rdx
  addq $1, %r12
  cmpb $57, %r13b
  je ps_lines__t6c_app
  addq $1, %r13⸩

/-- `ps_lines__t6j_app:` (31 instructions). -/
def c_t6j_app : Program := ⸨prog|
ps_lines__t6j_app:
  cmpw $2685, (%rdx)
  jne ps_lines__gen
  leaq 2(%rdx), %rbx
  movq 1064(%r14), %rcx
  cmpq %rcx, %rax
  jne cl_decline
  cmpq 1072(%r14), %rax
  jae cl_decline
  cmpq %rcx, %r9
  jae cl_reject
  cmpq %rcx, %r8
  jae cl_reject
  movq 1040(%r14), %rcx
  movl (%rcx,%r9,4), %edi
  movl (%rcx,%r8,4), %esi
  callq st_mk_app
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, 1064(%r14)
  cmpq %rbp, %rbx
  je ps_lines__done
  movq (%rbx), %rax
  movabsq $8879447481631449723, %rcx
  cmpq %rcx, %rax
  je ps_lines__app
  cmpl $1701388923, %eax
  je ps_lines__ie
  movabsq $7812726597704098427, %rcx
  cmpq %rcx, %rax
  je ps_lines__pi
  jmp ps_lines__gen⸩

/-- `ps_lines__n1_zero:` (5 instructions). -/
def c_n1_zero : Program := ⸨prog|
ps_lines__n1_zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__n1_ret⸩

/-- `ps_lines__n1_nodigit:` (11 instructions). -/
def c_n1_nodigit : Program := ⸨prog|
ps_lines__n1_nodigit:
  cmpb $29, %al
  jne ps_lines__n1_none
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ps_lines__n1_ret⸩

/-- `ps_lines__n1_long:` (18 instructions). -/
def c_n1_long : Program := ⸨prog|
ps_lines__n1_long:
  testb %al, %al
  je cl_reject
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
  cmpl $1852187180, (%rdx)
  jne ps_lines__n1_l8
  movq %rax, %r8
  jmp ps_lines__n1_sep⸩

/-- `ps_lines__n1_l8:` (5 instructions). -/
def c_n1_l8 : Program := ⸨prog|
ps_lines__n1_l8:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__n1_body
  jmp ps_lines__n1_ret⸩

/-- `ps_lines__n1_body:` (3 instructions). -/
def c_n1_body : Program := ⸨prog|
ps_lines__n1_body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- `ps_lines__n1_test:` (9 instructions). -/
def c_n1_test : Program := ⸨prog|
ps_lines__n1_test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__n1_body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  jmp ps_lines__n1_ret⸩

/-- `ps_lines__n1_none:` (3 instructions). -/
def c_n1_none : Program := ⸨prog|
ps_lines__n1_none:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  jmp ps_lines__n1_ret⸩

/-- `ps_lines__ie:` (15 instructions). -/
def c_ie : Program := ⸨prog|
ps_lines__ie:
  cmpw $14882, 4(%rbx)
  jne ps_lines__gen
  leaq 6(%rbx), %rdi
  movq (%rdi), %rax
  bswapq %rax
  cmpq %r13, %rax
  jne ps_lines__t6m_lam
  testq %r12, %r12
  js ps_lines__t6m_lam
  movq %r12, %rax
  leaq 8(%rdi), %rdx
  addq $1, %r12
  cmpb $57, %r13b
  je ps_lines__t6c_lam
  addq $1, %r13⸩

/-- `ps_lines__t6j_lam:` (17 instructions). -/
def c_t6j_lam : Program := ⸨prog|
ps_lines__t6j_lam:
  movq %rax, %r10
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
  jne ps_lines__lbi1
  xorl %r11d, %r11d
  leaq 8(%rdi), %rdx
  jmp ps_lines__lbody⸩

/-- `ps_lines__lbi1:` (8 instructions). -/
def c_lbi1 : Program := ⸨prog|
ps_lines__lbi1:
  movabsq $8388345085396282729, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__lbi2
  cmpb $34, 8(%rdi)
  jne ps_lines__gen
  movl $1, %r11d
  leaq 9(%rdi), %rdx
  jmp ps_lines__lbody⸩

/-- `ps_lines__lbi2:` (10 instructions). -/
def c_lbi2 : Program := ⸨prog|
ps_lines__lbi2:
  movabsq $7813865515741572713, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__lbi3
  cmpl $1953063785, 8(%rdi)
  jne ps_lines__gen
  cmpb $34, 12(%rdi)
  jne ps_lines__gen
  movl $3, %r11d
  leaq 13(%rdi), %rdx
  jmp ps_lines__lbody⸩

/-- `ps_lines__lbi3:` (9 instructions). -/
def c_lbi3 : Program := ⸨prog|
ps_lines__lbi3:
  movabsq $7874953393753715827, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__gen
  cmpl $1667853424, 8(%rdi)
  jne ps_lines__gen
  cmpl $578054499, 11(%rdi)
  jne ps_lines__gen
  movl $2, %r11d
  leaq 15(%rdi), %rdx⸩

/-- `ps_lines__lbody:` (15 instructions). -/
def c_lbody : Program := ⸨prog|
ps_lines__lbody:
  movabsq $4189044075680375340, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movq %rax, %rcx
  bswapq %rcx
  leaq -2(%r13), %rdx
  cmpq %rdx, %rcx
  jne ps_lines__lbm
  cmpb $50, %r13b
  jb ps_lines__lbm
  leaq -2(%r12), %rax
  leaq 8(%rdi), %rdx
  jmp ps_lines__m2_ret⸩

/-- `ps_lines__lbm:` (30 instructions). -/
def c_lbm : Program := ⸨prog|
ps_lines__lbm:
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__m2_long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__m2_nodigit
  testb %al, %al
  je ps_lines__m2_zero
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

/-- `ps_lines__m2_ret:` (4 instructions). -/
def c_m2_ret : Program := ⸨prog|
ps_lines__m2_ret:
  movq %rax, %r8
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen⸩

/-- `ps_lines__m2_sep:` (32 instructions). -/
def c_m2_sep : Program := ⸨prog|
ps_lines__m2_sep:
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__m3_long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__m3_nodigit
  testb %al, %al
  je ps_lines__m3_zero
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

/-- `ps_lines__m3_ret:` (4 instructions). -/
def c_m3_ret : Program := ⸨prog|
ps_lines__m3_ret:
  movq %rax, %r9
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen⸩

/-- `ps_lines__m3_sep:` (32 instructions). -/
def c_m3_sep : Program := ⸨prog|
ps_lines__m3_sep:
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__m4_long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__m4_nodigit
  testb %al, %al
  je ps_lines__m4_zero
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

/-- `ps_lines__m4_ret:` (2 instructions). -/
def c_m4_ret : Program := ⸨prog|
ps_lines__m4_ret:
  cmpw $32125, (%rdx)
  jne ps_lines__gen⸩

/-- `ps_lines__m4_sep:` (3 instructions). -/
def c_m4_sep : Program := ⸨prog|
ps_lines__m4_sep:
  cmpb $10, 2(%rdx)
  jne ps_lines__gen
  leaq 3(%rdx), %rbx⸩

/-- `ps_lines__lam_mk:` (18 instructions): `pa_lam`'s body in place, on I = r10, T = rax, B = r8. -/
def c_lam_mk : Program := ⸨prog|
ps_lines__lam_mk:
  movq 1064(%r14), %rcx
  cmpq %rcx, %r10
  jne cl_decline
  cmpq 1072(%r14), %r10
  jae cl_decline
  cmpq %rcx, %rax
  jae cl_reject
  cmpq %rcx, %r8
  jae cl_reject
  movq 1040(%r14), %rdx
  movl (%rdx,%rax,4), %edi
  movl (%rdx,%r8,4), %esi
  callq st_mk_lam
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, 1064(%r14)
  jmp ps_lines__next⸩

/-- `ps_lines__pi:` (15 instructions). -/
def c_pi : Program := ⸨prog|
ps_lines__pi:
  cmpl $574975084, 6(%rbx)
  jne ps_lines__gen
  movabsq $7306085894398835514, %rcx
  cmpq %rcx, 10(%rbx)
  jne ps_lines__gen
  movabsq $2466321607793985906, %rcx
  cmpq %rcx, 18(%rbx)
  jne ps_lines__gen
  leaq 26(%rbx), %rdi
  movabsq $2482728545989059940, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__pbi1
  xorl %r11d, %r11d
  leaq 8(%rdi), %rdx
  jmp ps_lines__pbody⸩

/-- `ps_lines__pbi1:` (8 instructions). -/
def c_pbi1 : Program := ⸨prog|
ps_lines__pbi1:
  movabsq $8388345085396282729, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__pbi2
  cmpb $34, 8(%rdi)
  jne ps_lines__gen
  movl $1, %r11d
  leaq 9(%rdi), %rdx
  jmp ps_lines__pbody⸩

/-- `ps_lines__pbi2:` (10 instructions). -/
def c_pbi2 : Program := ⸨prog|
ps_lines__pbi2:
  movabsq $7813865515741572713, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__pbi3
  cmpl $1953063785, 8(%rdi)
  jne ps_lines__gen
  cmpb $34, 12(%rdi)
  jne ps_lines__gen
  movl $3, %r11d
  leaq 13(%rdi), %rdx
  jmp ps_lines__pbody⸩

/-- `ps_lines__pbi3:` (9 instructions). -/
def c_pbi3 : Program := ⸨prog|
ps_lines__pbi3:
  movabsq $7874953393753715827, %rcx
  cmpq %rcx, (%rdi)
  jne ps_lines__gen
  cmpl $1667853424, 8(%rdi)
  jne ps_lines__gen
  cmpl $578054499, 11(%rdi)
  jne ps_lines__gen
  movl $2, %r11d
  leaq 15(%rdi), %rdx⸩

/-- `ps_lines__pbody:` (15 instructions). -/
def c_pbody : Program := ⸨prog|
ps_lines__pbody:
  movabsq $4189044075680375340, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movq %rax, %rcx
  bswapq %rcx
  leaq -1(%r13), %rdx
  cmpq %rdx, %rcx
  jne ps_lines__pbm
  cmpb $49, %r13b
  jb ps_lines__pbm
  leaq -1(%r12), %rax
  leaq 8(%rdi), %rdx
  jmp ps_lines__m5_ret⸩

/-- `ps_lines__pbm:` (30 instructions). -/
def c_pbm : Program := ⸨prog|
ps_lines__pbm:
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__m5_long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__m5_nodigit
  testb %al, %al
  je ps_lines__m5_zero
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

/-- `ps_lines__m5_ret:` (4 instructions). -/
def c_m5_ret : Program := ⸨prog|
ps_lines__m5_ret:
  movq %rax, %r8
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen⸩

/-- `ps_lines__m5_sep:` (32 instructions). -/
def c_m5_sep : Program := ⸨prog|
ps_lines__m5_sep:
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__m6_long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__m6_nodigit
  testb %al, %al
  je ps_lines__m6_zero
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

/-- `ps_lines__m6_ret:` (4 instructions). -/
def c_m6_ret : Program := ⸨prog|
ps_lines__m6_ret:
  movq %rax, %r9
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__gen⸩

/-- `ps_lines__m6_sep:` (32 instructions). -/
def c_m6_sep : Program := ⸨prog|
ps_lines__m6_sep:
  leaq 8(%rdx), %rdi
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__m7_long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__m7_nodigit
  testb %al, %al
  je ps_lines__m7_zero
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

/-- `ps_lines__m7_ret:` (3 instructions). -/
def c_m7_ret : Program := ⸨prog|
ps_lines__m7_ret:
  movq %rax, %r10
  cmpl $1763847293, (%rdx)
  jne ps_lines__gen⸩

/-- `ps_lines__m7_sep:` (15 instructions). -/
def c_m7_sep : Program := ⸨prog|
ps_lines__m7_sep:
  cmpl $975332713, 3(%rdx)
  jne ps_lines__gen
  leaq 7(%rdx), %rdi
  movq (%rdi), %rax
  bswapq %rax
  cmpq %r13, %rax
  jne ps_lines__t6m_pi
  testq %r12, %r12
  js ps_lines__t6m_pi
  movq %r12, %rax
  leaq 8(%rdi), %rdx
  addq $1, %r12
  cmpb $57, %r13b
  je ps_lines__t6c_pi
  addq $1, %r13⸩

/-- `ps_lines__t6j_pi:` (3 instructions). -/
def c_t6j_pi : Program := ⸨prog|
ps_lines__t6j_pi:
  cmpw $2685, (%rdx)
  jne ps_lines__gen
  leaq 2(%rdx), %rbx⸩

/-- `ps_lines__pi_mk:` (18 instructions): `pa_pi`'s body in place, on I = rax, T = r10, B = r8. -/
def c_pi_mk : Program := ⸨prog|
ps_lines__pi_mk:
  movq 1064(%r14), %rcx
  cmpq %rcx, %rax
  jne cl_decline
  cmpq 1072(%r14), %rax
  jae cl_decline
  cmpq %rcx, %r10
  jae cl_reject
  cmpq %rcx, %r8
  jae cl_reject
  movq 1040(%r14), %rdx
  movl (%rdx,%r10,4), %edi
  movl (%rdx,%r8,4), %esi
  callq st_mk_pi
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, 1064(%r14)
  jmp ps_lines__next⸩

/-- `ps_lines__t6m_fn:` (31 instructions). -/
def c_t6m_fn : Program := ⸨prog|
ps_lines__t6m_fn:
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_lines__m1_long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_lines__m1_nodigit
  testb %al, %al
  je ps_lines__m1_zero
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

/-- `ps_lines__m1_ret:` (1 instructions). -/
def c_m1_ret : Program := ⸨prog|
ps_lines__m1_ret:
  jmp ps_lines__t6j_fn⸩

/-- `ps_lines__t6m_app:` (15 instructions). -/
def c_t6m_app : Program := ⸨prog|
ps_lines__t6m_app:
  movq 16(%rsp), %rcx
  movq (%rdi,%rcx), %rax
  bswapq %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__t6p_app
  movzbl (%rdi), %eax
  cmpb 12(%rsp), %al
  jne ps_lines__t6p_app
  movl 8(%rsp), %eax
  leaq 8(%rdi,%rcx), %rdx
  addl $1, 8(%rsp)
  cmpb $57, 0(%rsp)
  je ps_lines__t6z_app
  addq $1, 0(%rsp)
  jmp ps_lines__t6j_app⸩

/-- `ps_lines__t6z_app:` (3 instructions). -/
def c_t6z_app : Program := ⸨prog|
ps_lines__t6z_app:
  movq $0, 0(%rsp)
  movq $0, 16(%rsp)
  jmp ps_lines__t6j_app⸩

/-- `ps_lines__t6p_app:` (11 instructions). -/
def c_t6p_app : Program := ⸨prog|
ps_lines__t6p_app:
  callq pf_nat
  leaq -10000000(%rax), %rcx
  cmpq $90000000, %rcx
  jae ps_lines__t6n_app
  leaq 1(%rax), %r12
  movq (%rdi), %r13
  bswapq %r13
  cmpb $57, %r13b
  je ps_lines__t6c_app
  addq $1, %r13
  jmp ps_lines__t6j_app⸩

/-- `ps_lines__t6n_app:` (18 instructions). -/
def c_t6n_app : Program := ⸨prog|
ps_lines__t6n_app:
  leaq -100(%rax), %rcx
  cmpq $999999900, %rcx
  jae ps_lines__t6j_app
  movq %rdx, %rcx
  subq %rdi, %rcx
  subq $8, %rcx
  movq (%rdi,%rcx), %rsi
  bswapq %rsi
  cmpb $57, %sil
  je ps_lines__t6j_app
  addq $1, %rsi
  movq %rsi, 0(%rsp)
  movq %rcx, 16(%rsp)
  leal 1(%rax), %esi
  movl %esi, 8(%rsp)
  movzbl (%rdi), %esi
  movb %sil, 12(%rsp)
  jmp ps_lines__t6j_app⸩

/-- `ps_lines__t6i_app:` (3 instructions). -/
def c_t6i_app : Program := ⸨prog|
ps_lines__t6i_app:
  movq $-1, %r12
  movl $48, %r13d
  jmp ps_lines__t6j_app⸩

/-- `ps_lines__t6m_lam:` (15 instructions). -/
def c_t6m_lam : Program := ⸨prog|
ps_lines__t6m_lam:
  movq 16(%rsp), %rcx
  movq (%rdi,%rcx), %rax
  bswapq %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__t6p_lam
  movzbl (%rdi), %eax
  cmpb 12(%rsp), %al
  jne ps_lines__t6p_lam
  movl 8(%rsp), %eax
  leaq 8(%rdi,%rcx), %rdx
  addl $1, 8(%rsp)
  cmpb $57, 0(%rsp)
  je ps_lines__t6z_lam
  addq $1, 0(%rsp)
  jmp ps_lines__t6j_lam⸩

/-- `ps_lines__t6z_lam:` (3 instructions). -/
def c_t6z_lam : Program := ⸨prog|
ps_lines__t6z_lam:
  movq $0, 0(%rsp)
  movq $0, 16(%rsp)
  jmp ps_lines__t6j_lam⸩

/-- `ps_lines__t6p_lam:` (11 instructions). -/
def c_t6p_lam : Program := ⸨prog|
ps_lines__t6p_lam:
  callq pf_nat
  leaq -10000000(%rax), %rcx
  cmpq $90000000, %rcx
  jae ps_lines__t6n_lam
  leaq 1(%rax), %r12
  movq (%rdi), %r13
  bswapq %r13
  cmpb $57, %r13b
  je ps_lines__t6c_lam
  addq $1, %r13
  jmp ps_lines__t6j_lam⸩

/-- `ps_lines__t6n_lam:` (18 instructions). -/
def c_t6n_lam : Program := ⸨prog|
ps_lines__t6n_lam:
  leaq -100(%rax), %rcx
  cmpq $999999900, %rcx
  jae ps_lines__t6j_lam
  movq %rdx, %rcx
  subq %rdi, %rcx
  subq $8, %rcx
  movq (%rdi,%rcx), %rsi
  bswapq %rsi
  cmpb $57, %sil
  je ps_lines__t6j_lam
  addq $1, %rsi
  movq %rsi, 0(%rsp)
  movq %rcx, 16(%rsp)
  leal 1(%rax), %esi
  movl %esi, 8(%rsp)
  movzbl (%rdi), %esi
  movb %sil, 12(%rsp)
  jmp ps_lines__t6j_lam⸩

/-- `ps_lines__t6i_lam:` (3 instructions). -/
def c_t6i_lam : Program := ⸨prog|
ps_lines__t6i_lam:
  movq $-1, %r12
  movl $48, %r13d
  jmp ps_lines__t6j_lam⸩

/-- `ps_lines__t6m_pi:` (15 instructions). -/
def c_t6m_pi : Program := ⸨prog|
ps_lines__t6m_pi:
  movq 16(%rsp), %rcx
  movq (%rdi,%rcx), %rax
  bswapq %rax
  cmpq 0(%rsp), %rax
  jne ps_lines__t6p_pi
  movzbl (%rdi), %eax
  cmpb 12(%rsp), %al
  jne ps_lines__t6p_pi
  movl 8(%rsp), %eax
  leaq 8(%rdi,%rcx), %rdx
  addl $1, 8(%rsp)
  cmpb $57, 0(%rsp)
  je ps_lines__t6z_pi
  addq $1, 0(%rsp)
  jmp ps_lines__t6j_pi⸩

/-- `ps_lines__t6z_pi:` (3 instructions). -/
def c_t6z_pi : Program := ⸨prog|
ps_lines__t6z_pi:
  movq $0, 0(%rsp)
  movq $0, 16(%rsp)
  jmp ps_lines__t6j_pi⸩

/-- `ps_lines__t6p_pi:` (11 instructions). -/
def c_t6p_pi : Program := ⸨prog|
ps_lines__t6p_pi:
  callq pf_nat
  leaq -10000000(%rax), %rcx
  cmpq $90000000, %rcx
  jae ps_lines__t6n_pi
  leaq 1(%rax), %r12
  movq (%rdi), %r13
  bswapq %r13
  cmpb $57, %r13b
  je ps_lines__t6c_pi
  addq $1, %r13
  jmp ps_lines__t6j_pi⸩

/-- `ps_lines__t6n_pi:` (18 instructions). -/
def c_t6n_pi : Program := ⸨prog|
ps_lines__t6n_pi:
  leaq -100(%rax), %rcx
  cmpq $999999900, %rcx
  jae ps_lines__t6j_pi
  movq %rdx, %rcx
  subq %rdi, %rcx
  subq $8, %rcx
  movq (%rdi,%rcx), %rsi
  bswapq %rsi
  cmpb $57, %sil
  je ps_lines__t6j_pi
  addq $1, %rsi
  movq %rsi, 0(%rsp)
  movq %rcx, 16(%rsp)
  leal 1(%rax), %esi
  movl %esi, 8(%rsp)
  movzbl (%rdi), %esi
  movb %sil, 12(%rsp)
  jmp ps_lines__t6j_pi⸩

/-- `ps_lines__t6i_pi:` (3 instructions). -/
def c_t6i_pi : Program := ⸨prog|
ps_lines__t6i_pi:
  movq $-1, %r12
  movl $48, %r13d
  jmp ps_lines__t6j_pi⸩

/-- `ps_lines__t6c_app:` (14 instructions). -/
def c_t6c_app : Program := ⸨prog|
ps_lines__t6c_app:
  movabsq $4123389851770370361, %rcx
  cmpq %rcx, %r13
  je ps_lines__t6i_app
  addq $1, %r13
  movabsq $-4123389851770370362, %rcx
  addq %rcx, %r13
  movabsq $-9187201950435737472, %rcx
  andq %r13, %rcx
  shrq $7, %rcx
  imulq $246, %rcx, %rcx
  subq %rcx, %r13
  movabsq $3472328296227680304, %rcx
  addq %rcx, %r13
  jmp ps_lines__t6j_app⸩

/-- `ps_lines__t6c_lam:` (14 instructions). -/
def c_t6c_lam : Program := ⸨prog|
ps_lines__t6c_lam:
  movabsq $4123389851770370361, %rcx
  cmpq %rcx, %r13
  je ps_lines__t6i_lam
  addq $1, %r13
  movabsq $-4123389851770370362, %rcx
  addq %rcx, %r13
  movabsq $-9187201950435737472, %rcx
  andq %r13, %rcx
  shrq $7, %rcx
  imulq $246, %rcx, %rcx
  subq %rcx, %r13
  movabsq $3472328296227680304, %rcx
  addq %rcx, %r13
  jmp ps_lines__t6j_lam⸩

/-- `ps_lines__t6c_pi:` (14 instructions). -/
def c_t6c_pi : Program := ⸨prog|
ps_lines__t6c_pi:
  movabsq $4123389851770370361, %rcx
  cmpq %rcx, %r13
  je ps_lines__t6i_pi
  addq $1, %r13
  movabsq $-4123389851770370362, %rcx
  addq %rcx, %r13
  movabsq $-9187201950435737472, %rcx
  andq %r13, %rcx
  shrq $7, %rcx
  imulq $246, %rcx, %rcx
  subq %rcx, %r13
  movabsq $3472328296227680304, %rcx
  addq %rcx, %r13
  jmp ps_lines__t6j_pi⸩

/-- `ps_lines__m1_zero:` (5 instructions). -/
def c_m1_zero : Program := ⸨prog|
ps_lines__m1_zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__m1_ret⸩

/-- `ps_lines__m1_nodigit:` (11 instructions). -/
def c_m1_nodigit : Program := ⸨prog|
ps_lines__m1_nodigit:
  cmpb $29, %al
  jne ps_lines__m1_none
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ps_lines__m1_ret⸩

/-- `ps_lines__m1_long:` (18 instructions). -/
def c_m1_long : Program := ⸨prog|
ps_lines__m1_long:
  testb %al, %al
  je cl_reject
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
  cmpl $1763847293, (%rdx)
  jne ps_lines__m1_l8
  movq %rax, %r9
  jmp ps_lines__m1_sep⸩

/-- `ps_lines__m1_l8:` (5 instructions). -/
def c_m1_l8 : Program := ⸨prog|
ps_lines__m1_l8:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m1_body
  jmp ps_lines__m1_ret⸩

/-- `ps_lines__m1_body:` (3 instructions). -/
def c_m1_body : Program := ⸨prog|
ps_lines__m1_body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- `ps_lines__m1_test:` (9 instructions). -/
def c_m1_test : Program := ⸨prog|
ps_lines__m1_test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m1_body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  jmp ps_lines__m1_ret⸩

/-- `ps_lines__m1_none:` (3 instructions). -/
def c_m1_none : Program := ⸨prog|
ps_lines__m1_none:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  jmp ps_lines__m1_ret⸩

/-- `ps_lines__m2_zero:` (5 instructions). -/
def c_m2_zero : Program := ⸨prog|
ps_lines__m2_zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__m2_ret⸩

/-- `ps_lines__m2_nodigit:` (11 instructions). -/
def c_m2_nodigit : Program := ⸨prog|
ps_lines__m2_nodigit:
  cmpb $29, %al
  jne ps_lines__m2_none
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ps_lines__m2_ret⸩

/-- `ps_lines__m2_long:` (19 instructions). -/
def c_m2_long : Program := ⸨prog|
ps_lines__m2_long:
  testb %al, %al
  je cl_reject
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
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__m2_l8
  movq %rax, %r8
  jmp ps_lines__m2_sep⸩

/-- `ps_lines__m2_l8:` (5 instructions). -/
def c_m2_l8 : Program := ⸨prog|
ps_lines__m2_l8:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m2_body
  jmp ps_lines__m2_ret⸩

/-- `ps_lines__m2_body:` (3 instructions). -/
def c_m2_body : Program := ⸨prog|
ps_lines__m2_body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- `ps_lines__m2_test:` (9 instructions). -/
def c_m2_test : Program := ⸨prog|
ps_lines__m2_test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m2_body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  jmp ps_lines__m2_ret⸩

/-- `ps_lines__m2_none:` (3 instructions). -/
def c_m2_none : Program := ⸨prog|
ps_lines__m2_none:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  jmp ps_lines__m2_ret⸩

/-- `ps_lines__m3_zero:` (5 instructions). -/
def c_m3_zero : Program := ⸨prog|
ps_lines__m3_zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__m3_ret⸩

/-- `ps_lines__m3_nodigit:` (11 instructions). -/
def c_m3_nodigit : Program := ⸨prog|
ps_lines__m3_nodigit:
  cmpb $29, %al
  jne ps_lines__m3_none
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ps_lines__m3_ret⸩

/-- `ps_lines__m3_long:` (19 instructions). -/
def c_m3_long : Program := ⸨prog|
ps_lines__m3_long:
  testb %al, %al
  je cl_reject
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
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__m3_l8
  movq %rax, %r9
  jmp ps_lines__m3_sep⸩

/-- `ps_lines__m3_l8:` (5 instructions). -/
def c_m3_l8 : Program := ⸨prog|
ps_lines__m3_l8:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m3_body
  jmp ps_lines__m3_ret⸩

/-- `ps_lines__m3_body:` (3 instructions). -/
def c_m3_body : Program := ⸨prog|
ps_lines__m3_body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- `ps_lines__m3_test:` (9 instructions). -/
def c_m3_test : Program := ⸨prog|
ps_lines__m3_test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m3_body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  jmp ps_lines__m3_ret⸩

/-- `ps_lines__m3_none:` (3 instructions). -/
def c_m3_none : Program := ⸨prog|
ps_lines__m3_none:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  jmp ps_lines__m3_ret⸩

/-- `ps_lines__m4_zero:` (5 instructions). -/
def c_m4_zero : Program := ⸨prog|
ps_lines__m4_zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__m4_ret⸩

/-- `ps_lines__m4_nodigit:` (11 instructions). -/
def c_m4_nodigit : Program := ⸨prog|
ps_lines__m4_nodigit:
  cmpb $29, %al
  jne ps_lines__m4_none
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ps_lines__m4_ret⸩

/-- `ps_lines__m4_long:` (17 instructions). -/
def c_m4_long : Program := ⸨prog|
ps_lines__m4_long:
  testb %al, %al
  je cl_reject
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
  cmpw $32125, (%rdx)
  jne ps_lines__m4_l8
  jmp ps_lines__m4_sep⸩

/-- `ps_lines__m4_l8:` (5 instructions). -/
def c_m4_l8 : Program := ⸨prog|
ps_lines__m4_l8:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m4_body
  jmp ps_lines__m4_ret⸩

/-- `ps_lines__m4_body:` (3 instructions). -/
def c_m4_body : Program := ⸨prog|
ps_lines__m4_body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- `ps_lines__m4_test:` (9 instructions). -/
def c_m4_test : Program := ⸨prog|
ps_lines__m4_test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m4_body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  jmp ps_lines__m4_ret⸩

/-- `ps_lines__m4_none:` (3 instructions). -/
def c_m4_none : Program := ⸨prog|
ps_lines__m4_none:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  jmp ps_lines__m4_ret⸩

/-- `ps_lines__m5_zero:` (5 instructions). -/
def c_m5_zero : Program := ⸨prog|
ps_lines__m5_zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__m5_ret⸩

/-- `ps_lines__m5_nodigit:` (11 instructions). -/
def c_m5_nodigit : Program := ⸨prog|
ps_lines__m5_nodigit:
  cmpb $29, %al
  jne ps_lines__m5_none
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ps_lines__m5_ret⸩

/-- `ps_lines__m5_long:` (19 instructions). -/
def c_m5_long : Program := ⸨prog|
ps_lines__m5_long:
  testb %al, %al
  je cl_reject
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
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__m5_l8
  movq %rax, %r8
  jmp ps_lines__m5_sep⸩

/-- `ps_lines__m5_l8:` (5 instructions). -/
def c_m5_l8 : Program := ⸨prog|
ps_lines__m5_l8:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m5_body
  jmp ps_lines__m5_ret⸩

/-- `ps_lines__m5_body:` (3 instructions). -/
def c_m5_body : Program := ⸨prog|
ps_lines__m5_body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- `ps_lines__m5_test:` (9 instructions). -/
def c_m5_test : Program := ⸨prog|
ps_lines__m5_test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m5_body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  jmp ps_lines__m5_ret⸩

/-- `ps_lines__m5_none:` (3 instructions). -/
def c_m5_none : Program := ⸨prog|
ps_lines__m5_none:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  jmp ps_lines__m5_ret⸩

/-- `ps_lines__m6_zero:` (5 instructions). -/
def c_m6_zero : Program := ⸨prog|
ps_lines__m6_zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__m6_ret⸩

/-- `ps_lines__m6_nodigit:` (11 instructions). -/
def c_m6_nodigit : Program := ⸨prog|
ps_lines__m6_nodigit:
  cmpb $29, %al
  jne ps_lines__m6_none
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ps_lines__m6_ret⸩

/-- `ps_lines__m6_long:` (19 instructions). -/
def c_m6_long : Program := ⸨prog|
ps_lines__m6_long:
  testb %al, %al
  je cl_reject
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
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne ps_lines__m6_l8
  movq %rax, %r9
  jmp ps_lines__m6_sep⸩

/-- `ps_lines__m6_l8:` (5 instructions). -/
def c_m6_l8 : Program := ⸨prog|
ps_lines__m6_l8:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m6_body
  jmp ps_lines__m6_ret⸩

/-- `ps_lines__m6_body:` (3 instructions). -/
def c_m6_body : Program := ⸨prog|
ps_lines__m6_body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- `ps_lines__m6_test:` (9 instructions). -/
def c_m6_test : Program := ⸨prog|
ps_lines__m6_test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m6_body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  jmp ps_lines__m6_ret⸩

/-- `ps_lines__m6_none:` (3 instructions). -/
def c_m6_none : Program := ⸨prog|
ps_lines__m6_none:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  jmp ps_lines__m6_ret⸩

/-- `ps_lines__m7_zero:` (5 instructions). -/
def c_m7_zero : Program := ⸨prog|
ps_lines__m7_zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_lines__m7_ret⸩

/-- `ps_lines__m7_nodigit:` (11 instructions). -/
def c_m7_nodigit : Program := ⸨prog|
ps_lines__m7_nodigit:
  cmpb $29, %al
  jne ps_lines__m7_none
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ps_lines__m7_ret⸩

/-- `ps_lines__m7_long:` (18 instructions). -/
def c_m7_long : Program := ⸨prog|
ps_lines__m7_long:
  testb %al, %al
  je cl_reject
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
  cmpl $1763847293, (%rdx)
  jne ps_lines__m7_l8
  movq %rax, %r10
  jmp ps_lines__m7_sep⸩

/-- `ps_lines__m7_l8:` (5 instructions). -/
def c_m7_l8 : Program := ⸨prog|
ps_lines__m7_l8:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m7_body
  jmp ps_lines__m7_ret⸩

/-- `ps_lines__m7_body:` (3 instructions). -/
def c_m7_body : Program := ⸨prog|
ps_lines__m7_body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- `ps_lines__m7_test:` (9 instructions). -/
def c_m7_test : Program := ⸨prog|
ps_lines__m7_test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_lines__m7_body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja cl_decline
  jmp ps_lines__m7_ret⸩

/-- `ps_lines__m7_none:` (3 instructions). -/
def c_m7_none : Program := ⸨prog|
ps_lines__m7_none:
  leaq pf_nat__nil(%rip), %rdx
  xorl %eax, %eax
  jmp ps_lines__m7_ret⸩

/-- The blocks of `ps_lines`, in the order of the text. -/
def code : Program :=
  c_entry ++ b1 ++ b2 ++ b3 ++ c_app ++ c_n1_ret ++ c_n1_sep ++ c_t6j_fn ++ c_m1_sep ++ c_t6j_app ++ c_n1_zero ++
  c_n1_nodigit ++ c_n1_long ++ c_n1_l8 ++ c_n1_body ++ c_n1_test ++ c_n1_none ++ c_ie ++ c_t6j_lam ++ c_lbi1 ++
  c_lbi2 ++ c_lbi3 ++ c_lbody ++ c_lbm ++ c_m2_ret ++ c_m2_sep ++ c_m3_ret ++ c_m3_sep ++ c_m4_ret ++ c_m4_sep ++
  c_lam_mk ++
  c_pi ++ c_pbi1 ++ c_pbi2 ++ c_pbi3 ++ c_pbody ++ c_pbm ++ c_m5_ret ++ c_m5_sep ++ c_m6_ret ++ c_m6_sep ++
  c_m7_ret ++ c_m7_sep ++ c_t6j_pi ++ c_pi_mk ++ c_t6m_fn ++ c_m1_ret ++ c_t6m_app ++ c_t6z_app ++ c_t6p_app ++
  c_t6n_app ++
  c_t6i_app ++ c_t6m_lam ++ c_t6z_lam ++ c_t6p_lam ++ c_t6n_lam ++ c_t6i_lam ++ c_t6m_pi ++ c_t6z_pi ++ c_t6p_pi ++
  c_t6n_pi ++ c_t6i_pi ++ c_t6c_app ++ c_t6c_lam ++ c_t6c_pi ++ c_m1_zero ++ c_m1_nodigit ++ c_m1_long ++
  c_m1_l8 ++ c_m1_body ++ c_m1_test ++ c_m1_none ++ c_m2_zero ++ c_m2_nodigit ++ c_m2_long ++ c_m2_l8 ++
  c_m2_body ++ c_m2_test ++ c_m2_none ++ c_m3_zero ++ c_m3_nodigit ++ c_m3_long ++ c_m3_l8 ++ c_m3_body ++
  c_m3_test ++ c_m3_none ++ c_m4_zero ++ c_m4_nodigit ++ c_m4_long ++ c_m4_l8 ++ c_m4_body ++ c_m4_test ++
  c_m4_none ++ c_m5_zero ++ c_m5_nodigit ++ c_m5_long ++ c_m5_l8 ++ c_m5_body ++ c_m5_test ++ c_m5_none ++
  c_m6_zero ++ c_m6_nodigit ++ c_m6_long ++ c_m6_l8 ++ c_m6_body ++ c_m6_test ++ c_m6_none ++ c_m7_zero ++
  c_m7_nodigit ++ c_m7_long ++ c_m7_l8 ++ c_m7_body ++ c_m7_test ++ c_m7_none

/-! ## The cursor view -/

/-- The bytes of the line at the cursor, as con-leche reads them. -/
abbrev D (x : LsArgs V W) (k : Nat) : List UInt8 := bytesU (x.L.drop (off x.ls k))

/-! ## The cut table -/

inductive Cut (V : Tables2) (W : RestView) where
  | entry
  | next (k : Nat) (p : PState) (q : PImg V W)
  | gen (k : Nat) (p : PState) (q : PImg V W)
  | app (k : Nat) (p : PState) (q : PImg V W)
  | ie (k : Nat) (p : PState) (q : PImg V W)
  | pi (k : Nat) (p : PState) (q : PImg V W)
  | lbody (k : Nat) (p : PState) (q : PImg V W) (sI : List UInt8) (i : Nat) (bi : BinderInfoRec)
  | pbody (k : Nat) (p : PState) (q : PImg V W) (bi : BinderInfoRec)

variable [XHost]

/-- What holds at every cut of the loop, before or inside line `k`: the frame (`rsp` 56 below the entry's, aligned
for a call; r14, r15, DF, the machine constants kept), `rbp` = e, `rbx` = line `k`'s first byte, the parse state `p`
after the first `k` lines with its image `q`, the access facts, and the prediction in `r12`, `r13`. -/
def LoopRegs (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (k : Nat) (p : PState) (q : PImg V W)
    (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbp.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧
  s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls k) ∧
  k ≤ x.ls.length ∧ linesM room x.p (x.ls.take k) = .ok p ∧ POK V W p q ∧
  PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q ∧ Grow2 x.q.img q.img ∧ W.keep x.q.wi q.wi ∧
  ConLecheX86.Prove.F1.PsView.LinesAt x.ls x.L ∧ RdOK x.base x.L.length ∧ RdOK PfNat.nilAddr 16 ∧
  StackAt (dc + 64) t.regs.rsp.toBitVec ∧ dc + 72 < 2 ^ 64 ∧
  ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred s.regs.r12.toBitVec s.regs.r13.toBitVec

/-- The memory at every cut of the loop, relative to the cut's `rsp` `r`: the return cell, the four saved words,
the 24 bytes of locals with the second prediction (`P2Cells`), the call's return slot and the callee's grant `dc`, the
lend of the lines, the 16 nil bytes, the parse state's cells (image `q`), the caller's frame `R`. -/
def LoopMem (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V W)
    (r : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ConLecheX86.Hand.Prove.F1.PsLinesPred2.P2Cells r ∗
  memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)

end ConLecheX86.F2.Prove.F1.PsLines
