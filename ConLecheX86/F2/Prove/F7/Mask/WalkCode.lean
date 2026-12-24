import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.Mask

set_option maxRecDepth 8192

/-- `proj_mask_walk:` (15 instructions). -/
def b_entry : Program := ⸨prog|
proj_mask_walk:
  pushq %rbx
  pushq %r12
  pushq %r13
  movl %edi, %ebx
  movq %rsi, %r12
  xorl %r13d, %r13d
  movq 32(%rbp), %r11
  movq %rdx, 248(%r11)
  testq %rdx, %rdx
  je proj_mask_walk__stands
  movl $1, %eax
  shlq $32, %rax
  movq %rax, %rdi
  shlq $16, %rdi
  movabsq $-9223372036854775808, %rcx⸩

/-- `proj_mask_walk__open:` (8 instructions). -/
def b_open : Program := ⸨prog|
proj_mask_walk__open:
  leaq (%rax,%rcx), %rsi
  movq %rsi, -8(%r11,%rdx,8)
  addq %rax, %rax
  addq %rdi, %rcx
  addq $1, %r13
  subq $1, %rdx
  jne proj_mask_walk__open
  jmp proj_mask_walk__disp⸩

/-- `proj_mask_walk__stands:` (2 instructions). -/
def b_stands : Program := ⸨prog|
proj_mask_walk__stands:
  cmpb $5, 0(%r15,%rdi,4)
  jne proj_mask_walk__no⸩

/-- `proj_mask_walk__stands_l:` (18 instructions). -/
def b_stands_l : Program := ⸨prog|
proj_mask_walk__stands_l:
  movl 4(%r15,%rdi,4), %edi
  cmpb $5, 0(%r15,%rdi,4)
  je proj_mask_walk__stands_l
  cmpb $1, 0(%r15,%rdi,4)
  jne proj_mask_walk__stands_h
  movq 8(%r15,%rdi,4), %rcx
  negq %rcx
  movq -8(%rsi,%rcx,8), %rax
  movl %eax, %edi
  testl %edi, %edi
  je proj_mask_walk__no
  shrq $32, %rax
  andl $2147483647, %eax
  leaq (%rbp,%rax), %rsi
  cmpb $5, 0(%r15,%rdi,4)
  je proj_mask_walk__stands_l
  cmpb $1, 0(%r15,%rdi,4)
  je proj_mask_walk__no⸩

/-- `proj_mask_walk__stands_h:` (7 instructions). -/
def b_stands_h : Program := ⸨prog|
proj_mask_walk__stands_h:
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $4, %eax
  je proj_mask_walk__stands_r
  cmpl $2, %eax
  je proj_mask_walk__stands_r
  cmpl $11, %eax
  jne proj_mask_walk__no⸩

/-- `proj_mask_walk__stands_r:` (4 instructions). -/
def b_stands_r : Program := ⸨prog|
proj_mask_walk__stands_r:
  callq prop_pw
  cmpl $1, %eax
  jb proj_mask_walk__no
  ja proj_mask_walk__yes⸩

/-- `proj_mask_walk__disp:` (18 instructions). -/
def b_disp : Program := ⸨prog|
proj_mask_walk__disp:
  subq $1, 16(%rbp)
  jb proj_mask_walk__no
  movzbl 0(%r15,%rbx,4), %eax
  cmpl $5, %eax
  je proj_mask_walk__app
  cmpl $4, %eax
  je proj_mask_walk__const
  cmpl $6, %eax
  je proj_mask_walk__lam
  cmpl $1, %eax
  je proj_mask_walk__bvar
  cmpl $11, %eax
  je proj_mask_walk__proj
  cmpl $2, %eax
  je proj_mask_walk__stuck
  cmpl $8, %eax
  je proj_mask_walk__no
  jmp proj_mask_walk__other⸩

/-- `proj_mask_walk__app:` (13 instructions). -/
def b_app : Program := ⸨prog|
proj_mask_walk__app:
  cmpq $31, %r13
  jae proj_mask_walk__no
  movl 8(%r15,%rbx,4), %eax
  movl 4(%r15,%rbx,4), %ebx
  movzwl 2(%r15,%rax,4), %ecx
  testl %ecx, %ecx
  je proj_mask_walk__app_put
  cmpb $1, 0(%r15,%rax,4)
  jne proj_mask_walk__app_env
  movq 8(%r15,%rax,4), %rcx
  negq %rcx
  movq -8(%r12,%rcx,8), %rax
  jmp proj_mask_walk__app_put⸩

/-- `proj_mask_walk__app_env:` (2 instructions). -/
def b_app_env : Program := ⸨prog|
proj_mask_walk__app_env:
  movq %r12, %rsi
  xorl %edx, %edx⸩

/-- `proj_mask_walk__app_any:` (10 instructions). -/
def b_app_any : Program := ⸨prog|
proj_mask_walk__app_any:
  orl -4(%rsi), %edx
  subq $8, %rsi
  subq $1, %rcx
  jne proj_mask_walk__app_any
  andl $-2147483648, %edx
  movq %r12, %rcx
  subq %rbp, %rcx
  orq %rdx, %rcx
  shlq $32, %rcx
  orq %rcx, %rax⸩

/-- `proj_mask_walk__app_put:` (4 instructions). -/
def b_app_put : Program := ⸨prog|
proj_mask_walk__app_put:
  movq 32(%rbp), %r11
  movq %rax, (%r11,%r13,8)
  addq $1, %r13
  jmp proj_mask_walk__disp⸩

/-- `proj_mask_walk__bvar:` (10 instructions). -/
def b_bvar : Program := ⸨prog|
proj_mask_walk__bvar:
  movq 8(%r15,%rbx,4), %rcx
  negq %rcx
  movq -8(%r12,%rcx,8), %rax
  movl %eax, %ebx
  testl %ebx, %ebx
  je proj_mask_walk__no
  shrq $32, %rax
  andl $2147483647, %eax
  leaq (%rbp,%rax), %r12
  jmp proj_mask_walk__disp⸩

/-- `proj_mask_walk__lam:` (16 instructions). -/
def b_lam : Program := ⸨prog|
proj_mask_walk__lam:
  testq %r13, %r13
  je proj_mask_walk__other
  movzwl 2(%r15,%rbx,4), %edx
  movq 0(%rbp), %rax
  leaq (%rax,%rdx,8), %rcx
  leaq 256(%rcx), %rcx
  cmpq $14336, %rcx
  ja proj_mask_walk__no
  movq 32(%rbp), %r11
  leaq (%rbp,%rax), %rdi
  testq %rdx, %rdx
  je proj_mask_walk__lam_l
  movq %rdx, %rcx
  shlq $3, %rcx
  movq %r12, %rsi
  subq %rcx, %rsi⸩

/-- `proj_mask_walk__lam_env:` (6 instructions). -/
def b_lam_env : Program := ⸨prog|
proj_mask_walk__lam_env:
  movq (%rsi), %rax
  movq %rax, (%rdi)
  addq $8, %rsi
  addq $8, %rdi
  subq $1, %rdx
  jne proj_mask_walk__lam_env⸩

/-- `proj_mask_walk__lam_l:` (8 instructions). -/
def b_lam_l : Program := ⸨prog|
proj_mask_walk__lam_l:
  movq -8(%r11,%r13,8), %rax
  movq %rax, (%rdi)
  addq $8, %rdi
  movl 8(%r15,%rbx,4), %ebx
  subq $1, %r13
  je proj_mask_walk__lam_end
  cmpb $6, 0(%r15,%rbx,4)
  je proj_mask_walk__lam_l⸩

/-- `proj_mask_walk__lam_end:` (4 instructions). -/
def b_lam_end : Program := ⸨prog|
proj_mask_walk__lam_end:
  movq %rdi, %r12
  subq %rbp, %rdi
  movq %rdi, 0(%rbp)
  jmp proj_mask_walk__disp⸩

/-- `proj_mask_walk__proj:` (15 instructions). -/
def b_proj : Program := ⸨prog|
proj_mask_walk__proj:
  movl %ebx, %eax
  cmpw $0, 2(%r15,%rbx,4)
  je proj_mask_walk__ask
  movl 12(%r15,%rbx,4), %edx
  cmpw $0, 2(%r15,%rdx,4)
  je proj_mask_walk__proj_n
  cmpb $1, 0(%r15,%rdx,4)
  jne proj_mask_walk__no
  movq 8(%r15,%rdx,4), %rcx
  negq %rcx
  movl -8(%r12,%rcx,8), %edx
  testl %edx, %edx
  je proj_mask_walk__no
  cmpw $0, 2(%r15,%rdx,4)
  jne proj_mask_walk__no⸩

/-- `proj_mask_walk__proj_n:` (3 instructions). -/
def b_proj_n : Program := ⸨prog|
proj_mask_walk__proj_n:
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj⸩

/-- `proj_mask_walk__ask:` (10 instructions). -/
def b_ask : Program := ⸨prog|
proj_mask_walk__ask:
  movl %eax, %ebx
  movl 20(%r15,%rax,4), %eax
  testl %eax, %eax
  je proj_mask_walk__wait
  cmpl %eax, %ebx
  je proj_mask_walk__stuck
  movq 32(%rbp), %r11
  cmpq $0, 248(%r11)
  jne proj_mask_walk__closed
  movq $32, 248(%r11)⸩

/-- `proj_mask_walk__closed:` (4 instructions). -/
def b_closed : Program := ⸨prog|
proj_mask_walk__closed:
  movl %eax, %ebx
  cmpw $0, 2(%r15,%rbx,4)
  je proj_mask_walk__disp
  jmp proj_mask_walk__no⸩

/-- `proj_mask_walk__const:` (5 instructions). -/
def b_const : Program := ⸨prog|
proj_mask_walk__const:
  movq 32(%rbp), %r11
  movq %r13, %rcx
  xorl %eax, %eax
  testq %rcx, %rcx
  je proj_mask_walk__const_n⸩

/-- `proj_mask_walk__any:` (3 instructions). -/
def b_any : Program := ⸨prog|
proj_mask_walk__any:
  orl -4(%r11,%rcx,8), %eax
  subq $1, %rcx
  jne proj_mask_walk__any⸩

/-- `proj_mask_walk__const_n:` (22 instructions). -/
def b_const_n : Program := ⸨prog|
proj_mask_walk__const_n:
  movl 8(%r15,%rbx,4), %edx
  movl 16(%r15,%rdx,4), %ecx
  testl %ecx, %ecx
  je proj_mask_walk__no
  movq 1248(%r14), %r8
  cmpb $6, (%r8,%rcx,8)
  je proj_mask_walk__no
  testl %eax, %eax
  jns proj_mask_walk__yes
  testb $24, 20(%r15,%rdx,4)
  jne proj_mask_walk__no
  cmpq $0, 248(%r11)
  je proj_mask_walk__known
  movl %ebx, %edi
  callq prop_pw
  cmpl $1, %eax
  jb proj_mask_walk__no
  ja proj_mask_walk__proof
  movq 32(%rbp), %r11
  movq $0, 248(%r11)
  movl 8(%r15,%rbx,4), %edx
  movq 1248(%r14), %r8⸩

/-- `proj_mask_walk__known:` (17 instructions). -/
def b_known : Program := ⸨prog|
proj_mask_walk__known:
  movl 16(%r15,%rdx,4), %eax
  movzwl (%r8,%rax,8), %ecx
  cmpb $2, %cl
  jne proj_mask_walk__q
  movl 12(%r15,%rbx,4), %esi
  movl 12(%r8,%rax,8), %edi
  movl (%r8,%rdi,8), %edi
  cmpq %rdi, 8(%r15,%rsi,4)
  jne proj_mask_walk__no
  cmpl $514, %ecx
  je proj_mask_walk__q_last
  cmpl $258, %ecx
  jne proj_mask_walk__no
  movl 20(%r8,%rax,8), %ecx
  xorl %edx, %edx
  cmpb $6, 0(%r15,%rcx,4)
  jne proj_mask_walk__value⸩

/-- `proj_mask_walk__peel:` (11 instructions). -/
def b_peel : Program := ⸨prog|
proj_mask_walk__peel:
  movl 8(%r15,%rcx,4), %ecx
  addq $1, %rdx
  cmpb $6, 0(%r15,%rcx,4)
  je proj_mask_walk__peel
  cmpb $11, 0(%r15,%rcx,4)
  jne proj_mask_walk__value
  movl 12(%r15,%rcx,4), %eax
  cmpb $1, 0(%r15,%rax,4)
  jne proj_mask_walk__value
  cmpq $0, 8(%r15,%rax,4)
  jne proj_mask_walk__value⸩

/-- `proj_mask_walk__pf:` (11 instructions). -/
def b_pf : Program := ⸨prog|
proj_mask_walk__pf:
  subq %rdx, %r13
  jbe proj_mask_walk__no
  movl (%r11,%r13,8), %edx
  testl %edx, %edx
  je proj_mask_walk__no
  cmpw $0, 2(%r15,%rdx,4)
  jne proj_mask_walk__no
  movl 8(%r15,%rcx,4), %edi
  movq 24(%r15,%rcx,4), %rsi
  callq st_mk_proj
  jmp proj_mask_walk__ask⸩

/-- `proj_mask_walk__value:` (4 instructions). -/
def b_value : Program := ⸨prog|
proj_mask_walk__value:
  movl 28(%r15,%rbx,4), %eax
  testl %eax, %eax
  jne proj_mask_walk__closed
  jmp proj_mask_walk__wait⸩

/-- `proj_mask_walk__other:` (6 instructions). -/
def b_other : Program := ⸨prog|
proj_mask_walk__other:
  movq 32(%rbp), %r11
  movzwl 2(%r15,%rbx,4), %ecx
  xorl %eax, %eax
  testl %ecx, %ecx
  je proj_mask_walk__other_a
  movq %r12, %rsi⸩

/-- `proj_mask_walk__other_e:` (4 instructions). -/
def b_other_e : Program := ⸨prog|
proj_mask_walk__other_e:
  orl -4(%rsi), %eax
  subq $8, %rsi
  subq $1, %rcx
  jne proj_mask_walk__other_e⸩

/-- `proj_mask_walk__other_a:` (3 instructions). -/
def b_other_a : Program := ⸨prog|
proj_mask_walk__other_a:
  movq %r13, %rcx
  testq %rcx, %rcx
  je proj_mask_walk__other_t⸩

/-- `proj_mask_walk__other_l:` (3 instructions). -/
def b_other_l : Program := ⸨prog|
proj_mask_walk__other_l:
  orl -4(%r11,%rcx,8), %eax
  subq $1, %rcx
  jne proj_mask_walk__other_l⸩

/-- `proj_mask_walk__other_t:` (3 instructions). -/
def b_other_t : Program := ⸨prog|
proj_mask_walk__other_t:
  testl %eax, %eax
  jns proj_mask_walk__yes
  jmp proj_mask_walk__no⸩

/-- `proj_mask_walk__stuck:` (5 instructions). -/
def b_stuck : Program := ⸨prog|
proj_mask_walk__stuck:
  movq 32(%rbp), %r11
  movq %r13, %rcx
  xorl %eax, %eax
  testq %rcx, %rcx
  je proj_mask_walk__yes⸩

/-- `proj_mask_walk__stuck_l:` (12 instructions). -/
def b_stuck_l : Program := ⸨prog|
proj_mask_walk__stuck_l:
  orl -4(%r11,%rcx,8), %eax
  subq $1, %rcx
  jne proj_mask_walk__stuck_l
  testl %eax, %eax
  jns proj_mask_walk__yes
  cmpq $0, 248(%r11)
  je proj_mask_walk__q
  movl %ebx, %edi
  callq prop_pw
  cmpl $1, %eax
  jb proj_mask_walk__no
  ja proj_mask_walk__proof⸩

/-- `proj_mask_walk__q:` (3 instructions). -/
def b_q : Program := ⸨prog|
proj_mask_walk__q:
  leaq -1(%r13), %rbx
  movq $-1, %r12
  jmp proj_mask_walk__q_l⸩

/-- `proj_mask_walk__q_last:` (2 instructions). -/
def b_q_last : Program := ⸨prog|
proj_mask_walk__q_last:
  xorl %ebx, %ebx
  movl $1, %r12d⸩

/-- `proj_mask_walk__q_l:` (32 instructions). -/
def b_q_l : Program := ⸨prog|
proj_mask_walk__q_l:
  subq $1, %r13
  jb proj_mask_walk__yes
  movq 32(%rbp), %r11
  movq (%r11,%rbx,8), %rax
  addq %r12, %rbx
  testq %rax, %rax
  jns proj_mask_walk__q_l
  movl %eax, %edi
  shrq $32, %rax
  andl $2147483647, %eax
  testl %edi, %edi
  jne proj_mask_walk__q_in
  movq 8(%rbp), %rdx
  movq %rdx, %rcx
  shrq $32, %rcx
  testl %eax, %ecx
  jne proj_mask_walk__q_l
  movl %edx, %ecx
  shrl $24, %ecx
  cmpl $6, %ecx
  je proj_mask_walk__no
  movl %eax, %esi
  shrl $16, %esi
  addl %ecx, %ecx
  addl %ecx, %ecx
  shlq %cl, %rsi
  leaq 16777216(%rdx,%rsi), %rdx
  andl $65535, %eax
  shlq $32, %rax
  addq %rax, %rdx
  movq %rdx, 8(%rbp)
  jmp proj_mask_walk__q_l⸩

/-- `proj_mask_walk__q_in:` (10 instructions). -/
def b_q_in : Program := ⸨prog|
proj_mask_walk__q_in:
  leaq (%rbp,%rax), %rsi
  leaq 14336(%rbp), %rax
  cmpq %rax, %r11
  je proj_mask_walk__no
  subq $256, 32(%rbp)
  xorl %edx, %edx
  callq proj_mask_walk
  addq $256, 32(%rbp)
  testl %eax, %eax
  jne proj_mask_walk__q_l⸩

/-- `proj_mask_walk__no:` (2 instructions). -/
def b_no : Program := ⸨prog|
proj_mask_walk__no:
  xorl %eax, %eax
  jmp proj_mask_walk__ret⸩

/-- `proj_mask_walk__yes:` (1 instruction). -/
def b_yes : Program := ⸨prog|
proj_mask_walk__yes:
  movl $1, %eax⸩

/-- `proj_mask_walk__ret:` (4 instructions). -/
def b_ret : Program := ⸨prog|
proj_mask_walk__ret:
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

/-- `proj_mask_walk__wait:` (2 instructions). -/
def b_wait : Program := ⸨prog|
proj_mask_walk__wait:
  movq $1, 24(%rbp)
  jmp proj_mask_walk__no⸩

/-- `proj_mask_walk__proof:` (4 instructions). -/
def b_proof : Program := ⸨prog|
proj_mask_walk__proof:
  movq 32(%rbp), %r11
  cmpq $32, 248(%r11)
  je proj_mask_walk__no
  jmp proj_mask_walk__yes⸩

/-- `proj_mask_walk`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_open ++ b_stands ++ b_stands_l ++ b_stands_h ++ b_stands_r ++ b_disp ++ b_app ++ b_app_env ++ b_app_any ++ b_app_put ++ b_bvar ++ b_lam ++ b_lam_env ++ b_lam_l ++ b_lam_end ++ b_proj ++ b_proj_n ++ b_ask ++ b_closed ++ b_const ++ b_any ++ b_const_n ++ b_known ++ b_peel ++ b_pf ++ b_value ++ b_other ++ b_other_e ++ b_other_a ++ b_other_l ++ b_other_t ++ b_stuck ++ b_stuck_l ++ b_q ++ b_q_last ++ b_q_l ++ b_q_in ++ b_no ++ b_yes ++ b_ret ++ b_wait ++ b_proof

end ConLecheX86.F2.Prove.F7.Mask
