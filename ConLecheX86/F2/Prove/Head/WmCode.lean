import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.Head.AskCode

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Head.WmCode

/-- `wm_force:` (16 instructions). -/
def fo0 : Program := ⸨prog|
wm_force:
  movl (%rdi), %eax
  testl %eax, %eax
  jne wm_force__ret
  movl 4096(%rdi), %ecx
  movq 8(%rbp,%rcx), %rax
  testq %rax, %rax
  jne wm_force__hl
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdi
  pushq %rcx
  subq $8, %rsp
  movl (%rbp,%rcx), %edi
  movl 4(%rbp,%rcx), %esi
  addq %rbp, %rsi
  callq wm_inst⸩

/-- `wm_force__done:` (4 instructions). -/
def fo1 : Program := ⸨prog|
wm_force__done:
  addq $8, %rsp
  popq %rcx
  popq %rdi
  movl %eax, 8(%rbp,%rcx)⸩

/-- `wm_force__put:` (1 instructions). -/
def fo2 : Program := ⸨prog|
wm_force__put:
  movl %eax, (%rdi)⸩

/-- `wm_force__ret:` (1 instructions). -/
def fo3 : Program := ⸨prog|
wm_force__ret:
  retq⸩

/-- `wm_force__hl:` (14 instructions). -/
def fo4 : Program := ⸨prog|
wm_force__hl:
  testl %eax, %eax
  jne wm_force__put
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdi
  pushq %rcx
  subq $8, %rsp
  movq %rax, %rdx
  shrq $32, %rdx
  movl (%rbp,%rcx), %edi
  movl 4(%rbp,%rcx), %esi
  addq %rbp, %rsi
  callq wm_inst_l
  jmp wm_force__done⸩

/-- `wm_lv:` (11 instructions). -/
def lv0 : Program := ⸨prog|
wm_lv:
  movl 8(%r15,%rsi,4), %r11d
  movl 16(%r15,%r11,4), %eax
  movq 1248(%r14), %r8
  leaq (%r8,%rax,8), %r9
  movl 12(%r9), %eax
  movl %edi, %ecx
  movl 12(%r15,%rsi,4), %edx
  leaq 16(%r15,%rdx,4), %rsi
  leaq 4(%r8,%rax,8), %rdi
  movl (%r8,%rax,8), %edx
  jmp inst_lparams_x⸩

/-- `wm_inst:` (12 instructions). -/
def ins0 : Program := ⸨prog|
wm_inst:
  movzwl 2(%r15,%rdi,4), %eax
  testl %eax, %eax
  je wm_inst__closed
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %r12
  pushq %r13
  movl %edi, %ebx
  movq %rsi, %r12
  movl %eax, %r13d
  negq %r13⸩

/-- `wm_inst__l:` (4 instructions). -/
def ins1 : Program := ⸨prog|
wm_inst__l:
  cmpl $0, (%r12,%r13,4)
  jne wm_inst__n
  leaq (%r12,%r13,4), %rdi
  callq wm_force⸩

/-- `wm_inst__n:` (13 instructions). -/
def ins2 : Program := ⸨prog|
wm_inst__n:
  addq $1, %r13
  jne wm_inst__l
  movl %ebx, %edi
  movq %r12, %rsi
  movzwl 2(%r15,%rbx,4), %edx
  xorl %ecx, %ecx
  cmpb $240, 1(%r15,%rbx,4)
  jae wm_inst__big
  callq inst_rev_range_c
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

/-- `wm_inst__big:` (18 instructions). -/
def ins3 : Program := ⸨prog|
wm_inst__big:
  movq %r12, %r13
  subq %rbp, %r13
  shlq $32, %r13
  movl 3640(%r14), %eax
  addq %rax, %r13
  cmpq %r13, 56(%rbp)
  jne wm_inst__new
  subl $65536, 3640(%r14)
  movl $0, 3644(%r14)
  movl $2, 4020(%r14)
  callq asks_range_big
  movl $0, 4020(%r14)
  movl 56(%rbp), %ecx
  movl %ecx, 3640(%r14)
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

/-- `wm_inst__new:` (10 instructions). -/
def ins4 : Program := ⸨prog|
wm_inst__new:
  movl $1, 4020(%r14)
  callq asks_range_big
  movl $0, 4020(%r14)
  movl 3640(%r14), %ecx
  cmpl %r13d, %ecx
  je wm_inst__r
  movl %r13d, %edx
  subq %rdx, %r13
  addq %rcx, %r13
  movq %r13, 56(%rbp)⸩

/-- `wm_inst__r:` (4 instructions). -/
def ins5 : Program := ⸨prog|
wm_inst__r:
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

/-- `wm_inst__closed:` (2 instructions). -/
def ins6 : Program := ⸨prog|
wm_inst__closed:
  movl %edi, %eax
  retq⸩

def ins6F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax⸩

/-- `wm_inst_l:` (12 instructions). -/
def il0 : Program := ⸨prog|
wm_inst_l:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %r12
  pushq %r13
  subq $16, %rsp
  movl %edi, %ebx
  movq %rsi, %r12
  movq %rdx, 0(%rsp)
  movzwl 2(%r15,%rdi,4), %r13d
  negq %r13
  je wm_inst_l__go⸩

/-- `wm_inst_l__l:` (4 instructions). -/
def il1 : Program := ⸨prog|
wm_inst_l__l:
  cmpl $0, (%r12,%r13,4)
  jne wm_inst_l__n
  leaq (%r12,%r13,4), %rdi
  callq wm_force⸩

/-- `wm_inst_l__n:` (2 instructions). -/
def il2 : Program := ⸨prog|
wm_inst_l__n:
  addq $1, %r13
  jne wm_inst_l__l⸩

/-- `wm_inst_l__go:` (11 instructions). -/
def il3 : Program := ⸨prog|
wm_inst_l__go:
  movl %ebx, %edi
  movq %r12, %rsi
  movzwl 2(%r15,%rbx,4), %edx
  movq 0(%rsp), %rcx
  movq $0, 56(%rbp)
  callq asks_inst_lr
  addq $16, %rsp
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

/-- `wm_run:` (20 instructions). -/
def r0 : Program := ⸨prog|
wm_run:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq 680(%r14), %r9
  leaq 24880(%r9), %rax
  cmpq 688(%r14), %rax
  ja wm_run__noroom
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %r9, %rbp
  movq %rax, 680(%r14)
  movq %rsi, 0(%rbp)
  movq %rdx, 8(%rbp)
  movq %rcx, 16(%rbp)
  movq %r8, 24(%rbp)
  movq $0, 104(%rbp)
  movq %rdi, 120(%rbp)
  movl %edi, %ebx⸩

/-- `wm_run__round:` (9 instructions). -/
def r1 : Program := ⸨prog|
wm_run__round:
  subq $262144, 64(%r14)
  jb cl_exhausted
  movq $0, 56(%rbp)
  leaq 4224(%rbp), %r13
  movq %r13, %r12
  movq %r13, 32(%rbp)
  movq $8320, 40(%rbp)
  movq $4096, 48(%rbp)
  movq $4096, 112(%rbp)⸩

/-- `wm_run__disp:` (3 instructions). -/
def r2 : Program := ⸨prog|
wm_run__disp:
  movzbl (%r15,%rbx,4), %eax
  cmpl $5, %eax
  je wm_run__app⸩

/-- `wm_run__disp_c:` (11 instructions). -/
def r3 : Program := ⸨prog|
wm_run__disp_c:
  cmpl $4, %eax
  je wm_run__const
  cmpl $6, %eax
  je wm_run__lam
  cmpl $11, %eax
  je wm_run__proj
  cmpl $1, %eax
  je wm_run__bvar
  cmpl $8, %eax
  je wm_run__let
  jmp wm_run__stop⸩

/-- `wm_run__app:` (1 instructions). -/
def r4 : Program := ⸨prog|
wm_run__app:
  leaq 128(%rbp), %r8⸩

/-- `wm_run__app_l:` (8 instructions). -/
def r5 : Program := ⸨prog|
wm_run__app_l:
  cmpq %r8, %r13
  jbe wm_run__hand
  movl 8(%r15,%rbx,4), %ecx
  movl 4(%r15,%rbx,4), %ebx
  subq $4, %r13
  cmpw $0, 2(%r15,%rcx,4)
  jne wm_run__app_open
  movl %ecx, (%r13)⸩

/-- `wm_run__app_n:` (2 instructions). -/
def r6 : Program := ⸨prog|
wm_run__app_n:
  cmpb $5, (%r15,%rbx,4)
  je wm_run__app_l⸩

/-- `wm_run__disp_na:` (2 instructions). -/
def r7 : Program := ⸨prog|
wm_run__disp_na:
  movzbl (%r15,%rbx,4), %eax
  jmp wm_run__disp_c⸩

/-- `wm_run__app_open:` (10 instructions). -/
def r8 : Program := ⸨prog|
wm_run__app_open:
  cmpb $1, (%r15,%rcx,4)
  jne wm_run__app_rec
  movslq 4(%r15,%rcx,4), %rdx
  movl -4(%r12,%rdx,4), %eax
  movl 4092(%r12,%rdx,4), %ecx
  movl %eax, (%r13)
  movl %ecx, 4096(%r13)
  cmpb $5, (%r15,%rbx,4)
  je wm_run__app_l
  jmp wm_run__disp_na⸩

/-- `wm_run__app_rec:` (15 instructions). -/
def r9 : Program := ⸨prog|
wm_run__app_rec:
  movq 40(%rbp), %rax
  cmpq $24848, %rax
  ja wm_run__app_full
  movl %ecx, (%rbp,%rax)
  movq %r12, %rdx
  subq %rbp, %rdx
  movl %edx, 4(%rbp,%rax)
  movq $0, 8(%rbp,%rax)
  movl $0, (%r13)
  movl %eax, 4096(%r13)
  addq $16, %rax
  movq %rax, 40(%rbp)
  cmpb $5, (%r15,%rbx,4)
  je wm_run__app_l
  jmp wm_run__disp_na⸩

/-- `wm_run__app_full:` (6 instructions). -/
def r10 : Program := ⸨prog|
wm_run__app_full:
  movl %ecx, %edi
  movq %r12, %rsi
  callq wm_inst
  movl %eax, (%r13)
  leaq 128(%rbp), %r8
  jmp wm_run__app_n⸩

/-- `wm_run__bvar:` (12 instructions). -/
def r11 : Program := ⸨prog|
wm_run__bvar:
  movslq 4(%r15,%rbx,4), %rcx
  movl -4(%r12,%rcx,4), %ebx
  testl %ebx, %ebx
  jne wm_run__disp
  movl 4092(%r12,%rcx,4), %ecx
  movq 8(%rbp,%rcx), %rax
  testq %rax, %rax
  jne wm_run__bvar_hl
  movl (%rbp,%rcx), %ebx
  movl 4(%rbp,%rcx), %r12d
  addq %rbp, %r12
  jmp wm_run__disp⸩

/-- `wm_run__bvar_hl:` (9 instructions). -/
def r12 : Program := ⸨prog|
wm_run__bvar_hl:
  movl %eax, %ebx
  testl %eax, %eax
  jne wm_run__disp
  shrq $32, %rax
  movq %rax, 64(%rbp)
  movl (%rbp,%rcx), %ebx
  movl 4(%rbp,%rcx), %r12d
  addq %rbp, %r12
  jmp wm_run__ldisp⸩

/-- `wm_run__const:` (3 instructions). -/
def r13 : Program := ⸨prog|
wm_run__const:
  movl 8(%r15,%rbx,4), %edx
  testb $24, 20(%r15,%rdx,4)
  jne wm_run__c_nat⸩

/-- `wm_run__c_val:` (9 instructions). -/
def r14 : Program := ⸨prog|
wm_run__c_val:
  movl 28(%r15,%rbx,4), %eax
  testl %eax, %eax
  je wm_run__c_link
  cmpl $0, 16(%r15,%rdx,4)
  je wm_run__hand
  cmpw $0, 2(%r15,%rax,4)
  jne wm_run__hand
  cmpq $4089, 48(%rbp)
  jb wm_run__ask⸩

/-- `wm_run__asked:` (6 instructions). -/
def r14a : Program := ⸨prog|
wm_run__asked:
  subq $1, 112(%rbp)
  jb wm_run__c_lim
  movl %eax, %ebx
  cmpb $6, (%r15,%rbx,4)
  je wm_run__lam
  jmp wm_run__disp⸩

/-- `wm_run__c_nat:` (40 instructions). -/
def r15 : Program := ⸨prog|
wm_run__c_nat:
  movzbl 20(%r15,%rdx,4), %eax
  andl $31, %eax
  subl $8, %eax
  jbe wm_run__c_val
  cmpl $16, %eax
  ja wm_run__c_link
  movq 32(%rbp), %rcx
  subq %r13, %rcx
  cmpq $8, %rcx
  ja wm_run__c_link
  jne wm_run__hand
  cmpl $14, %eax
  ja wm_run__hand
  cmpq $0, 104(%rbp)
  jne wm_run__hand
  movq %r13, %rdi
  callq wm_force
  leaq 4(%r13), %rdi
  callq wm_force
  movl %ebx, %edi
  movl (%r13), %esi
  movl 4(%r13), %edx
  movl %esi, 80(%rbp)
  movl %edx, 84(%rbp)
  leaq 136(%rbp), %rax
  movq %rax, 680(%r14)
  movq 0(%rbp), %rcx
  movq $0, 56(%rbp)
  callq reduce_nat2
  leaq 24880(%rbp), %rcx
  movq %rcx, 680(%r14)
  testq %rax, %rax
  je wm_run__nat_no
  movl %eax, %ebx
  movzbl (%r15,%rbx,4), %ecx
  cmpl $9, %ecx
  je wm_run__answer
  cmpl $10, %ecx
  je wm_run__answer
  jmp wm_run__again⸩

/-- `wm_run__nat_no:` (5 instructions). -/
def r16 : Program := ⸨prog|
wm_run__nat_no:
  movq 80(%rbp), %rax
  movq %rax, (%r13)
  movq $8320, 40(%rbp)
  movl 8(%r15,%rbx,4), %edx
  movl $8, %ecx⸩

/-- `wm_run__c_link:` (21 instructions). -/
def r17 : Program := ⸨prog|
wm_run__c_link:
  movl 16(%r15,%rdx,4), %eax
  testl %eax, %eax
  je wm_run__hand
  movq 1248(%r14), %r8
  leaq (%r8,%rax,8), %r9
  movzbl (%r9), %eax
  cmpl $2, %eax
  je wm_run__defn
  cmpl $6, %eax
  je wm_run__rec
  cmpl $5, %eax
  jne wm_run__stop
  movq 32(%rbp), %rcx
  subq %r13, %rcx
  cmpl 8212(%r14), %edx
  je wm_run__succ
  cmpq $1, 104(%rbp)
  ja wm_run__ctor
  cmpq $0, 8(%rbp)
  jne wm_run__ctor
  jmp wm_run__stop⸩

/-- `wm_run__succ:` (3 instructions). -/
def r18 : Program := ⸨prog|
wm_run__succ:
  cmpq $4, %rcx
  je wm_run__hand
  jmp wm_run__stop⸩

/-- `wm_run__defn:` (10 instructions). -/
def r19 : Program := ⸨prog|
wm_run__defn:
  movl 12(%r15,%rbx,4), %ecx
  movl 12(%r9), %eax
  movl (%r8,%rax,8), %eax
  cmpq %rax, 8(%r15,%rcx,4)
  jne wm_run__stop
  subq $1, 112(%rbp)
  jb wm_run__c_lim
  movl 28(%r15,%rbx,4), %eax
  testl %eax, %eax
  jne wm_run__defn_v⸩

/-- `wm_run__defn_x:` (15 instructions). -/
def r20 : Program := ⸨prog|
wm_run__defn_x:
  movl 20(%r9), %eax
  testl $512, (%r15,%rax,4)
  je wm_run__defn_c
  cmpw $0, 2(%r15,%rax,4)
  jne wm_run__defn_c
  imulq $-1640531535, %rbx, %rcx
  shrq $13, %rcx
  andq $65528, %rcx
  addq %r14, %rcx
  cmpl %ebx, 2785280(%rcx)
  jne wm_run__defn_n
  cmpl $3, 2785284(%rcx)
  jae wm_run__defn_c
  addl $1, 2785284(%rcx)
  jmp wm_run__defn_r⸩

/-- `wm_run__defn_n:` (2 instructions). -/
def r21 : Program := ⸨prog|
wm_run__defn_n:
  movl %ebx, 2785280(%rcx)
  movl $1, 2785284(%rcx)⸩

/-- `wm_run__defn_r:` (3 instructions). -/
def r22 : Program := ⸨prog|
wm_run__defn_r:
  movl %ebx, 64(%rbp)
  movl %eax, %ebx
  jmp wm_run__ldisp⸩

/-- `wm_run__defn_c:` (3 instructions). -/
def r23 : Program := ⸨prog|
wm_run__defn_c:
  movl %ebx, %edi
  movq $0, 56(%rbp)
  callq asks_const_val⸩

/-- `wm_run__defn_v:` (4 instructions). -/
def r24 : Program := ⸨prog|
wm_run__defn_v:
  cmpw $0, 2(%r15,%rax,4)
  jne wm_run__hand
  movl %eax, %ebx
  jmp wm_run__disp⸩

/-- `wm_run__c_lim:` (25 instructions). -/
def r25 : Program := ⸨prog|
wm_run__c_lim:
  movq $0, 112(%rbp)
  cmpq $1, 104(%rbp)
  jne wm_run__hand
  cmpq 32(%rbp), %r13
  je wm_run__stop
  movl 8(%r15,%rbx,4), %edx
  testb $24, 20(%r15,%rdx,4)
  jne wm_run__stop
  movl 16(%r15,%rdx,4), %eax
  testl %eax, %eax
  je wm_run__hand
  movq 1248(%r14), %r8
  leaq (%r8,%rax,8), %r9
  cmpb $2, (%r9)
  jne wm_run__hand
  movzbl 1(%r9), %edx
  movl $1, %ecx
  cmpl $1, %edx
  je wm_run__c_ab
  cmpl $2, %edx
  jne wm_run__c_rk
  movl $1, %ecx
  shlq $32, %rcx
  addq 24(%r9), %rcx
  jmp wm_run__c_rk⸩

/-- `wm_run__c_ab:` (2 instructions). -/
def r26 : Program := ⸨prog|
wm_run__c_ab:
  movl $2, %ecx
  shlq $32, %rcx⸩

/-- `wm_run__c_rk:` (13 instructions). -/
def r27 : Program := ⸨prog|
wm_run__c_rk:
  cmpq 120(%rbp), %rcx
  jbe wm_run__stop
  movl 12(%r15,%rbx,4), %ecx
  movl 12(%r9), %eax
  movl (%r8,%rax,8), %eax
  cmpq %rax, 8(%r15,%rcx,4)
  jne wm_run__stop
  subq $1, 48(%rbp)
  jb wm_run__hand
  movl 28(%r15,%rbx,4), %eax
  testl %eax, %eax
  jne wm_run__defn_v
  jmp wm_run__defn_x⸩

/-- `wm_run__rec:` (18 instructions). -/
def r28 : Program := ⸨prog|
wm_run__rec:
  movl 12(%r15,%rbx,4), %edx
  movl 12(%r9), %eax
  movl (%r8,%rax,8), %eax
  cmpq %rax, 8(%r15,%rdx,4)
  jne wm_run__stop
  movl 24(%r9), %eax
  leaq 4(,%rax,4), %rax
  movq 32(%rbp), %rcx
  subq %r13, %rcx
  cmpq %rcx, %rax
  ja wm_run__stop
  movq %r9, 64(%rbp)
  movq %r8, 72(%rbp)
  movq %rdx, 80(%rbp)
  movq %rax, 88(%rbp)
  movq %rbx, 96(%rbp)
  cmpq %rcx, %rax
  jb wm_run__rec_x⸩

/-- `wm_run__rec_y:` (6 instructions). -/
def r28y : Program := ⸨prog|
wm_run__rec_y:
  leaq -4(%r13,%rax), %rdi
  movl (%rdi), %ecx
  testl %ecx, %ecx
  jne wm_run__rec_m
  callq wm_force
  movl %eax, %ecx⸩

/-- `wm_run__rec_m:` (17 instructions). -/
def r29 : Program := ⸨prog|
wm_run__rec_m:
  movq 64(%rbp), %rdi
  movq 72(%rbp), %rsi
  movq 96(%rbp), %rdx
  movq 0(%rbp), %r8
  movq $0, 56(%rbp)
  callq wm_iota
  testl %eax, %eax
  je wm_run__rec_no
  cmpw $0, 2(%r15,%rdx,4)
  jne wm_run__rec_old
  movq 64(%rbp), %r9
  movl 28(%r9), %esi
  shlq $2, %rsi
  movq 88(%rbp), %r10
  cmpq %r10, %rsi
  jbe wm_run__rec_p
  movq %r10, %rsi⸩

/-- `wm_run__rec_p:` (14 instructions). -/
def r30 : Program := ⸨prog|
wm_run__rec_p:
  addq %r13, %r10
  movq 32(%rbp), %r11
  leaq (%rsi,%rcx,4), %rbx
  cmpq $4096, %rbx
  ja wm_run__rec_full
  movzwl 2(%r15,%rax,4), %r8d
  shlq $2, %r8
  cmpq %rbx, %r8
  ja wm_run__rec_full
  movq %r11, %rdi
  subq %rbx, %rdi
  cmpq %r13, %rdi
  jbe wm_run__rec_low
  movq %r13, %rdi⸩

/-- `wm_run__rec_low:` (14 instructions). -/
def r31 : Program := ⸨prog|
wm_run__rec_low:
  movq %rdi, %r8
  addq %r10, %r8
  subq %r11, %r8
  leaq 128(%rbp), %r9
  cmpq %r9, %r8
  jb wm_run__rec_full
  subq $1, 48(%rbp)
  jb wm_run__rec_full
  leaq (%rdi,%rbx), %r12
  movl %eax, %ebx
  movq %rdi, 32(%rbp)
  movq %rdi, %r8
  cmpq %r10, %r11
  je wm_run__rec_pre⸩

/-- `wm_run__rec_r:` (8 instructions). -/
def r32 : Program := ⸨prog|
wm_run__rec_r:
  subq $4, %r11
  subq $4, %r8
  movl (%r11), %eax
  movl 4096(%r11), %r9d
  movl %eax, (%r8)
  movl %r9d, 4096(%r8)
  cmpq %r10, %r11
  jne wm_run__rec_r⸩

/-- `wm_run__rec_pre:` (6 instructions). -/
def r33 : Program := ⸨prog|
wm_run__rec_pre:
  cmpq %r13, %rdi
  je wm_run__rec_f
  testq %rsi, %rsi
  je wm_run__rec_f
  addq %r13, %rsi
  movq %r13, %r10⸩

/-- `wm_run__rec_q:` (8 instructions). -/
def r34 : Program := ⸨prog|
wm_run__rec_q:
  movl (%r10), %eax
  movl 4096(%r10), %r11d
  movl %eax, (%rdi)
  movl %r11d, 4096(%rdi)
  addq $4, %r10
  addq $4, %rdi
  cmpq %rsi, %r10
  jne wm_run__rec_q⸩

/-- `wm_run__rec_f:` (4 instructions). -/
def r35 : Program := ⸨prog|
wm_run__rec_f:
  movq %r8, %r13
  testq %rcx, %rcx
  je wm_run__disp
  movq %r12, %rdi⸩

/-- `wm_run__rec_g:` (7 instructions). -/
def r36 : Program := ⸨prog|
wm_run__rec_g:
  movl 8(%r15,%rdx,4), %eax
  movl 4(%r15,%rdx,4), %edx
  subq $4, %rdi
  movl %eax, (%rdi)
  subq $1, %rcx
  jne wm_run__rec_g
  jmp wm_run__disp⸩

/-- `wm_run__rec_x:` (21 instructions). -/
def r36a : Program := ⸨prog|
wm_run__rec_x:
  movl -4(%r13,%rax), %edi
  testl %edi, %edi
  je wm_run__rec_y
  cmpb $255, (%r15,%rdi,4)
  jne wm_run__rec_y
  cmpl $4, %eax
  je wm_run__rec_y
  movl -8(%r13,%rax), %edx
  imulq $1821285621, %rdx, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $16, %rcx
  andl $32760, %ecx
  addq %r14, %rcx
  cmpl %edx, 57671680(%rcx)
  jne wm_run__rec_xn
  movl 57671684(%rcx), %edx
  cmpl $15, %edx
  jae wm_run__rec_xh
  addl $1, 57671684(%rcx)
  jmp wm_run__rec_y⸩

/-- `wm_run__rec_xn:` (3 instructions). -/
def r36b : Program := ⸨prog|
wm_run__rec_xn:
  movl %edx, 57671680(%rcx)
  movl $1, 57671684(%rcx)
  jmp wm_run__rec_y⸩

/-- `wm_run__rec_xh:` (5 instructions). -/
def r36c : Program := ⸨prog|
wm_run__rec_xh:
  je wm_run__rec_xm
  cmpq $1, 104(%rbp)
  je wm_run__rec_y
  movl %edx, %edi
  movq %rax, %rsi⸩

/-- `wm_run__rec_xg:` (17 instructions). -/
def r36d : Program := ⸨prog|
wm_run__rec_xg:
  cmpb $5, (%r15,%rdx,4)
  jne wm_run__rec_y
  movl 8(%r15,%rdx,4), %ecx
  cmpl %ecx, -4(%r13,%rsi)
  jne wm_run__rec_y
  movl 4(%r15,%rdx,4), %edx
  subq $4, %rsi
  jne wm_run__rec_xg
  cmpl %ebx, %edx
  jne wm_run__rec_y
  movl $4, %esi
  callq kr_x_get
  testl %eax, %eax
  je wm_run__rec_xz
  movl 8(%r15,%rax,4), %ecx
  cmpb $6, (%r15,%rcx,4)
  je wm_run__rec_xl⸩

/-- `wm_run__rec_xt:` (1 instructions). -/
def r36e : Program := ⸨prog|
wm_run__rec_xt:
  addq 88(%rbp), %r13⸩

/-- `wm_run__rec_xs:` (47 instructions). -/
def r36es : Program := ⸨prog|
wm_run__rec_xs:
  movl %eax, %ebx
  subq $1, 48(%rbp)
  jb wm_run__hand_t
  movq 32(%rbp), %rcx
  subq %r13, %rcx
  cmpq $4, %rcx
  jne wm_run__lam
  leaq 132(%rbp), %r8
  cmpq %r8, %r13
  jbe wm_run__lam
  cmpq $24848, 40(%rbp)
  ja wm_run__lam
  movl 8(%r15,%rbx,4), %ecx
  cmpb $5, (%r15,%rcx,4)
  jne wm_run__lam
  movl 4(%r15,%rcx,4), %edi
  cmpw $0, 2(%r15,%rdi,4)
  jne wm_run__lam
  cmpb $5, (%r15,%rdi,4)
  jne wm_run__lam
  movl $4, %esi
  callq kr_x_get
  testl %eax, %eax
  je wm_run__lam
  movl 8(%r15,%rax,4), %ecx
  cmpb $6, (%r15,%rcx,4)
  je wm_run__lam
  movl 8(%r15,%rbx,4), %ecx
  movl 8(%r15,%rcx,4), %ecx
  leaq 4(%r13), %r12
  movq %r13, 32(%rbp)
  subq $4, %r13
  cmpw $0, 2(%r15,%rcx,4)
  je wm_run__rec_xv
  cmpb $1, (%r15,%rcx,4)
  je wm_run__rec_x0
  movq 40(%rbp), %rdx
  movl %ecx, (%rbp,%rdx)
  movq %r12, %r9
  subq %rbp, %r9
  movl %r9d, 4(%rbp,%rdx)
  movq $0, 8(%rbp,%rdx)
  movl $0, (%r13)
  movl %edx, 4096(%r13)
  addq $16, %rdx
  movq %rdx, 40(%rbp)
  jmp wm_run__rec_xs⸩

/-- `wm_run__rec_xv:` (2 instructions). -/
def r36ev : Program := ⸨prog|
wm_run__rec_xv:
  movl %ecx, (%r13)
  jmp wm_run__rec_xs⸩

/-- `wm_run__rec_x0:` (5 instructions). -/
def r36e0 : Program := ⸨prog|
wm_run__rec_x0:
  movl -4(%r12), %edx
  movl 4092(%r12), %r9d
  movl %edx, (%r13)
  movl %r9d, 4096(%r13)
  jmp wm_run__rec_xs⸩

/-- `wm_run__rec_xl:` (4 instructions). -/
def r36f : Program := ⸨prog|
wm_run__rec_xl:
  movq 32(%rbp), %rdx
  subq %r13, %rdx
  subq 88(%rbp), %rdx
  movl %eax, %ecx⸩

/-- `wm_run__rec_xi:` (6 instructions). -/
def r36g : Program := ⸨prog|
wm_run__rec_xi:
  cmpb $6, (%r15,%rcx,4)
  jne wm_run__rec_xt
  movl 8(%r15,%rcx,4), %ecx
  subq $4, %rdx
  jae wm_run__rec_xi
  jmp wm_run__rec_xz⸩

/-- `wm_run__rec_xm:` (9 instructions). -/
def r36h : Program := ⸨prog|
wm_run__rec_xm:
  cmpq $1, 104(%rbp)
  je wm_run__rec_y
  cmpq $0, 3848(%r14)
  jne wm_run__rec_y
  cmpb $0, 1240(%r14)
  jne wm_run__rec_y
  cmpq $0, 536(%r14)
  jne wm_run__rec_y
  movq %rax, %rsi⸩

/-- `wm_run__rec_xc:` (31 instructions). -/
def r36i : Program := ⸨prog|
wm_run__rec_xc:
  cmpl $0, -4(%r13,%rsi)
  je wm_run__rec_xo
  subq $4, %rsi
  jne wm_run__rec_xc
  movq %rcx, 80(%rbp)
  movl %ebx, %edi
  movq %r13, %rsi
  xorl %edx, %edx
  movq %rax, %rcx
  shrq $2, %rcx
  callq mk_app_n
  movl %eax, %ebx
  movq $0, 56(%rbp)
  testl $-65280, (%r15,%rax,4)
  jne wm_run__rec_xf
  movl %eax, %edi
  movq 0(%rbp), %rsi
  movq 32(%rbp), %rdx
  subq %r13, %rdx
  subq 88(%rbp), %rdx
  shrq $2, %rdx
  callq wm_head
  movq 80(%rbp), %rcx
  testl %eax, %eax
  je wm_run__rec_xf
  movl %ebx, 57671684(%rcx)
  movl %ebx, %edi
  movl $4, %esi
  movl %eax, %edx
  callq kr_x_put
  jmp wm_run__rec_xz⸩

/-- `wm_run__rec_xf:` (3 instructions). -/
def r36j : Program := ⸨prog|
wm_run__rec_xf:
  movq 80(%rbp), %rcx
  movq 96(%rbp), %rbx
  movl %ebx, 57671684(%rcx)⸩

/-- `wm_run__rec_xz:` (5 instructions). -/
def r36k : Program := ⸨prog|
wm_run__rec_xz:
  movq 96(%rbp), %rbx
  movl 12(%r15,%rbx,4), %edx
  movq %rdx, 80(%rbp)
  movq 88(%rbp), %rax
  jmp wm_run__rec_y⸩

/-- `wm_run__rec_xo:` (2 instructions). -/
def r36l : Program := ⸨prog|
wm_run__rec_xo:
  movl %ebx, 57671684(%rcx)
  jmp wm_run__rec_y⸩

/-- `wm_run__rec_full:` (2 instructions). -/
def r37 : Program := ⸨prog|
wm_run__rec_full:
  movq 96(%rbp), %rbx
  jmp wm_run__hand⸩

/-- `wm_run__rec_no:` (4 instructions). -/
def r38 : Program := ⸨prog|
wm_run__rec_no:
  testl %edx, %edx
  jne wm_run__rec_old
  movq 96(%rbp), %rbx
  jmp wm_run__stop⸩

/-- `wm_run__rec_old:` (3 instructions). -/
def r39 : Program := ⸨prog|
wm_run__rec_old:
  movq 88(%rbp), %rax
  movq %r13, %rbx
  leaq (%r13,%rax), %r12⸩

/-- `wm_run__rec_l:` (4 instructions). -/
def r40 : Program := ⸨prog|
wm_run__rec_l:
  cmpl $0, (%rbx)
  jne wm_run__rec_n
  movq %rbx, %rdi
  callq wm_force⸩

/-- `wm_run__rec_n:` (19 instructions). -/
def r41 : Program := ⸨prog|
wm_run__rec_n:
  addq $4, %rbx
  cmpq %r12, %rbx
  jne wm_run__rec_l
  movq 64(%rbp), %rdi
  movq 72(%rbp), %rsi
  movq 80(%rbp), %rdx
  movq %r13, %rcx
  movq 88(%rbp), %r8
  shrq $2, %r8
  movq 0(%rbp), %r9
  movq $0, 56(%rbp)
  callq iota_rec
  movq 96(%rbp), %rbx
  testq %rax, %rax
  je wm_run__stop
  movl %eax, %ebx
  movq %r12, %r13
  subq $1, 48(%rbp)
  jb wm_run__hand_t⸩

/-- `wm_run__enter:` (3 instructions). -/
def r42 : Program := ⸨prog|
wm_run__enter:
  cmpw $0, 2(%r15,%rbx,4)
  je wm_run__disp
  jmp wm_run__hand_t⸩

/-- `wm_run__lam:` (9 instructions). -/
def r43 : Program := ⸨prog|
wm_run__lam:
  movq 32(%rbp), %rdi
  cmpq %rdi, %r13
  je wm_run__stop
  subq $1, 48(%rbp)
  jb wm_run__hand
  movq %r13, %r10
  movzwl 2(%r15,%rbx,4), %edx
  testl %edx, %edx
  jne wm_run__lam_env⸩

/-- `wm_run__lam_peel:` (1 instructions). -/
def r44 : Program := ⸨prog|
wm_run__lam_peel:
  movq %r13, %r12⸩

/-- `wm_run__lam_l:` (14 instructions). -/
def r45 : Program := ⸨prog|
wm_run__lam_l:
  movl 8(%r15,%rbx,4), %ebx
  addq $4, %r12
  cmpq %rdi, %r12
  je wm_run__lam_all
  cmpb $6, (%r15,%rbx,4)
  je wm_run__lam_l
  movq %r12, %rax
  subq %rdi, %rax
  addq %r10, %rax
  leaq 128(%rbp), %r8
  cmpq %r8, %rax
  jb wm_run__lam_full
  movq %r10, 32(%rbp)
  movq %r10, %r13⸩

/-- `wm_run__lam_rest:` (9 instructions). -/
def r46 : Program := ⸨prog|
wm_run__lam_rest:
  subq $4, %rdi
  subq $4, %r13
  movl (%rdi), %eax
  movl 4096(%rdi), %ecx
  movl %eax, (%r13)
  movl %ecx, 4096(%r13)
  cmpq %r12, %rdi
  jne wm_run__lam_rest
  jmp wm_run__disp⸩

/-- `wm_run__lam_all:` (3 instructions). -/
def r47 : Program := ⸨prog|
wm_run__lam_all:
  movq %r10, %r13
  movq %r10, 32(%rbp)
  jmp wm_run__disp⸩

/-- `wm_run__lam_full:` (2 instructions). -/
def r48 : Program := ⸨prog|
wm_run__lam_full:
  movq %r12, %r13
  jmp wm_run__hand⸩

/-- `wm_run__lam_env:` (8 instructions). -/
def r49 : Program := ⸨prog|
wm_run__lam_env:
  shlq $2, %rdx
  negq %rdx
  addq %r13, %rdx
  leaq 128(%rbp), %r8
  cmpq %r8, %rdx
  jb wm_run__hand
  movq %r12, %r11
  subq %r13, %r11⸩

/-- `wm_run__lam_env_l:` (8 instructions). -/
def r50 : Program := ⸨prog|
wm_run__lam_env_l:
  subq $4, %r10
  movl (%r10,%r11), %eax
  movl 4096(%r10,%r11), %ecx
  movl %eax, (%r10)
  movl %ecx, 4096(%r10)
  cmpq %rdx, %r10
  jne wm_run__lam_env_l
  jmp wm_run__lam_peel⸩

/-- `wm_run__let:` (28 instructions). -/
def r51 : Program := ⸨prog|
wm_run__let:
  movzwl 2(%r15,%rbx,4), %edx
  movq 32(%rbp), %rdi
  movq %rdi, %rax
  subq %r13, %rax
  leaq 4(%rax,%rdx,4), %rax
  movq %r13, %r10
  subq %rax, %r10
  leaq 128(%rbp), %r8
  cmpq %r8, %r10
  jb wm_run__hand
  movq 40(%rbp), %rax
  cmpq $24848, %rax
  ja wm_run__hand
  subq $1, 48(%rbp)
  jb wm_run__hand
  movl 12(%r15,%rbx,4), %ecx
  leaq -4(%r13), %r10
  cmpw $0, 2(%r15,%rcx,4)
  je wm_run__let_put
  movl %ecx, (%rbp,%rax)
  movq %r12, %rsi
  subq %rbp, %rsi
  movl %esi, 4(%rbp,%rax)
  movq $0, 8(%rbp,%rax)
  movl %eax, 4096(%r10)
  xorl %ecx, %ecx
  addq $16, %rax
  movq %rax, 40(%rbp)⸩

/-- `wm_run__let_put:` (8 instructions). -/
def r52 : Program := ⸨prog|
wm_run__let_put:
  movl %ecx, (%r10)
  testl %edx, %edx
  je wm_run__let_body
  shlq $2, %rdx
  negq %rdx
  addq %r10, %rdx
  movq %r12, %r11
  subq %r10, %r11⸩

/-- `wm_run__let_env_l:` (7 instructions). -/
def r53 : Program := ⸨prog|
wm_run__let_env_l:
  subq $4, %r10
  movl (%r10,%r11), %eax
  movl 4096(%r10,%r11), %ecx
  movl %eax, (%r10)
  movl %ecx, 4096(%r10)
  cmpq %rdx, %r10
  jne wm_run__let_env_l⸩

/-- `wm_run__let_body:` (7 instructions). -/
def r54 : Program := ⸨prog|
wm_run__let_body:
  movl 24(%r15,%rbx,4), %ebx
  movq %r13, %r12
  movq %r10, 32(%rbp)
  movq %r10, %r13
  cmpq %r12, %rdi
  je wm_run__disp
  jmp wm_run__lam_rest⸩

/-- `wm_run__proj:` (4 instructions). -/
def r55 : Program := ⸨prog|
wm_run__proj:
  cmpq $1, 104(%rbp)
  je wm_run__hand
  cmpw $0, 2(%r15,%rbx,4)
  jne wm_run__proj_open⸩

/-- `wm_run__pk:` (8 instructions). -/
def r56 : Program := ⸨prog|
wm_run__pk:
  movq $0, 56(%rbp)
  movl %ebx, %edi
  callq kr_wcore_get
  testl %eax, %eax
  jne wm_run__pk_ans
  movl 12(%r15,%rbx,4), %edx
  cmpb $5, (%r15,%rdx,4)
  jne wm_run__pk_h⸩

/-- `wm_run__pk_l:` (3 instructions). -/
def r57 : Program := ⸨prog|
wm_run__pk_l:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, (%r15,%rdx,4)
  je wm_run__pk_l⸩

/-- `wm_run__pk_h:` (7 instructions). -/
def r58 : Program := ⸨prog|
wm_run__pk_h:
  movzbl (%r15,%rdx,4), %eax
  cmpl $11, %eax
  je wm_run__pk_q
  cmpl $4, %eax
  jne wm_run__pk_old
  cmpl $0, 28(%r15,%rdx,4)
  je wm_run__pk_old⸩

/-- `wm_run__pk_q:` (29 instructions). -/
def r59 : Program := ⸨prog|
wm_run__pk_q:
  cmpq $24848, 40(%rbp)
  ja wm_run__pk_old
  cmpb $0, 1240(%r14)
  jne wm_run__pk_old
  cmpq $0, 536(%r14)
  jne wm_run__pk_old
  movl 12(%r15,%rbx,4), %edi
  movl 24(%r15,%rbx,4), %esi
  callq asks_seen_by
  testl %eax, %eax
  jne wm_run__pk_old
  subq $1, 48(%rbp)
  jb wm_run__hand
  movq 40(%rbp), %rax
  movq 104(%rbp), %rcx
  movl %ecx, (%rbp,%rax)
  movl %ebx, 4(%rbp,%rax)
  movq %r13, %rcx
  subq %rbp, %rcx
  movl %ecx, 8(%rbp,%rax)
  movq 32(%rbp), %rcx
  subq %rbp, %rcx
  movl %ecx, 12(%rbp,%rax)
  movq %rax, 104(%rbp)
  addq $16, %rax
  movq %rax, 40(%rbp)
  movq %r13, 32(%rbp)
  movl 12(%r15,%rbx,4), %ebx
  jmp wm_run__disp⸩

/-- `wm_run__pk_old:` (4 instructions). -/
def r60 : Program := ⸨prog|
wm_run__pk_old:
  movl %ebx, %edi
  xorl %esi, %esi
  movq 0(%rbp), %rdx
  callq whnf_core⸩

/-- `wm_run__pk_ans:` (6 instructions). -/
def r61 : Program := ⸨prog|
wm_run__pk_ans:
  cmpl %ebx, %eax
  je wm_run__stop
  movl %eax, %ebx
  subq $1, 48(%rbp)
  jb wm_run__hand_t
  jmp wm_run__enter⸩

/-- `wm_run__proj_open:` (2 instructions). -/
def r62 : Program := ⸨prog|
wm_run__proj_open:
  movl 12(%r15,%rbx,4), %edi
  movq %r12, %rsi⸩

/-- `wm_run__pv:` (18 instructions). -/
def r63 : Program := ⸨prog|
wm_run__pv:
  cmpb $1, (%r15,%rdi,4)
  jne wm_run__pv_end
  movq 8(%r15,%rdi,4), %rcx
  negq %rcx
  leaq -4(%rsi,%rcx,4), %r11
  movl (%r11), %edi
  testl %edi, %edi
  jne wm_run__pq
  movl 4096(%r11), %ecx
  movl 8(%rbp,%rcx), %edi
  testl %edi, %edi
  jne wm_run__pq
  cmpl $0, 12(%rbp,%rcx)
  jne wm_run__pv_lv
  movl (%rbp,%rcx), %edi
  movl 4(%rbp,%rcx), %esi
  addq %rbp, %rsi
  jmp wm_run__pv⸩

/-- `wm_run__pq:` (14 instructions). -/
def r63q : Program := ⸨prog|
wm_run__pq:
  movq $0, 56(%rbp)
  movl %edi, 96(%rbp)
  movl %edi, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  movl %eax, %ebx
  movl %eax, %edi
  callq kr_wcore_get
  testl %eax, %eax
  jne wm_run__pk_ans
  movl 96(%rbp), %edi
  movq %r12, %rsi
  jmp wm_run__pv_end⸩

/-- `wm_run__pv_lv:` (9 instructions). -/
def r64 : Program := ⸨prog|
wm_run__pv_lv:
  movq %rcx, 96(%rbp)
  movl (%rbp,%rcx), %edi
  movl 12(%rbp,%rcx), %esi
  movq $0, 56(%rbp)
  callq asks_wm_lv
  movq 96(%rbp), %rcx
  movl %eax, (%rbp,%rcx)
  movl $0, 12(%rbp,%rcx)
  jmp wm_run__proj_open⸩

/-- `wm_run__pv_end:` (4 instructions). -/
def r65 : Program := ⸨prog|
wm_run__pv_end:
  movl %edi, %edx
  xorl %ecx, %ecx
  cmpb $5, (%r15,%rdx,4)
  jne wm_run__ph⸩

/-- `wm_run__pw:` (4 instructions). -/
def r66 : Program := ⸨prog|
wm_run__pw:
  movl 4(%r15,%rdx,4), %edx
  addq $1, %rcx
  cmpb $5, (%r15,%rdx,4)
  je wm_run__pw⸩

/-- `wm_run__ph:` (38 instructions). -/
def r67 : Program := ⸨prog|
wm_run__ph:
  cmpb $4, (%r15,%rdx,4)
  jne wm_run__pn
  movl 8(%r15,%rdx,4), %eax
  movl 16(%r15,%rax,4), %r10d
  testl %r10d, %r10d
  je wm_run__pn
  movq 1248(%r14), %r8
  leaq (%r8,%r10,8), %r9
  cmpb $5, (%r9)
  jne wm_run__pn
  movl 8(%r15,%rbx,4), %r10d
  movl 16(%r15,%r10,4), %r10d
  testl %r10d, %r10d
  je wm_run__pn
  leaq (%r8,%r10,8), %r10
  cmpb $4, (%r10)
  jne wm_run__pn
  movl 12(%r10), %r11d
  movl (%r8,%r11,8), %r11d
  movl 12(%r15,%rdx,4), %edx
  cmpq %r11, 8(%r15,%rdx,4)
  jne wm_run__pn
  movl 40(%r10), %r10d
  testl %r10d, %r10d
  je wm_run__pn
  leaq (%r8,%r10,8), %r10
  cmpl 0(%r10), %eax
  jne wm_run__pn
  movl 4(%r10), %eax
  movl 8(%r10), %edx
  addq %rax, %rdx
  cmpq %rdx, %rcx
  jne wm_run__pn
  movq 24(%r15,%rbx,4), %rdx
  subq %rdx, %rax
  jbe wm_run__pn
  movl 16(%r9), %edx
  movq %rcx, %r8⸩

/-- `wm_run__pt:` (8 instructions). -/
def r68 : Program := ⸨prog|
wm_run__pt:
  cmpb $7, (%r15,%rdx,4)
  jne wm_run__pn
  movl 8(%r15,%rdx,4), %edx
  subq $1, %r8
  jne wm_run__pt
  subq $1, 48(%rbp)
  jae wm_run__pa
  jmp wm_run__hand⸩

/-- `wm_run__pa_l:` (1 instructions). -/
def r69 : Program := ⸨prog|
wm_run__pa_l:
  movl 4(%r15,%rdi,4), %edi⸩

/-- `wm_run__pa:` (5 instructions). -/
def r70 : Program := ⸨prog|
wm_run__pa:
  subq $1, %rax
  jne wm_run__pa_l
  movl 8(%r15,%rdi,4), %ebx
  movq %rsi, %r12
  jmp wm_run__disp⸩

/-- `wm_run__pn:` (5 instructions). -/
def r71 : Program := ⸨prog|
wm_run__pn:
  movl %ebx, %edi
  movq %r12, %rsi
  callq wm_inst
  movl %eax, %ebx
  jmp wm_run__pk⸩

/-- `wm_run__ctor:` (7 instructions). -/
def r72 : Program := ⸨prog|
wm_run__ctor:
  movq 104(%rbp), %rsi
  testq %rsi, %rsi
  je wm_run__ctor_w
  movl 4(%rbp,%rsi), %esi
  movl 8(%r15,%rsi,4), %eax
  movq 24(%r15,%rsi,4), %rsi
  jmp wm_run__ctor_g⸩

/-- `wm_run__ctor_w:` (2 instructions). -/
def r73 : Program := ⸨prog|
wm_run__ctor_w:
  movl 16(%rbp), %eax
  movq 24(%rbp), %rsi⸩

/-- `wm_run__ctor_g:` (29 instructions). -/
def r74 : Program := ⸨prog|
wm_run__ctor_g:
  movl 16(%r15,%rax,4), %eax
  testl %eax, %eax
  je wm_run__stop
  leaq (%r8,%rax,8), %r10
  cmpb $4, (%r10)
  jne wm_run__stop
  movl 40(%r10), %eax
  testl %eax, %eax
  je wm_run__stop
  leaq (%r8,%rax,8), %r11
  cmpl 0(%r11), %edx
  jne wm_run__stop
  movl 4(%r11), %eax
  cmpq %rax, %rsi
  jae wm_run__stop
  movl 8(%r11), %edi
  addq %rdi, %rax
  addq %rdi, %rsi
  shlq $2, %rax
  cmpq %rax, %rcx
  jne wm_run__stop
  movl 12(%r15,%rbx,4), %eax
  movl 12(%r10), %edi
  movl (%r8,%rdi,8), %edi
  cmpq %rdi, 8(%r15,%rax,4)
  jne wm_run__stop
  movl 16(%r9), %edx
  testq %rcx, %rcx
  je wm_run__ctor_ok⸩

/-- `wm_run__ctor_ty:` (5 instructions). -/
def r75 : Program := ⸨prog|
wm_run__ctor_ty:
  cmpb $7, (%r15,%rdx,4)
  jne wm_run__stop
  movl 8(%r15,%rdx,4), %edx
  subq $4, %rcx
  jne wm_run__ctor_ty⸩

/-- `wm_run__ctor_ok:` (22 instructions). -/
def r76 : Program := ⸨prog|
wm_run__ctor_ok:
  leaq (%r13,%rsi,4), %rdi
  movq 104(%rbp), %rax
  testq %rax, %rax
  je wm_run__ctor_ans
  movl (%rdi), %ebx
  testl %ebx, %ebx
  jne wm_run__fr_built
  movl 4096(%rdi), %ecx
  movl 8(%rbp,%rcx), %ebx
  testl %ebx, %ebx
  jne wm_run__fr_built
  movl (%rbp,%rcx), %edx
  cmpb $6, (%r15,%rdx,4)
  je wm_run__fr_big
  cmpb $5, (%r15,%rdx,4)
  jne wm_run__fr_full
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, (%r15,%rdx,4)
  jne wm_run__fr_full
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, (%r15,%rdx,4)
  jne wm_run__fr_full⸩

/-- `wm_run__fr_big:` (17 instructions). -/
def r77 : Program := ⸨prog|
wm_run__fr_big:
  movl 8(%rbp,%rax), %r8d
  movl 12(%rbp,%rax), %r9d
  movq 32(%rbp), %r13
  leaq 128(%r9), %r10
  subq %r8, %r10
  addq %rbp, %r10
  cmpq %r10, %r13
  jb wm_run__fr_full
  movl (%rbp,%rax), %edx
  movq %rdx, 104(%rbp)
  movl (%rbp,%rcx), %ebx
  movl 4(%rbp,%rcx), %r12d
  addq %rbp, %r12
  movl 12(%rbp,%rcx), %eax
  movq %rax, 64(%rbp)
  cmpq %r8, %r9
  je wm_run__fr_go⸩

/-- `wm_run__fr_l:` (8 instructions). -/
def r78 : Program := ⸨prog|
wm_run__fr_l:
  subq $4, %r9
  subq $4, %r13
  movl (%rbp,%r9), %eax
  movl 4096(%rbp,%r9), %ecx
  movl %eax, (%r13)
  movl %ecx, 4096(%r13)
  cmpq %r8, %r9
  jne wm_run__fr_l⸩

/-- `wm_run__fr_go:` (3 instructions). -/
def r79 : Program := ⸨prog|
wm_run__fr_go:
  cmpq $0, 64(%rbp)
  jne wm_run__ldisp
  jmp wm_run__disp⸩

/-- `wm_run__fr_full:` (3 instructions). -/
def r80 : Program := ⸨prog|
wm_run__fr_full:
  callq wm_force
  movl %eax, %ebx
  movq 104(%rbp), %rax⸩

/-- `wm_run__fr_built:` (20 instructions). -/
def r81 : Program := ⸨prog|
wm_run__fr_built:
  movl (%rbp,%rax), %edx
  movq %rdx, 104(%rbp)
  movl 8(%rbp,%rax), %r13d
  addq %rbp, %r13
  movl 12(%rbp,%rax), %ecx
  addq %rbp, %rcx
  movq %rcx, 32(%rbp)
  movq %rax, 40(%rbp)
  movq $0, 56(%rbp)
  movl 4(%rbp,%rax), %r12d
  movl %ebx, %edi
  xorl %esi, %esi
  movq 0(%rbp), %rdx
  callq whnf_core
  movl %eax, %ebx
  movl %r12d, %edi
  movl %eax, %esi
  callq kr_wcore_put
  leaq 4224(%rbp), %r12
  jmp wm_run__enter⸩

/-- `wm_run__fr_stop:` (14 instructions). -/
def r82 : Program := ⸨prog|
wm_run__fr_stop:
  movq 104(%rbp), %rax
  movl 4(%rbp,%rax), %eax
  movl 12(%r15,%rax,4), %edi
  movl $0, %esi
  movl %ebx, %edx
  callq kr_x_put
  movq 104(%rbp), %rax
  movl 4(%rbp,%rax), %eax
  movl 8(%r15,%rax,4), %edi
  movq 24(%r15,%rax,4), %rsi
  movl %ebx, %edx
  movq 0(%rbp), %rcx
  callq reduce_proj
  jmp wm_run__fr_res⸩

/-- `wm_run__fr_hand:` (3 instructions). -/
def r83 : Program := ⸨prog|
wm_run__fr_hand:
  cmpq $4096, 48(%rbp)
  jbe wm_run__fr_h
  movq $0, 48(%rbp)⸩

/-- `wm_run__fr_h:` (7 instructions). -/
def r84 : Program := ⸨prog|
wm_run__fr_h:
  movq 104(%rbp), %rax
  movl 4(%rbp,%rax), %eax
  movl 12(%r15,%rax,4), %edi
  movl 8(%r15,%rax,4), %esi
  movq 24(%r15,%rax,4), %rdx
  movq 0(%rbp), %rcx
  callq wm_proj⸩

/-- `wm_run__fr_res:` (15 instructions). -/
def r85 : Program := ⸨prog|
wm_run__fr_res:
  movq 104(%rbp), %rcx
  movl 4(%rbp,%rcx), %ebx
  movl (%rbp,%rcx), %edx
  movq %rdx, 104(%rbp)
  movl 8(%rbp,%rcx), %r13d
  addq %rbp, %r13
  movl 12(%rbp,%rcx), %edx
  addq %rbp, %rdx
  movq %rdx, 32(%rbp)
  movq %rcx, 40(%rbp)
  movq $0, 56(%rbp)
  testq %rax, %rax
  je wm_run__fr_none
  movl %eax, %ebx
  jmp wm_run__enter⸩

/-- `wm_run__fr_none:` (4 instructions). -/
def r86 : Program := ⸨prog|
wm_run__fr_none:
  movl %ebx, %edi
  movl %ebx, %esi
  callq kr_wcore_put
  jmp wm_run__stop⸩

/-- `wm_run__ctor_ans:` (4 instructions). -/
def r87 : Program := ⸨prog|
wm_run__ctor_ans:
  callq wm_force
  movl %eax, %eax
  movl $1, %edx
  jmp wm_run__ret⸩

/-- `wm_run__ldisp:` (10 instructions). -/
def r88 : Program := ⸨prog|
wm_run__ldisp:
  movzbl (%r15,%rbx,4), %eax
  cmpl $5, %eax
  je wm_run__lapp
  cmpl $6, %eax
  je wm_run__llam
  cmpl $1, %eax
  je wm_run__bvar
  cmpl $8, %eax
  je wm_run__llet
  jmp wm_run__lconv⸩

/-- `wm_run__lconv_0:` (1 instructions). -/
def r89 : Program := ⸨prog|
wm_run__lconv_0:
  movq $0, 48(%rbp)⸩

/-- `wm_run__lconv:` (6 instructions). -/
def r90 : Program := ⸨prog|
wm_run__lconv:
  movl %ebx, %edi
  movl 64(%rbp), %esi
  movq $0, 56(%rbp)
  callq asks_wm_lv
  movl %eax, %ebx
  jmp wm_run__disp⸩

/-- `wm_run__lapp:` (1 instructions). -/
def r91 : Program := ⸨prog|
wm_run__lapp:
  leaq 128(%rbp), %r8⸩

/-- `wm_run__lapp_l:` (10 instructions). -/
def r92 : Program := ⸨prog|
wm_run__lapp_l:
  cmpq %r8, %r13
  jbe wm_run__lconv
  movl 8(%r15,%rbx,4), %ecx
  movl 64(%rbp), %r9d
  testl $512, (%r15,%rcx,4)
  jne wm_run__lapp_rec
  cmpw $0, 2(%r15,%rcx,4)
  jne wm_run__lapp_open
  subq $4, %r13
  movl %ecx, (%r13)⸩

/-- `wm_run__lapp_n:` (4 instructions). -/
def r93 : Program := ⸨prog|
wm_run__lapp_n:
  movl 4(%r15,%rbx,4), %ebx
  cmpb $5, (%r15,%rbx,4)
  je wm_run__lapp_l
  jmp wm_run__ldisp⸩

/-- `wm_run__lapp_open:` (9 instructions). -/
def r94 : Program := ⸨prog|
wm_run__lapp_open:
  cmpb $1, (%r15,%rcx,4)
  jne wm_run__lapp_o
  movslq 4(%r15,%rcx,4), %rdx
  movl -4(%r12,%rdx,4), %eax
  movl 4092(%r12,%rdx,4), %ecx
  subq $4, %r13
  movl %eax, (%r13)
  movl %ecx, 4096(%r13)
  jmp wm_run__lapp_n⸩

/-- `wm_run__lapp_o:` (1 instructions). -/
def r95 : Program := ⸨prog|
wm_run__lapp_o:
  xorl %r9d, %r9d⸩

/-- `wm_run__lapp_rec:` (15 instructions). -/
def r96 : Program := ⸨prog|
wm_run__lapp_rec:
  movq 40(%rbp), %rax
  cmpq $24848, %rax
  ja wm_run__lconv
  movl %ecx, (%rbp,%rax)
  movq %r12, %rdx
  subq %rbp, %rdx
  movl %edx, 4(%rbp,%rax)
  movl $0, 8(%rbp,%rax)
  movl %r9d, 12(%rbp,%rax)
  subq $4, %r13
  movl $0, (%r13)
  movl %eax, 4096(%r13)
  addq $16, %rax
  movq %rax, 40(%rbp)
  jmp wm_run__lapp_n⸩

/-- `wm_run__llam:` (9 instructions). -/
def r97 : Program := ⸨prog|
wm_run__llam:
  movq 32(%rbp), %rdi
  cmpq %rdi, %r13
  je wm_run__lconv
  subq $1, 48(%rbp)
  jb wm_run__lconv_0
  movq %r13, %r10
  movzwl 2(%r15,%rbx,4), %edx
  testl %edx, %edx
  jne wm_run__llam_env⸩

/-- `wm_run__llam_peel:` (1 instructions). -/
def r98 : Program := ⸨prog|
wm_run__llam_peel:
  movq %r13, %r12⸩

/-- `wm_run__llam_l:` (14 instructions). -/
def r99 : Program := ⸨prog|
wm_run__llam_l:
  movl 8(%r15,%rbx,4), %ebx
  addq $4, %r12
  cmpq %rdi, %r12
  je wm_run__llam_all
  cmpb $6, (%r15,%rbx,4)
  je wm_run__llam_l
  movq %r12, %rax
  subq %rdi, %rax
  addq %r10, %rax
  leaq 128(%rbp), %r8
  cmpq %r8, %rax
  jb wm_run__llam_full
  movq %r10, 32(%rbp)
  movq %r10, %r13⸩

/-- `wm_run__llam_rest:` (9 instructions). -/
def r100 : Program := ⸨prog|
wm_run__llam_rest:
  subq $4, %rdi
  subq $4, %r13
  movl (%rdi), %eax
  movl 4096(%rdi), %ecx
  movl %eax, (%r13)
  movl %ecx, 4096(%r13)
  cmpq %r12, %rdi
  jne wm_run__llam_rest
  jmp wm_run__ldisp⸩

/-- `wm_run__llam_all:` (3 instructions). -/
def r101 : Program := ⸨prog|
wm_run__llam_all:
  movq %r10, %r13
  movq %r10, 32(%rbp)
  jmp wm_run__ldisp⸩

/-- `wm_run__llam_full:` (7 instructions). -/
def r102 : Program := ⸨prog|
wm_run__llam_full:
  movq %r12, %r13
  movl %ebx, %edi
  movl 64(%rbp), %esi
  movq $0, 56(%rbp)
  callq asks_wm_lv
  movl %eax, %ebx
  jmp wm_run__hand⸩

/-- `wm_run__llam_env:` (8 instructions). -/
def r103 : Program := ⸨prog|
wm_run__llam_env:
  shlq $2, %rdx
  negq %rdx
  addq %r13, %rdx
  leaq 128(%rbp), %r8
  cmpq %r8, %rdx
  jb wm_run__lconv
  movq %r12, %r11
  subq %r13, %r11⸩

/-- `wm_run__llam_env_l:` (8 instructions). -/
def r104 : Program := ⸨prog|
wm_run__llam_env_l:
  subq $4, %r10
  movl (%r10,%r11), %eax
  movl 4096(%r10,%r11), %ecx
  movl %eax, (%r10)
  movl %ecx, 4096(%r10)
  cmpq %rdx, %r10
  jne wm_run__llam_env_l
  jmp wm_run__llam_peel⸩

/-- `wm_run__llet:` (23 instructions). -/
def r105 : Program := ⸨prog|
wm_run__llet:
  movzwl 2(%r15,%rbx,4), %edx
  movq 32(%rbp), %rdi
  movq %rdi, %rax
  subq %r13, %rax
  leaq 4(%rax,%rdx,4), %rax
  movq %r13, %r10
  subq %rax, %r10
  leaq 128(%rbp), %r8
  cmpq %r8, %r10
  jb wm_run__lconv
  movq 40(%rbp), %rax
  cmpq $24848, %rax
  ja wm_run__lconv
  subq $1, 48(%rbp)
  jb wm_run__lconv_0
  movl 12(%r15,%rbx,4), %ecx
  leaq -4(%r13), %r10
  movl 64(%rbp), %r9d
  testl $512, (%r15,%rcx,4)
  jne wm_run__llet_rec
  xorl %r9d, %r9d
  cmpw $0, 2(%r15,%rcx,4)
  je wm_run__llet_put⸩

/-- `wm_run__llet_rec:` (10 instructions). -/
def r106 : Program := ⸨prog|
wm_run__llet_rec:
  movl %ecx, (%rbp,%rax)
  movq %r12, %rsi
  subq %rbp, %rsi
  movl %esi, 4(%rbp,%rax)
  movl $0, 8(%rbp,%rax)
  movl %r9d, 12(%rbp,%rax)
  movl %eax, 4096(%r10)
  xorl %ecx, %ecx
  addq $16, %rax
  movq %rax, 40(%rbp)⸩

/-- `wm_run__llet_put:` (8 instructions). -/
def r107 : Program := ⸨prog|
wm_run__llet_put:
  movl %ecx, (%r10)
  testl %edx, %edx
  je wm_run__llet_body
  shlq $2, %rdx
  negq %rdx
  addq %r10, %rdx
  movq %r12, %r11
  subq %r10, %r11⸩

/-- `wm_run__llet_env_l:` (7 instructions). -/
def r108 : Program := ⸨prog|
wm_run__llet_env_l:
  subq $4, %r10
  movl (%r10,%r11), %eax
  movl 4096(%r10,%r11), %ecx
  movl %eax, (%r10)
  movl %ecx, 4096(%r10)
  cmpq %rdx, %r10
  jne wm_run__llet_env_l⸩

/-- `wm_run__llet_body:` (7 instructions). -/
def r109 : Program := ⸨prog|
wm_run__llet_body:
  movl 24(%r15,%rbx,4), %ebx
  movq %r13, %r12
  movq %r10, 32(%rbp)
  movq %r10, %r13
  cmpq %r12, %rdi
  je wm_run__ldisp
  jmp wm_run__llam_rest⸩

/-- `wm_run__stop:` (5 instructions). -/
def r110 : Program := ⸨prog|
wm_run__stop:
  movl %ebx, %edi
  movq %r12, %rsi
  callq wm_inst
  movl %eax, %ebx
  jmp wm_run__stop_t⸩

/-- `wm_run__stop_l:` (7 instructions). -/
def r111 : Program := ⸨prog|
wm_run__stop_l:
  movq %r13, %rdi
  callq wm_force
  movl %ebx, %edi
  movl %eax, %esi
  callq st_mk_app
  movl %eax, %ebx
  addq $4, %r13⸩

/-- `wm_run__stop_t:` (4 instructions). -/
def r112 : Program := ⸨prog|
wm_run__stop_t:
  cmpq 32(%rbp), %r13
  jne wm_run__stop_l
  cmpq $1, 104(%rbp)
  ja wm_run__fr_stop⸩

/-- `wm_run__answer:` (2 instructions). -/
def r113 : Program := ⸨prog|
wm_run__answer:
  movl %ebx, %eax
  xorl %edx, %edx⸩

/-- `wm_run__ret:` (7 instructions). -/
def r114 : Program := ⸨prog|
wm_run__ret:
  movq %rbp, 680(%r14)
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `wm_run__core_end:` (10 instructions). -/
def r115 : Program := ⸨prog|
wm_run__core_end:
  movq 0(%rbp), %rdx
  movq %rbp, 680(%r14)
  movl %ebx, %edi
  movl $1, %esi
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp whnf_core⸩

/-- `wm_run__hand:` (5 instructions). -/
def r116 : Program := ⸨prog|
wm_run__hand:
  movl %ebx, %edi
  movq %r12, %rsi
  callq wm_inst
  movl %eax, %ebx
  jmp wm_run__hand_t⸩

/-- `wm_run__hand_l:` (7 instructions). -/
def r117 : Program := ⸨prog|
wm_run__hand_l:
  movq %r13, %rdi
  callq wm_force
  movl %ebx, %edi
  movl %eax, %esi
  callq st_mk_app
  movl %eax, %ebx
  addq $4, %r13⸩

/-- `wm_run__hand_t:` (5 instructions). -/
def r118 : Program := ⸨prog|
wm_run__hand_t:
  cmpq 32(%rbp), %r13
  jne wm_run__hand_l
  cmpq $1, 104(%rbp)
  je wm_run__core_end
  ja wm_run__fr_hand⸩

/-- `wm_run__old:` (21 instructions). -/
def r119 : Program := ⸨prog|
wm_run__old:
  leaq 136(%rbp), %rax
  movq %rax, 680(%r14)
  subq $2, 64(%r14)
  jb cl_exhausted
  movl %ebx, %edi
  xorl %esi, %esi
  movq 0(%rbp), %rdx
  callq whnf_core
  movl %eax, %ebx
  movl %eax, %edi
  movq 0(%rbp), %rsi
  callq reduce_nat
  testq %rax, %rax
  je wm_run__old_u
  movl %eax, %ebx
  movzbl (%r15,%rbx,4), %ecx
  cmpl $9, %ecx
  je wm_run__answer
  cmpl $10, %ecx
  je wm_run__answer
  jmp wm_run__again⸩

/-- `wm_run__old_u:` (6 instructions). -/
def r120 : Program := ⸨prog|
wm_run__old_u:
  movl %ebx, %edi
  callq asks_unfold
  testq %rax, %rax
  je wm_run__answer
  movl %eax, %ebx
  jmp wm_run__again⸩

/-- `wm_run__again:` (6 instructions). -/
def r121 : Program := ⸨prog|
wm_run__again:
  movq $0, 120(%rbp)
  cmpw $0, 2(%r15,%rbx,4)
  jne wm_run__old
  leaq 24880(%rbp), %rax
  movq %rax, 680(%r14)
  jmp wm_run__round⸩

/-- `wm_run__noroom:` (8 instructions). -/
def r122 : Program := ⸨prog|
wm_run__noroom:
  xorl %eax, %eax
  xorl %edx, %edx
  retq
  xorl %eax, %eax
  xorl %eax, %eax
  xorl %eax, %eax
  xorl %eax, %eax
  retq⸩

/-- `wm_core:` (34 instructions). -/
def c0 : Program := ⸨prog|
wm_core:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  cmpq $512, %rcx
  ja wm_run__noroom
  cmpw $65535, 2(%r15,%rdi,4)
  je wm_run__noroom
  movq 680(%r14), %r9
  leaq 24880(%r9), %rax
  cmpq 688(%r14), %rax
  ja wm_run__noroom
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %r9, %rbp
  movq %rax, 680(%r14)
  subq $262144, 64(%r14)
  jb cl_exhausted
  movq %r8, 0(%rbp)
  movq $0, 8(%rbp)
  movq $1, 104(%rbp)
  movq $0, 56(%rbp)
  movq $0, 112(%rbp)
  movq %r10, 120(%rbp)
  movq %r11, 64(%rbp)
  movq $8320, 40(%rbp)
  movq $4096, 48(%rbp)
  movl %edi, %ebx
  leaq 4224(%rbp), %r12
  movq %r12, %r13
  leaq (%rsi,%rdx,4), %r10
  leaq (%rsi,%rcx,4), %r11
  movq %r10, %rcx⸩

/-- `wm_core__env:` (9 instructions). -/
def c1 : Program := ⸨prog|
wm_core__env:
  subq $4, %rcx
  subq $4, %r13
  movl (%rcx), %eax
  movl %eax, (%r13)
  cmpq %rsi, %rcx
  jne wm_core__env
  movq %r13, 32(%rbp)
  cmpq %r10, %r11
  je wm_core__go⸩

/-- `wm_core__st:` (6 instructions). -/
def c2 : Program := ⸨prog|
wm_core__st:
  subq $4, %r11
  subq $4, %r13
  movl (%r11), %eax
  movl %eax, (%r13)
  cmpq %r10, %r11
  jne wm_core__st⸩

/-- `wm_core__go:` (3 instructions). -/
def c3 : Program := ⸨prog|
wm_core__go:
  cmpq $0, 64(%rbp)
  jne wm_run__ldisp
  jmp wm_run__disp⸩

/-- `wm_proj:` (24 instructions). -/
def p0 : Program := ⸨prog|
wm_proj:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movq %rdx, %r12
  movq %rcx, %r13
  movl $0, %esi
  callq kr_x_get
  testl %eax, %eax
  jne wm_proj__field
  cmpw $0, 2(%r15,%rbx,4)
  jne wm_proj__whnf
  movzbl (%r15,%rbx,4), %eax
  cmpl $4, %eax
  je wm_proj__seen
  cmpl $5, %eax
  je wm_proj__seen
  cmpl $11, %eax
  jne wm_proj__whnf⸩

/-- `wm_proj__seen:` (3 instructions). -/
def p1 : Program := ⸨prog|
wm_proj__seen:
  movl %ebx, %edx
  cmpb $5, (%r15,%rdx,4)
  jne wm_proj__lv_h⸩

/-- `wm_proj__lv_l:` (3 instructions). -/
def p2 : Program := ⸨prog|
wm_proj__lv_l:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, (%r15,%rdx,4)
  je wm_proj__lv_l⸩

/-- `wm_proj__lv_h:` (11 instructions). -/
def p3 : Program := ⸨prog|
wm_proj__lv_h:
  cmpb $4, (%r15,%rdx,4)
  jne wm_proj__run
  cmpl $0, 28(%r15,%rdx,4)
  jne wm_proj__run
  movl %ebx, %edi
  movq %rbp, %rsi
  movq %r12, %rdx
  movq %r13, %rcx
  callq proj_lazy
  testq %rax, %rax
  jne wm_proj__ret⸩

/-- `wm_proj__run:` (22 instructions). -/
def p4 : Program := ⸨prog|
wm_proj__run:
  movl %ebx, %edi
  movl %r12d, %esi
  callq asks_seen_by
  cmpl $1, %eax
  ja wm_proj__whnf
  movl %ebx, %edi
  movq %r13, %rsi
  movl $1, %edx
  movq %rbp, %rcx
  movq %r12, %r8
  callq wm_run
  testl %eax, %eax
  je wm_proj__whnf
  testl %edx, %edx
  jne wm_proj__ret
  movl %eax, 0(%rsp)
  movl %ebx, %edi
  movl $0, %esi
  movl %eax, %edx
  callq kr_x_put
  movl 0(%rsp), %eax
  jmp wm_proj__field⸩

/-- `wm_proj__whnf:` (3 instructions). -/
def p5 : Program := ⸨prog|
wm_proj__whnf:
  movl %ebx, %edi
  movq %r13, %rsi
  callq whnf⸩

/-- `wm_proj__field:` (5 instructions). -/
def p6 : Program := ⸨prog|
wm_proj__field:
  movl %eax, %edx
  movq %rbp, %rdi
  movq %r12, %rsi
  movq %r13, %rcx
  callq reduce_proj⸩

/-- `wm_proj__ret:` (6 instructions). -/
def p7 : Program := ⸨prog|
wm_proj__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `wm_force`: 5 blocks, 36 instructions. -/
def code_wm_force : Program :=
  fo0 ++ fo1 ++ fo2 ++ fo3 ++ fo4

/-- `wm_lv`: 1 blocks, 11 instructions. -/
def code_wm_lv : Program :=
  lv0

/-- `wm_inst`: 7 blocks, 64 instructions. -/
def code_wm_inst : Program :=
  ins0 ++ ins1 ++ ins2 ++ ins3 ++ ins4 ++ ins5 ++ ins6 ++ ins6F

/-- `wm_inst_l`: 4 blocks, 29 instructions. -/
def code_wm_inst_l : Program :=
  il0 ++ il1 ++ il2 ++ il3

/-- `wm_run`: 134 blocks, 1181 instructions; the blocks of the states met before are `Ask.code`. -/
def code_wm_run : Program :=
  r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10 ++ r11 ++ r12 ++ r13 ++ r14 ++ r14a ++ Ask.code ++ r15 ++ r16 ++ r17 ++
  r18 ++ r19 ++ r20 ++ r21 ++ r22 ++ r23 ++ r24 ++ r25 ++ r26 ++ r27 ++ r28 ++ r28y ++ r29 ++ r30 ++ r31 ++ r32 ++ r33 ++ r34 ++
  r35 ++ r36 ++ r36a ++ r36b ++ r36c ++ r36d ++ r36e ++ r36es ++ r36ev ++ r36e0 ++ r36f ++ r36g ++ r36h ++ r36i ++ r36j ++ r36k ++ r36l ++ r37 ++ r38 ++ r39 ++ r40 ++ r41 ++ r42 ++ r43 ++ r44 ++ r45 ++ r46 ++ r47 ++ r48 ++ r49 ++ r50 ++ r51 ++
  r52 ++ r53 ++ r54 ++ r55 ++ r56 ++ r57 ++ r58 ++ r59 ++ r60 ++ r61 ++ r62 ++ r63 ++ r63q ++ r64 ++ r65 ++ r66 ++ r67 ++ r68 ++
  r69 ++ r70 ++ r71 ++ r72 ++ r73 ++ r74 ++ r75 ++ r76 ++ r77 ++ r78 ++ r79 ++ r80 ++ r81 ++ r82 ++ r83 ++ r84 ++ r85 ++
  r86 ++ r87 ++ r88 ++ r89 ++ r90 ++ r91 ++ r92 ++ r93 ++ r94 ++ r95 ++ r96 ++ r97 ++ r98 ++ r99 ++ r100 ++ r101 ++ r102 ++
  r103 ++ r104 ++ r105 ++ r106 ++ r107 ++ r108 ++ r109 ++ r110 ++ r111 ++ r112 ++ r113 ++ r114 ++ r115 ++ r116 ++ r117 ++
  r118 ++ r119 ++ r120 ++ r121 ++ r122

/-- `wm_core`: 4 blocks, 52 instructions. -/
def code_wm_core : Program :=
  c0 ++ c1 ++ c2 ++ c3

/-- `wm_proj`: 8 blocks, 77 instructions. -/
def code_wm_proj : Program :=
  p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7

/-- The whole file: the seven routines in its order. -/
def code : Program := code_wm_force ++ (code_wm_lv ++ (code_wm_inst ++ (code_wm_inst_l ++ (code_wm_run ++ (code_wm_core ++ (code_wm_proj))))))

end ConLecheX86.F2.Prove.Head.WmCode
