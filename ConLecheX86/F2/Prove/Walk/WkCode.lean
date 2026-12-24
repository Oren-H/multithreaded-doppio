import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.WkCode

def on : Program := ⸨prog|
wk_over_n:
  movl 3640(%r14), %esi
  cmpq 3944(%r14), %rsi
  je wk_over_n__look
  movq 3936(%r14), %rsi
  testq %rsi, %rsi
  jne wk_over_n__on
  movq 72(%r14), %rsi⸩

def on1 : Program := ⸨prog|
wk_over_n__on:
  cmpq 72(%r14), %rsi
  ja wk_over_n__look
  cmpq 96(%r14), %rsp
  jb wk_over_n__look
  addq $48, %rsi
  movq %rsi, 3936(%r14)
  jmp inst_rev_go_n__miss⸩

def on2 : Program := ⸨prog|
wk_over_n__look:
  callq wk_look
  testl %eax, %eax
  je wk_over_n__none
  retq⸩

def on3 : Program := ⸨prog|
wk_over_n__none:
  movq 72(%r14), %rax
  shrq $4, %rax
  addq $4194303, %rax
  cmpl %eax, 3908(%r14)
  jae wk_back
  jmp inst_rev_go_n__miss⸩

def code_wk_over_n : Program :=
  on ++ on1 ++ (on2 ++ on3)

def ob : Program := ⸨prog|
wk_over_b:
  movl 3640(%r14), %esi
  cmpq 3944(%r14), %rsi
  je wk_over_b__look
  movq 3936(%r14), %rsi
  testq %rsi, %rsi
  jne wk_over_b__on
  movq 72(%r14), %rsi⸩

def ob1 : Program := ⸨prog|
wk_over_b__on:
  cmpq 72(%r14), %rsi
  ja wk_over_b__look
  cmpq 96(%r14), %rsp
  jb wk_over_b__look
  addq $48, %rsi
  movq %rsi, 3936(%r14)
  jmp inst_rev_go_b__miss⸩

def ob2 : Program := ⸨prog|
wk_over_b__look:
  callq wk_look
  testl %eax, %eax
  je wk_over_b__none
  retq⸩

def ob3 : Program := ⸨prog|
wk_over_b__none:
  movq 72(%r14), %rax
  shrq $4, %rax
  addq $4194303, %rax
  cmpl %eax, 3908(%r14)
  jae wk_back
  jmp inst_rev_go_b__miss⸩

def code_wk_over_b : Program :=
  ob ++ ob1 ++ (ob2 ++ ob3)

def ol : Program := ⸨prog|
wk_over_l:
  movl 3640(%r14), %esi
  cmpq 3944(%r14), %rsi
  je wk_over_l__look
  movq 3936(%r14), %rsi
  testq %rsi, %rsi
  jne wk_over_l__on
  movq 72(%r14), %rsi⸩

def ol1 : Program := ⸨prog|
wk_over_l__on:
  cmpq 72(%r14), %rsi
  ja wk_over_l__look
  cmpq 96(%r14), %rsp
  jb wk_over_l__look
  addq $48, %rsi
  movq %rsi, 3936(%r14)
  jmp inst_lr_go__miss⸩

def ol2 : Program := ⸨prog|
wk_over_l__look:
  callq wk_look
  testl %eax, %eax
  je wk_over_l__none
  retq⸩

def ol3 : Program := ⸨prog|
wk_over_l__none:
  movq 72(%r14), %rax
  shrq $4, %rax
  addq $4194303, %rax
  cmpl %eax, 3908(%r14)
  jae wk_back
  jmp inst_lr_go__miss⸩

def code_wk_over_l : Program :=
  ol ++ ol1 ++ (ol2 ++ ol3)

def om : Program := ⸨prog|
wk_over_m:
  movl 3640(%r14), %esi
  cmpq 3944(%r14), %rsi
  je wk_over_m__look
  movq 3936(%r14), %rsi
  testq %rsi, %rsi
  jne wk_over_m__on
  movq 72(%r14), %rsi⸩

def om1 : Program := ⸨prog|
wk_over_m__on:
  cmpq 72(%r14), %rsi
  ja wk_over_m__look
  cmpq 96(%r14), %rsp
  jb wk_over_m__look
  addq $48, %rsi
  movq %rsi, 3936(%r14)
  jmp inst_lr_go_b__miss⸩

def om2 : Program := ⸨prog|
wk_over_m__look:
  callq wk_look
  testl %eax, %eax
  je wk_over_m__none
  retq⸩

def om3 : Program := ⸨prog|
wk_over_m__none:
  movq 72(%r14), %rax
  shrq $4, %rax
  addq $4194303, %rax
  cmpl %eax, 3908(%r14)
  jae wk_back
  jmp inst_lr_go_b__miss⸩

def code_wk_over_m : Program :=
  om ++ om1 ++ (om2 ++ om3)

def lk0 : Program := ⸨prog|
wk_look:
  movabsq $-2960836687050146413, %r8
  imulq %rdx, %r8
  movl 3900(%r14), %r10d
  movl 3640(%r14), %esi
  movq %rsi, 3944(%r14)
  cmpl 3896(%r14), %esi
  je wk_look__tree
  movq %r8, %r9
  shrq $46, %r9
  andl $262128, %r9d
  movl $64, %eax⸩

def lk1 : Program := ⸨prog|
wk_look__first:
  cmpl %r10d, 58265740(%r14,%r9)
  jne wk_look__first_take
  cmpq %rdx, 58265728(%r14,%r9)
  je wk_look__first_found
  movl 58265732(%r14,%r9), %r11d
  addl $65535, %r11d
  subl %esi, %r11d
  shrl $16, %r11d
  jne wk_look__first_take
  addl $16, %r9d
  andl $262128, %r9d
  subl $1, %eax
  jne wk_look__first
  movl %esi, 3896(%r14)
  addl $1, 3904(%r14)⸩

def lk2 : Program := ⸨prog|
wk_look__tree:
  pushq %rcx
  pushq %rdi
  movabsq $7248805888, %r11
  addq %r14, %r11
  movq %r8, %rdi
  shrq $48, %rdi
  leaq -134744064(%r11,%rdi,8), %rdi
  movl $46, %ecx
  movl 3904(%r14), %esi
  cmpl %esi, 4(%rdi)
  je wk_look__at
  movl $0, (%rdi)
  movl %esi, 4(%rdi)⸩

def lk3 : Program := ⸨prog|
wk_look__at:
  movl (%rdi), %eax
  andl $8388607, %eax
  je wk_look__new
  shlq $4, %rax
  cmpq %rdx, (%r11,%rax)
  jne wk_look__down
  cmpl %r10d, 12(%r11,%rax)
  je wk_look__found⸩

def lk4 : Program := ⸨prog|
wk_look__down:
  testl %ecx, %ecx
  js wk_look__none
  movq %r8, %r9
  shrq %cl, %r9
  andl $3, %r9d
  leaq (%rax,%r9,4), %r9
  leaq -134219776(%r11,%r9), %rdi
  subl $2, %ecx
  jmp wk_look__at⸩

def lk5 : Program := ⸨prog|
wk_look__new:
  movl 3908(%r14), %eax
  cmpl %esi, -134219772(%r11)
  je wk_look__index
  movl %eax, -134219776(%r11)
  movl %esi, -134219772(%r11)⸩

def lk6 : Program := ⸨prog|
wk_look__index:
  addl $1, %eax
  je wk_look__none
  movl %eax, 3908(%r14)
  subl -134219776(%r11), %eax
  cmpl $524287, %eax
  ja wk_look__none
  movl %eax, (%rdi)
  andl $8388607, %eax
  shlq $4, %rax
  movq $0, -134219776(%r11,%rax)
  movq $0, -134219768(%r11,%rax)
  shrq $3, %rax
  leaq 871235584(%rax), %rcx
  popq %rdi
  popq %rax
  jmp wk_look__take⸩

def lk7 : Program := ⸨prog|
wk_look__found:
  movl 8(%r11,%rax), %eax
  popq %rdi
  popq %rcx
  retq⸩

def lk8 : Program := ⸨prog|
wk_look__take:
  shlq $32, %r10
  movq %rdx, 278921216(%r14,%rcx,8)
  movq %r10, 278921224(%r14,%rcx,8)
  xorl %eax, %eax
  retq⸩

def lk9 : Program := ⸨prog|
wk_look__first_take:
  movl $64, %r11d
  subl %eax, %r11d
  shrl $4, %r11d
  addl %r11d, 3908(%r14)
  jae wk_look__first_free
  movl $-1, 3908(%r14)⸩

def lk10 : Program := ⸨prog|
wk_look__first_free:
  shrq $3, %r9
  leaq -27581936(%r9), %rcx
  jmp wk_look__take⸩

def lk11 : Program := ⸨prog|
wk_look__first_found:
  movl $64, %r11d
  subl %eax, %r11d
  shrl $4, %r11d
  je wk_look__first_short
  addl %r11d, 3908(%r14)
  jb wk_look__first_spent
  cmpl $8388607, 3908(%r14)
  ja wk_look__first_spent⸩

def lk12 : Program := ⸨prog|
wk_look__first_short:
  movl 58265736(%r14,%r9), %eax
  retq⸩

def lk13 : Program := ⸨prog|
wk_look__first_spent:
  movl $-1, 3908(%r14)
  xorl %eax, %eax
  retq⸩

def lk14 : Program := ⸨prog|
wk_look__none:
  movl $-1, 3908(%r14)
  popq %rdi
  popq %rcx
  xorl %eax, %eax
  retq⸩

def code_wk_look : Program :=
  lk0 ++ lk1 ++ lk2 ++ lk3 ++ lk4 ++ lk5 ++ lk6 ++ lk7 ++ lk8 ++ lk9 ++ lk10 ++ lk11 ++ lk12 ++ lk13 ++ lk14

def cl0 : Program := ⸨prog|
wk_clear:
  cmpq $0, 3944(%r14)
  je wk_clear__aside
  movq $1, 3944(%r14)⸩

def cl1 : Program := ⸨prog|
wk_clear__aside:
  movl $0, 3896(%r14)
  addl $1, 3900(%r14)
  jae inst_rev_n_clear
  jmp cl_exhausted⸩

def code_wk_clear : Program :=
  cl0 ++ cl1

def ow0 : Program := ⸨prog|
wk_own_full:
  movq 3920(%r14), %rsp
  movq $0, 3920(%r14)
  retq⸩

def ow0F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq⸩

def code_wk_own_full : Program :=
  ow0 ++ ow0F

def code_walk_keep : Program :=
  code_wk_over_n ++ (code_wk_over_b ++ (code_wk_over_l ++ (code_wk_over_m ++ (code_wk_look ++ (code_wk_clear ++ (code_wk_own_full))))))

structure Placed [X86WP.XHost] (kn kb kl km kk kc : Nat) : Prop where
  n : X86WP.XInfixAt code_wk_over_n kn
  b : X86WP.XInfixAt code_wk_over_b kb
  l : X86WP.XInfixAt code_wk_over_l kl
  m : X86WP.XInfixAt code_wk_over_m km
  look : X86WP.XInfixAt code_wk_look kk
  clear : X86WP.XInfixAt code_wk_clear kc
  full : ∃ kf, X86WP.XInfixAt code_wk_own_full kf

theorem placed [X86WP.XHost] {k : Nat} (hk : X86WP.XInfixAt code_walk_keep k) : ∃ kn kb kl km kk kc, Placed kn kb kl km kk kc := by
  have h1 := hk.append_right
  have h2 := h1.append_right
  have h3 := h2.append_right
  have h4 := h3.append_right
  have h5 := h4.append_right
  exact ⟨_, _, _, _, _, _, hk.append_left, h1.append_left, h2.append_left, h3.append_left, h4.append_left, h5.append_left, ⟨_, h5.append_right⟩⟩

end ConLecheX86.F2.Prove.Walk.WkCode
