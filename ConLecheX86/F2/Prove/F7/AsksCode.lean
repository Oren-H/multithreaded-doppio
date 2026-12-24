import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.Asks

def codeInstLr : Program := ⸨prog|
asks_inst_lr:
  addq $1, 3768(%r14)
  jmp inst_lr⸩

def codeConstVal : Program := ⸨prog|
asks_const_val:
  addq $1, 3768(%r14)
  jmp const_val_at⸩

def codeConstInst : Program := ⸨prog|
asks_const_inst:
  addq $1, 3768(%r14)
  jmp const_inst_at⸩

def codeUnfold : Program := ⸨prog|
asks_unfold:
  addq $1, 3768(%r14)
  jmp unfold_def⸩

def codeInst1M : Program := ⸨prog|
asks_inst1_m:
  addq $1, 3768(%r14)
  jmp inst1_m⸩

def codeInfer : Program := ⸨prog|
asks_infer:
  addq $1, 3768(%r14)
  jmp infer⸩

def codeCaseAt : Program := ⸨prog|
asks_case_at:
  addq $1, 3768(%r14)
  jmp iota_case_at⸩

def codeRangeM : Program := ⸨prog|
asks_range_m:
  addq $1, 3768(%r14)
  jmp inst_rev_range_m⸩

def codeRangeBig : Program := ⸨prog|
asks_range_big:
  addq $1, 3768(%r14)
  jmp inst_rev_range_c⸩

def codeRangeC : Program := ⸨prog|
asks_range_c:
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_rev_range_c
  addq $1, 3768(%r14)
  jmp inst_rev_range_c⸩

def codeRangeMc : Program := ⸨prog|
asks_range_mc:
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_rev_range_m
  addq $1, 3768(%r14)
  jmp inst_rev_range_m⸩

def codeGetA : Program := ⸨prog|
asks_get:
  subq $8, %rsp
  callq kr_x_get
  addq $8, %rsp
  testl %eax, %eax
  je asks_get__none
  addq $1, 3768(%r14)⸩

def codeGetB : Program := ⸨prog|
asks_get__none:
  retq⸩

def codeGet : Program := codeGetA ++ codeGetB

def codeWmLvB : Program := ⸨prog|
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

def codeWmLvA : Program := ⸨prog|
asks_wm_lv:
  addq $1, 3768(%r14)⸩

def codeWmLv : Program := codeWmLvA ++ codeWmLvB

def codeSeen0 : Program := ⸨prog|
asks_seen:
  testl $1024, 0(%r15,%rdi,4)
  jne asks_seen__two
  leaq 15360(,%rdi,4), %rax
  andq 560(%r14), %rax
  movq 880(%r14), %r8⸩

def codeSeenProbe : Program := ⸨prog|
asks_seen__probe:
  movq (%r8,%rax), %rcx
  testq %rcx, %rcx
  je asks_seen__new
  cmpl %edi, %ecx
  je asks_seen__hit
  addq $8, %rax
  testb $127, %al
  jne asks_seen__probe
  subq $8, %rsp
  callq kr_far_x
  addq $8, %rsp
  jmp asks_seen__probe⸩

def codeSeenHit : Program := ⸨prog|
asks_seen__hit:
  shrq $32, %rcx
  shlq $5, %rcx
  addq 888(%r14), %rcx
  movl 28(%rcx), %eax
  movl $1, 28(%rcx)
  cmpl $1, %eax
  jne asks_seen__moved
  retq⸩

def codeSeenMoved : Program := ⸨prog|
asks_seen__moved:
  addq $1, 3768(%r14)
  retq⸩

def codeSeenNew : Program := ⸨prog|
asks_seen__new:
  movq 576(%r14), %rcx
  cmpq 584(%r14), %rcx
  jae asks_seen__two
  movq 552(%r14), %r10
  cmpq 2152(%r14), %r10
  jae asks_seen__two
  addq $1, 576(%r14)
  addq $1, 552(%r14)
  addq $1, 3768(%r14)
  movq %r10, %rsi
  shlq $32, %rsi
  orq %rdi, %rsi
  movq %rsi, (%r8,%rax)
  shlq $5, %r10
  addq 888(%r14), %r10
  movq $0, (%r10)
  movq $0, 8(%r10)
  movq $0, 16(%r10)
  movq $0, 24(%r10)
  movl $1, 28(%r10)
  xorl %eax, %eax
  retq⸩

def codeSeenTwo : Program := ⸨prog|
asks_seen__two:
  movl $2, %eax
  retq⸩

def codeSeen : Program := codeSeen0 ++ codeSeenProbe ++ codeSeenHit ++ codeSeenMoved ++ codeSeenNew ++ codeSeenTwo

def codeSeenBy0 : Program := ⸨prog|
asks_seen_by:
  leal 3(%rsi), %r11d
  testl $1024, 0(%r15,%rdi,4)
  jne asks_seen_by__two
  leaq 15360(,%rdi,4), %rax
  andq 560(%r14), %rax
  movq 880(%r14), %r8⸩

def codeSeenByProbe : Program := ⸨prog|
asks_seen_by__probe:
  movq (%r8,%rax), %rcx
  testq %rcx, %rcx
  je asks_seen_by__new
  cmpl %edi, %ecx
  je asks_seen_by__hit
  addq $8, %rax
  testb $127, %al
  jne asks_seen_by__probe
  subq $8, %rsp
  callq kr_far_x
  addq $8, %rsp
  jmp asks_seen_by__probe⸩

def codeSeenByHit : Program := ⸨prog|
asks_seen_by__hit:
  shrq $32, %rcx
  shlq $5, %rcx
  addq 888(%r14), %rcx
  cmpl $0, (%rcx)
  jne asks_seen_by__two
  movl 28(%rcx), %eax
  testl %eax, %eax
  je asks_seen_by__first
  cmpl %r11d, %eax
  jne asks_seen_by__two
  movl $1, %eax
  retq⸩

def codeSeenByFirst : Program := ⸨prog|
asks_seen_by__first:
  movl %r11d, 28(%rcx)
  addq $1, 3768(%r14)
  retq⸩

def codeSeenByNew : Program := ⸨prog|
asks_seen_by__new:
  movq 576(%r14), %rcx
  cmpq 584(%r14), %rcx
  jae asks_seen_by__two
  movq 552(%r14), %r10
  cmpq 2152(%r14), %r10
  jae asks_seen_by__two
  addq $1, 576(%r14)
  addq $1, 552(%r14)
  addq $1, 3768(%r14)
  movq %r10, %rsi
  shlq $32, %rsi
  orq %rdi, %rsi
  movq %rsi, (%r8,%rax)
  shlq $5, %r10
  addq 888(%r14), %r10
  movq $0, (%r10)
  movq $0, 8(%r10)
  movq $0, 16(%r10)
  movq $0, 24(%r10)
  movl %r11d, 28(%r10)
  xorl %eax, %eax
  retq⸩

def codeSeenByTwo : Program := ⸨prog|
asks_seen_by__two:
  movl $2, %eax
  retq⸩

def codeSeenBy : Program := codeSeenBy0 ++ codeSeenByProbe ++ codeSeenByHit ++ codeSeenByFirst ++ codeSeenByNew ++ codeSeenByTwo

/-- The whole file. -/
def code : Program :=
  codeInstLr ++ codeConstVal ++ codeConstInst ++ codeUnfold ++ codeInst1M ++ codeInfer ++ codeCaseAt ++ codeRangeM ++ codeRangeBig ++ codeRangeC ++ codeRangeMc ++ codeGet ++ codeWmLv ++ codeSeen ++ codeSeenBy

end ConLecheX86.F2.Prove.F7.Asks
