import ConLecheX86.F2.Entries.ClCheckPrefix

open Kraken.X64

open X86WP (XInfixAt)

namespace ConLecheX86.F2.Walk

/-- `cl_parse`'s main block. -/
def b0P : Program := ⸨prog|
cl_parse:
  movq %r8, %rax
  negq %rax
  andl $2097151, %eax
  leaq 2097152(%rax), %r11
  cmpq %r11, %r9
  jb cl_parse__small
  leaq (%r8,%rax), %r10
  leaq 0(%r10), %r11
  movq %rsp, 0(%r11)
  movq %rbx, 8(%r11)
  movq %rbp, 16(%r11)
  movq %r12, 24(%r11)
  movq %r13, 32(%r11)
  movq %r14, 40(%r11)
  movq %r15, 48(%r11)
  movq %r11, %r14
  movq $0, 4088(%r14)
  movq %r10, 512(%r14)
  movq %rdi, 1408(%r14)
  movq %rsi, 520(%r14)
  subq %rax, %r9
  movq %r9, 1208(%r14)
  movabsq $4611686018427387904, %rax
  movq %rax, 64(%r14)
  leaq 2097152(%r10), %rsp
  callq entry_layout
  movq 2144(%r14), %r15
  movq 1216(%r14), %rsp
  callq fr_main
  movq %r14, 4088(%r14)
  movl $4, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

/-- `cl_parse`'s NO_CLAIM block. -/
def b1P : Program := ⸨prog|
cl_parse__small:
  movl $3, %eax
  retq⸩

/-- `cl_parse`. -/
def codeP : Program := b0P ++ b1P

/-- `cl_fold`'s main block. -/
def b0F : Program := ⸨prog|
cl_fold:
  movq %r8, %rax
  negq %rax
  andl $2097151, %eax
  leaq 2097152(%rax), %r11
  cmpq %r11, %r9
  jb cl_fold__noclaim
  leaq (%r8,%rax), %r10
  leaq 0(%r10), %r11
  cmpq %r11, 4088(%r11)
  jne cl_fold__noclaim
  cmpq %r10, 512(%r11)
  jne cl_fold__noclaim
  movq 1208(%r11), %r10
  addq %rax, %r10
  cmpq %r9, %r10
  jne cl_fold__noclaim
  cmpq %rdi, 1408(%r11)
  jne cl_fold__noclaim
  cmpq %rsi, 520(%r11)
  jne cl_fold__noclaim
  movq %rsp, 0(%r11)
  movq %rbx, 8(%r11)
  movq %rbp, 16(%r11)
  movq %r12, 24(%r11)
  movq %r13, 32(%r11)
  movq %r14, 40(%r11)
  movq %r15, 48(%r11)
  movq %r11, %r14
  movq $0, 4088(%r14)
  movq 2144(%r14), %r15
  movq 1216(%r14), %rsp
  callq cap_tiers
  callq drv_fold
  movl $0, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

/-- `cl_fold`'s NO_CLAIM block (the boot check's and every guard's give-up). -/
def b1F : Program := ⸨prog|
cl_fold__noclaim:
  movl $3, %eax
  retq⸩

/-- `cl_fold`. -/
def codeF : Program := b0F ++ b1F

/-- **The file is `cl_parse` followed by `cl_fold`, as written above** (by `rfl`). -/
theorem tail_eq : ConLecheX86.F2.Entries.tail = codeP ++ codeF := by rfl

variable [X86WP.XHost]

/-- A placement of the file places `cl_parse` at its index. -/
theorem infixP_of_tail {k : Nat} (hk : XInfixAt ConLecheX86.F2.Entries.tail k) : XInfixAt codeP k := by
  rw [tail_eq] at hk
  exact X86WP.XInfixAt.append_left hk

/-- A placement of the file places `cl_fold` right after `cl_parse`. -/
theorem infixF_of_tail {k : Nat} (hk : XInfixAt ConLecheX86.F2.Entries.tail k) :
    XInfixAt codeF (k + codeP.length) := by
  rw [tail_eq] at hk
  exact X86WP.XInfixAt.append_right hk

end ConLecheX86.F2.Walk
