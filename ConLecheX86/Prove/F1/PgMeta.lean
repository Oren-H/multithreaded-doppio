import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.F1.SkipWs
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLeche.Verify.Scan.Proof.JsonParse
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Prove.F1.PgMeta

open ConLecheX86.Prove.F1

/-! ## The code (the text `pg_meta.s`, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
pg_meta:
  pushq %rbx
  pushq %rbp
  pushq %r12
  subq $16, %rsp
  movq %rdi, %rbx
  movq 680(%r14), %r12
  movq 688(%r14), %rax
  subq %r12, %rax
  movq %rax, (%rsp)
  xorl %ebp, %ebp
  cmpb $123, (%rbx)
  jne cl_reject⸩

def b1 : Program := ⸨prog|
pg_meta__value:
  movzbl (%rbx), %eax
  cmpl $34, %eax
  je pg_meta__str
  cmpl $123, %eax
  je pg_meta__obj
  cmpl $91, %eax
  je pg_meta__arr
  cmpl $110, %eax
  je pg_meta__null
  cmpl $116, %eax
  je pg_meta__true
  cmpl $102, %eax
  je pg_meta__false
  cmpl $45, %eax
  jne pg_meta__int
  addq $1, %rbx
  movzbl (%rbx), %eax⸩

def b2 : Program := ⸨prog|
pg_meta__int:
  cmpl $48, %eax
  je pg_meta__zero
  subl $49, %eax
  cmpl $8, %eax
  ja cl_reject⸩

def b3 : Program := ⸨prog|
pg_meta__digits:
  addq $1, %rbx
  movzbl (%rbx), %eax
  subl $48, %eax
  cmpl $9, %eax
  jbe pg_meta__digits
  jmp pg_meta__after⸩

def b4 : Program := ⸨prog|
pg_meta__zero:
  movzbl 1(%rbx), %eax
  addq $1, %rbx
  subl $48, %eax
  cmpl $9, %eax
  jbe cl_reject
  jmp pg_meta__after⸩

def b5 : Program := ⸨prog|
pg_meta__null:
  cmpl $0x6c6c756e, (%rbx)
  jne cl_reject
  addq $4, %rbx
  jmp pg_meta__after⸩

def b6 : Program := ⸨prog|
pg_meta__true:
  cmpl $0x65757274, (%rbx)
  jne cl_reject
  addq $4, %rbx
  jmp pg_meta__after⸩

def b7 : Program := ⸨prog|
pg_meta__false:
  cmpl $0x65736c61, 1(%rbx)
  jne cl_reject
  addq $5, %rbx
  jmp pg_meta__after⸩

def b8 : Program := ⸨prog|
pg_meta__str:
  leaq 1(%rbx), %rdi
  callq pg_skip_str
  movq %rdx, %rbx
  jmp pg_meta__after⸩

def b9 : Program := ⸨prog|
pg_meta__arr:
  cmpq (%rsp), %rbp
  jae cl_exhausted
  movb $93, (%r12,%rbp)
  addq $1, %rbp
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  cmpb $93, (%rbx)
  jne pg_meta__value
  subq $1, %rbp
  addq $1, %rbx
  jmp pg_meta__after⸩

def b10 : Program := ⸨prog|
pg_meta__obj:
  cmpq (%rsp), %rbp
  jae cl_exhausted
  movb $125, (%r12,%rbp)
  addq $1, %rbp
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  cmpb $125, (%rbx)
  jne pg_meta__member
  subq $1, %rbp
  addq $1, %rbx
  jmp pg_meta__after⸩

def b11 : Program := ⸨prog|
pg_meta__member:
  cmpb $34, (%rbx)
  jne cl_reject
  leaq 1(%rbx), %rdi
  callq pg_skip_str
  movq %rdx, %rdi
  callq ps_skip_ws
  cmpb $58, (%rdx)
  jne cl_reject
  leaq 1(%rdx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  jmp pg_meta__value⸩

def b12 : Program := ⸨prog|
pg_meta__after:
  testq %rbp, %rbp
  je pg_meta__done
  movq %rbx, %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  movzbl (%rbx), %eax
  cmpl $44, %eax
  je pg_meta__comma
  movzbl -1(%r12,%rbp), %ecx
  cmpl %ecx, %eax
  jne cl_reject
  subq $1, %rbp
  addq $1, %rbx
  jmp pg_meta__after⸩

def b13 : Program := ⸨prog|
pg_meta__comma:
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  cmpb $93, -1(%r12,%rbp)
  je pg_meta__value
  jmp pg_meta__member⸩

def b14 : Program := ⸨prog|
pg_meta__done:
  movq %rbx, %rdx
  addq $16, %rsp
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b15 : Program := ⸨prog|
pg_skip_str:
pg_skip_str__next:
  movzbl (%rdi), %eax
  cmpl $34, %eax
  je pg_skip_str__end
  cmpl $92, %eax
  je pg_skip_str__esc
  cmpl $32, %eax
  jb cl_reject
  cmpl $128, %eax
  jae pg_skip_str__utf8
  addq $1, %rdi
  jmp pg_skip_str__next⸩

def b16 : Program := ⸨prog|
pg_skip_str__end:
  leaq 1(%rdi), %rdx
  retq⸩

def b17 : Program := ⸨prog|
pg_skip_str__esc:
  movzbl 1(%rdi), %eax
  cmpl $117, %eax
  je pg_skip_str__u
  cmpl $34, %eax
  je pg_skip_str__two
  cmpl $92, %eax
  je pg_skip_str__two
  cmpl $47, %eax
  je pg_skip_str__two
  cmpl $98, %eax
  je pg_skip_str__two
  cmpl $102, %eax
  je pg_skip_str__two
  cmpl $110, %eax
  je pg_skip_str__two
  cmpl $114, %eax
  je pg_skip_str__two
  cmpl $116, %eax
  jne cl_reject⸩

def b18 : Program := ⸨prog|
pg_skip_str__two:
  addq $2, %rdi
  jmp pg_skip_str__next⸩

def b19 : Program := ⸨prog|
pg_skip_str__u:
  addq $2, %rdi
  xorl %ecx, %ecx
  movl $4, %r8d⸩

def b20 : Program := ⸨prog|
pg_skip_str__h1:
  movzbl (%rdi), %eax
  subl $48, %eax
  cmpl $9, %eax
  jbe pg_skip_str__h1d
  movzbl (%rdi), %eax
  orl $32, %eax
  subl $97, %eax
  cmpl $5, %eax
  ja cl_reject
  addl $10, %eax⸩

def b21 : Program := ⸨prog|
pg_skip_str__h1d:
  shll $4, %ecx
  orl %eax, %ecx
  addq $1, %rdi
  subl $1, %r8d
  jne pg_skip_str__h1
  cmpl $0xd800, %ecx
  jb pg_skip_str__next
  cmpl $0xe000, %ecx
  jae pg_skip_str__next
  cmpl $0xdc00, %ecx
  jae cl_reject
  cmpb $92, (%rdi)
  jne cl_reject
  cmpb $117, 1(%rdi)
  jne cl_reject
  addq $2, %rdi
  xorl %ecx, %ecx
  movl $4, %r8d⸩

def b22 : Program := ⸨prog|
pg_skip_str__h2:
  movzbl (%rdi), %eax
  subl $48, %eax
  cmpl $9, %eax
  jbe pg_skip_str__h2d
  movzbl (%rdi), %eax
  orl $32, %eax
  subl $97, %eax
  cmpl $5, %eax
  ja cl_reject
  addl $10, %eax⸩

def b23 : Program := ⸨prog|
pg_skip_str__h2d:
  shll $4, %ecx
  orl %eax, %ecx
  addq $1, %rdi
  subl $1, %r8d
  jne pg_skip_str__h2
  subl $0xdc00, %ecx
  cmpl $1023, %ecx
  ja cl_reject
  jmp pg_skip_str__next⸩

def b24 : Program := ⸨prog|
pg_skip_str__utf8:
  movl $128, %ecx
  movl $191, %edx
  xorl %r8d, %r8d
  cmpl $194, %eax
  jb cl_reject
  cmpl $223, %eax
  jbe pg_skip_str__b1
  movl $1, %r8d
  cmpl $224, %eax
  jne pg_skip_str__e1
  movl $160, %ecx
  jmp pg_skip_str__b1⸩

def b25 : Program := ⸨prog|
pg_skip_str__e1:
  cmpl $237, %eax
  jne pg_skip_str__ee
  movl $159, %edx
  jmp pg_skip_str__b1⸩

def b26 : Program := ⸨prog|
pg_skip_str__ee:
  cmpl $239, %eax
  jbe pg_skip_str__b1
  movl $2, %r8d
  cmpl $240, %eax
  jne pg_skip_str__f1
  movl $144, %ecx
  jmp pg_skip_str__b1⸩

def b27 : Program := ⸨prog|
pg_skip_str__f1:
  cmpl $243, %eax
  jbe pg_skip_str__b1
  cmpl $244, %eax
  jne cl_reject
  movl $143, %edx⸩

def b28 : Program := ⸨prog|
pg_skip_str__b1:
  movzbl 1(%rdi), %eax
  cmpl %ecx, %eax
  jb cl_reject
  cmpl %edx, %eax
  ja cl_reject
  addq $2, %rdi
  testl %r8d, %r8d
  je pg_skip_str__next⸩

def b29 : Program := ⸨prog|
pg_skip_str__cont:
  movzbl (%rdi), %eax
  subl $128, %eax
  cmpl $63, %eax
  ja cl_reject
  addq $1, %rdi
  subl $1, %r8d
  jne pg_skip_str__cont
  jmp pg_skip_str__next⸩

/-- `pg_meta`'s part of the file. -/
def metaCode : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14

/-- `pg_skip_str`'s part of the file. -/
def skipCode : Program :=
  b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29

def code : Program := metaCode ++ skipCode

set_option maxRecDepth 8192 in
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pg_meta := by rfl

/-! ## `pg_skip_str` -/

/-- What a return of `pg_skip_str` gives: `rdx = p + n`, con-leche's `parseStringRest` reads a string `str` from the
line at `p` and leaves the line after `n` bytes (the body and the closing quote), no LF among them. -/
def SkRes (x : LineArgs) (rdx : BitVec 64) : Prop :=
  ∃ n str, rdx = x.p + BitVec.ofNat 64 n ∧ n ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take n ∧
    ConLeche.Json.parseStringRest (line x.L) = some (str, (line x.L).drop n)

variable [XHost]

/-- **The contract of `pg_skip_str`** (`rdi` = the byte after the opening quote): the bytes from `rdi` on are lent
read-only with the line invariant; a return gives `SkRes`; the other end is the give-up at `cl_reject`. -/
def skC : Contract LineArgs where
  pre x _ := x.p ↦ᵣ x.L
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L
  post x _ _ := x.p ↦ᵣ x.L
  res x _ s := SkRes x s.regs.rdx.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length

/-! ## `pg_meta` -/

/-- The ghost values of `pg_meta`'s call: the cursor and the bytes from it, the state block, the explicit stack's
base and limit (the words at `S + 680`, `S + 688`). -/
structure MArgs where
  p : BitVec 64
  L : List (BitVec 8)
  S : BitVec 64
  B : BitVec 64
  lim : BitVec 64

/-- The explicit stack's capacity in bytes: `limit - base`. -/
def MArgs.cap (x : MArgs) : Nat := x.lim.toNat - x.B.toNat

/-- What a return of `pg_meta` gives: `rdx = p + n`, con-leche's `parseValue` reads an OBJECT from the line at `p`
and leaves the line after `n` bytes, no LF among them. -/
def MetaRes (x : MArgs) (rdx : BitVec 64) : Prop :=
  ∃ n kvs, rdx = x.p + BitVec.ofNat 64 n ∧ n ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take n ∧
    ConLeche.Json.parseValue (line x.L) = some (.obj kvs, (line x.L).drop n)

/-- The cells of `pg_meta`'s explicit stack: the base and limit words (read only by `pg_meta`, given back
unchanged) and the stack's bytes (any content). -/
def XCells (x : MArgs) : SepProp :=
  ((x.S + 680#64) ↦₆₄ x.B) ∗ ((x.S + 688#64) ↦₆₄ x.lim) ∗ memRegion x.B x.cap

/-- **The contract of `pg_meta`** (`rdi` = p, `r14` = S): the bytes from `p` on are lent read-only with the line
invariant, the explicit stack's cells are lent read-write (base below or at the limit); a return gives
`MetaRes`, the cells back (the stack's bytes changed); the other end is a give-up. -/
def metaC : Contract MArgs where
  pre x _ := (x.p ↦ᵣ x.L) ∗ XCells x
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.B.toNat ≤ x.lim.toNat
  post x _ _ := (x.p ↦ᵣ x.L) ∗ XCells x
  res x _ s := MetaRes x s.regs.rdx.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK (x.S + 680#64) 16 ∧ X86WP.RdOK x.B x.cap ∧
    X86WP.WrOK x.B x.cap

end ConLecheX86.Prove.F1.PgMeta
