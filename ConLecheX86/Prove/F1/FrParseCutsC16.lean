import ConLecheX86.Prove.F1.FrViewC16
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.Checker3C16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16

namespace ConLecheX86.Prove.F1.FrParseC16

variable {V : Tables} {W : RestView}

/-! ## The code -/

def b0 : Program := ⸨prog|
fr_parse:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  testq %rsi, %rsi
  je fr_parse__done
  movq %rdi, %rbx
  leaq (%rdi,%rsi), %rbp
  movq %rdi, %r12
  cmpq $65, %rsi
  jb fr_parse__split
  leaq -65(%rbp), %rax⸩

def b1 : Program := ⸨prog|
fr_parse__scan:
  cmpb $10, (%rax)
  je fr_parse__found
  cmpq %rbx, %rax
  je fr_parse__split
  subq $1, %rax
  jmp fr_parse__scan⸩

def b2 : Program := ⸨prog|
fr_parse__found:
  leaq 1(%rax), %r12⸩

def b3 : Program := ⸨prog|
fr_parse__split:
  movq %rbp, %rcx
  subq %r12, %rcx
  cmpq 2168(%r14), %rcx
  jae cl_exhausted
  movq %rcx, %rax
  addq $65, %rax
  cmpq 2168(%r14), %rax
  ja cl_exhausted
  movq 744(%r14), %rdi
  movq %r12, %rsi
  jmp fr_parse__ctest⸩

def b4 : Program := ⸨prog|
fr_parse__copy:
  movzbl (%rsi), %eax
  movb %al, (%rdi)
  addq $1, %rsi
  addq $1, %rdi
  subq $1, %rcx⸩

def b5 : Program := ⸨prog|
fr_parse__ctest:
  testq %rcx, %rcx
  jne fr_parse__copy
  cmpb $10, -1(%rbp)
  je fr_parse__lf
  movb $10, (%rdi)
  addq $1, %rdi⸩

def b6 : Program := ⸨prog|
fr_parse__lf:
  movq %rdi, %r13
  cmpq %rbx, %r12
  je fr_parse__htail
  movq %rbx, %rdi
  movl $1, %esi
  callq pg_line
  movq %rdx, %rdi
  movq %r12, %rsi
  callq ps_lines
  movq 744(%r14), %rdi
  movq %r13, %rsi
  callq ps_lines
  jmp fr_parse__done⸩

def b7 : Program := ⸨prog|
fr_parse__htail:
  movq 744(%r14), %rdi
  movl $1, %esi
  callq pg_line
  movq %rdx, %rdi
  movq %r13, %rsi
  callq ps_lines⸩

def b8 : Program := ⸨prog|
fr_parse__done:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

theorem code_eq_text : ConLecheX86.Text.Checker3C16.fn.fr_parse = code := by rfl

/-! ## The split of a stream -/

/-- `qo` ends the main region of the stream `B`: no main region, or the main region ends with an LF and 64 bytes
of the stream follow it. -/
def SplitPt (B : List (BitVec 8)) (qo : Nat) : Prop :=
  qo = 0 ∨ (qo + 64 ≤ B.length ∧ B[qo - 1]? = some 0x0A#8)

/-- What the copy puts into TAIL: the tail of the stream from `qo`, with one LF added when the stream does not end
with one. -/
def tailOf (B : List (BitVec 8)) (qo : Nat) : List (BitVec 8) :=
  B.drop qo ++ (if B.getLast? = some 0x0A#8 then [] else [0x0A#8])

/-! ## The cut table -/

/-- The cut states of `fr_parse`. -/
inductive Cut (V : Tables) (W : RestView) where
  | entry
  | scan (a : Nat)
  | split (qo : Nat)
  | ctest (qo i : Nat) (T : List (BitVec 8))
  | lf (qo : Nat) (T : List (BitVec 8))
  | done (p' : PState) (q' : PImg V W)

variable [XHost]

/-- The registers and facts at every cut after the prologue's test (`n > 0`), for the entry state `t`: the frame
(`rsp` 40 below the entry's; r14, r15, DF, the machine constants kept), `rbx` = p, `rbp` = p + n, the arguments' and
access facts, the stack room for the calls. -/
def FrRegs (dc : Nat) (x : FrArgs V W) (t : MachineData) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec = x.base ∧ s.regs.rbp.toBitVec = x.base + BitVec.ofNat 64 x.B.length ∧
  0 < x.B.length ∧ x.B.length < 2 ^ 64 ∧ POK V W x.p x.q ∧
  RdOK x.base x.B.length ∧ RdOK (t.regs.r14.toBitVec + 744#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 2168#64) 8 ∧
  RdOK x.tb x.pb ∧ WrOK x.tb x.pb ∧
  RdOK PfNat.nilAddr 16 ∧ PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q ∧
  StackAt (dc + 48) t.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64

/-- The memory at every cut after the prologue, relative to the cut's `rsp` `r`: the return cell, the four saved
words, the 8 bytes of padding, the call's return slot and the callee's grant `dc`, the stream's lend, the words
`S_TAIL_BASE` and `S_PBUF_BYTES`, TAIL as `TL`, the 16 nil bytes, the text's read-only data, the parse state's cells (image `q`), the
caller's frame `R`. -/
def FrMem (dc : Nat) (x : FrArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (TL : SepProp) (q : PImg V W)
    (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
    ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ TL ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)

/-- The cut table of `fr_parse`, for the callees' grant `dc`, the ghost `x`, the caller's frame `R`, the return
address `ra` and the entry state `t`. -/
def cuts (room : Room) (dc : Nat) (x : FrArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V W) where
  lab
    | .entry => "fr_parse"
    | .scan .. => "fr_parse__scan"
    | .split .. => "fr_parse__split"
    | .ctest .. => "fr_parse__ctest"
    | .lf .. => "fr_parse__lf"
    | .done .. => "fr_parse__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (frParseC V W room).args x s ∧ (frParseC V W room).acc x s ∧
        StackAt (dc + 48) s.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64
    | .scan a => fun s => FrRegs dc x t s ∧ 65 ≤ x.B.length ∧ a + 65 ≤ x.B.length ∧
        s.regs.rax.toBitVec = x.base + BitVec.ofNat 64 a ∧ s.regs.r12.toBitVec = x.base
    | .split qo => fun s => FrRegs dc x t s ∧ SplitPt x.B qo ∧ qo ≤ x.B.length ∧
        s.regs.r12.toBitVec = x.base + BitVec.ofNat 64 qo
    | .ctest qo i T => fun s => FrRegs dc x t s ∧ SplitPt x.B qo ∧ qo ≤ x.B.length ∧
        s.regs.r12.toBitVec = x.base + BitVec.ofNat 64 qo ∧ x.B.length - qo + 65 ≤ x.pb ∧
        i ≤ x.B.length - qo ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (x.B.length - qo - i) ∧
        s.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (qo + i) ∧
        s.regs.rdi.toBitVec = x.tb + BitVec.ofNat 64 i ∧
        T.length = x.pb ∧ T.take i = (x.B.drop qo).take i
    | .lf qo T => fun s => FrRegs dc x t s ∧ SplitPt x.B qo ∧ qo ≤ x.B.length ∧
        s.regs.r12.toBitVec = x.base + BitVec.ofNat 64 qo ∧ x.B.length - qo + 65 ≤ x.pb ∧
        s.regs.rdi.toBitVec = x.tb + BitVec.ofNat 64 (tailOf x.B qo).length ∧
        T.length = x.pb ∧ T.take (tailOf x.B qo).length = tailOf x.B qo
    | .done p' q' => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
        s.df = false ∧ Kept t s ∧ StackAt (dc + 48) t.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64 ∧
        streamM room x.p (splitLines (bytesU x.B)) = .ok p' ∧ POK V W p' q' ∧
        PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow x.q.img q'.img ∧ W.keep x.q.wi q'.wi
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 48)) (dc + 48) ∗ ((frParseC V W room).pre x t.noMem ∗ R))
    | .scan _ | .split _ => fun s => Satisfies (FrMem dc x R ra t (memRegion x.tb x.pb) x.q s.regs.rsp.toBitVec)
    | .ctest _ _ T | .lf _ T => fun s => Satisfies (FrMem dc x R ra t (x.tb ↦ₛ T) x.q s.regs.rsp.toBitVec)
    | .done _ q' => fun s => Satisfies (FrMem dc x R ra t (memRegion x.tb x.pb) q' s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 * x.B.length + 10
    | .scan a => fun _ => x.B.length + 4 + a
    | .split _ => fun _ => x.B.length + 3
    | .ctest qo i _ => fun _ => 2 + (x.B.length - qo - i)
    | .lf _ _ => fun _ => 1
    | .done _ _ => fun _ => 0

end ConLecheX86.Prove.F1.FrParseC16
