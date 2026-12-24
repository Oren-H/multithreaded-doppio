module

public import Kraken.X64.Semantics
public import Doppio.Statement.Call
public import Doppio.Bytes.Section
public import Doppio.Bytes.Decode

open Kraken.X64

/-!
# A program laid out over the bytes of a section

`Holds L s o ds o'` says that the directives `ds` (a part of a Kraken program) are what the section `s` holds from
the offset `o` to the offset `o'`: read in order, each directive takes its bytes where the one before it ended,

* a label takes no byte, and its address (`Kraken.Labels.label?`) is the address reached;
* an instruction takes the bytes that `decode` reads at the address reached, and what `decode` reads there is the
  instruction with its labels replaced by their addresses (`resolve`);
* a data directive (a data word, a byte array) takes the bytes that the statement's `ConLecheX86.Check.dirImage`
  gives it at the address reached, and the section holds those bytes there.

This is Kraken's layout (`Kraken/Layout.lean`: a label 0 bytes, a data directive its size, an instruction a
length the layout chooses) with the length of every instruction read from the bytes. The offsets only grow, so
when `Holds L s 0 ds s.size` every byte a directive takes is a byte of the section.
-/

@[expose] public section

namespace Doppio.Bytes

open Kraken (Labels label? label!)
open ConLecheX86.Check (dirImage)

section Resolve

variable [Labels] (p : Std.Rco Int64)

/-- A constant of an instruction that takes the addresses `p`, as the number Kraken's semantics reads from it
(`ConstExpr.interp!`: a label is its address, `after_current_instruction` is the end of the instruction). -/
def numConst (e : ConstExpr) : ConstExpr := .int64 (e.interp! p)

/-- An immediate of an operation of the width `w`, as a number below `2 ^ w.bits` (Kraken's semantics reads the
low `w.bits` bits of its value: `Operand.interp`, `ShiftCountExpr.interp`). -/
def numImm (w : Width) (e : ConstExpr) : ConstExpr :=
  .int64 (Int64.ofNat ((e.interp! p).toBitVec.toNat % 2 ^ w.bits))

/-- A memory operand with its displacement as a number. -/
def numAddr (a : AddrExpr) : AddrExpr := { a with disp := numConst p a.disp }

def numRM {w : Width} : RegOrMem w → RegOrMem w
  | .reg r => .reg r
  | .mem a => .mem (numAddr p a)

def numOperand {w : Width} : Operand w → Operand w
  | .regOrMem m => .regOrMem (numRM p m)
  | .imm v => .imm (numImm p w v)

def numCount : ShiftCountExpr → ShiftCountExpr
  | .cl => .cl
  | .imm8 v => .imm8 (numImm p .W8 v)

/-- **An operation with every constant as a number**, for the operations of the decoder's table; `none` for any
other, and for a jump or call that is not to a relative target. -/
def numOperation {w : Width} : Operation w → Option (Operation w)
  | .mov d s => some (.mov (numRM p d) (numOperand p s))
  | .movzx d s => some (.movzx (numRM p d) (numRM p s))
  | .movsx d s => some (.movsx (numRM p d) (numRM p s))
  | .push s => some (.push (numOperand p s))
  | .pop d => some (.pop (numRM p d))
  | .setcc cc d => some (.setcc cc (numRM p d))
  | .cmovcc cc d s => some (.cmovcc cc d (numRM p s))
  | .lea d a => some (.lea d (numAddr p a))
  | .add d s => some (.add (numRM p d) (numOperand p s))
  | .adc d s => some (.adc (numRM p d) (numOperand p s))
  | .sub d s => some (.sub (numRM p d) (numOperand p s))
  | .sbb d s => some (.sbb (numRM p d) (numOperand p s))
  | .cmp d s => some (.cmp (numRM p d) (numOperand p s))
  | .test d s => some (.test (numRM p d) (numOperand p s))
  | .and d s => some (.and (numRM p d) (numOperand p s))
  | .or d s => some (.or (numRM p d) (numOperand p s))
  | .xor d s => some (.xor (numRM p d) (numOperand p s))
  | .inc d => some (.inc (numRM p d))
  | .dec d => some (.dec (numRM p d))
  | .neg d => some (.neg (numRM p d))
  | .not d => some (.not (numRM p d))
  | .mul s => some (.mul (numRM p s))
  | .div s => some (.div (numRM p s))
  | .imul d s t => some (.imul (d.map (numRM p)) (numRM p s) (numOperand p t))
  | .shl d c => some (.shl (numRM p d) (numCount p c))
  | .shr d c => some (.shr (numRM p d) (numCount p c))
  | .sar d c => some (.sar (numRM p d) (numCount p c))
  | .bswap r => some (.bswap r)
  | .bsr d s => some (.bsr d (numRM p s))
  | .xchg d s => some (.xchg (numRM p d) s)
  | .prefetch h a => some (.prefetch h (numAddr p a))
  | .jmp (.rel c) => some (.jmp (.rel (numConst p c)))
  | .call (.rel c) => some (.call (.rel (numConst p c)))
  | .ret => some .ret
  | _ => none

/-- **An instruction of the text, at the addresses `p`, as the decoder gives an instruction**: every label replaced
by its address. A constant becomes the number Kraken's semantics reads from it; a conditional jump to the label
`l` becomes the jump over `label! l - p.upper` bytes from the end of the instruction (Kraken's semantics jumps to
`label! l`). Only instructions with 64-bit addresses. -/
def resolve : Instr → Option Decoded
  | .regular a w op =>
    if a = .W64 then
      match op with
      | .jcc cc l => if w = .W64 then some (.jcc cc (label! l - p.upper)) else none
      | op => (numOperation p op).map fun op => .instr (.regular .W64 w op)
    else none
  | .avx _ _ _ => none

end Resolve

/-- **The offset after the directive `d` when it is laid over the section `s` at the offset `o`**, or `none` when
`d` is not what the section holds there.
* A label: the label's address is the address of `o`; it takes no byte.
* An instruction: `decode` reads an instruction of `n` bytes at `o` (from the 15 bytes there: no instruction is
  longer), and it is `resolve` of the instruction at the addresses of `o` and `o + n`; it takes `n` bytes.
* A filling directive (`isFill`): never.
* A data directive: the section holds at `o` the bytes that `dirImage` gives the directive there; it takes them. -/
def step [Labels] (s : Section) (o : Nat) : Directive → Option Nat
  | .label l => if label? l = some (s.at o) then some o else none
  | .instr i =>
    match decode (s.bytes o 15) with
    | some (d, n) => if resolve ⟨s.at o, s.at (o + n)⟩ i = some d then some (o + n) else none
    | none => none
  | .align _ _ => none
  | .nop _ => none
  | .nops _ => none
  | d =>
    let image := dirImage d (s.at o)
    if (s.bytes o image.length).map (BitVec.ofNat 8) = image then some (o + image.length) else none

/-- **The offset reached when the directives `ds` are laid over the section `s` from the offset `o`**, one after
the other, or `none` when one of them is not what the section holds at its place. -/
def walk [Labels] (s : Section) : Nat → Program → Option Nat
  | o, [] => some o
  | o, d :: ds => (step s o d).bind fun o' => walk s o' ds

/-- **The directives `ds` are what the section `s` holds from the offset `o` to the offset `o'`, with the labels
`L`**: laid over the section one after the other from `o`, each is what the section holds at its place, and the
last ends at `o'`. -/
def Holds (L : Labels) (s : Section) (o : Nat) (ds : Program) (o' : Nat) : Prop :=
  @walk L s o ds = some o'

instance (L : Labels) (s : Section) (o : Nat) (ds : Program) (o' : Nat) : Decidable (Holds L s o ds o') :=
  inferInstanceAs (Decidable (@walk L s o ds = some o'))

theorem walk_append [Labels] (s : Section) (o : Nat) (ds es : Program) :
    walk s o (ds ++ es) = (walk s o ds).bind fun o' => walk s o' es := by
  induction ds generalizing o with
  | nil => rfl
  | cons d ds ih =>
    show (step s o d).bind (fun o' => walk s o' (ds ++ es)) =
      ((step s o d).bind fun o' => walk s o' ds).bind fun o' => walk s o' es
    cases step s o d with
    | none => rfl
    | some o' => exact ih o'

/-- Two parts that follow each other in the section make one part. -/
theorem Holds.append {L : Labels} {s : Section} {o o' o'' : Nat} {ds es : Program}
    (h₁ : Holds L s o ds o') (h₂ : Holds L s o' es o'') : Holds L s o (ds ++ es) o'' := by
  unfold Holds at *
  rw [walk_append, h₁]
  exact h₂

/-- A filling directive of Kraken's: `.align`, `.nop`, `.nops`. How many bytes the first two take is the layout's choice
and the bytes are no part of the directive, so `step` takes none of them. -/
def isFill : Directive → Bool
  | .align _ _ => true
  | .nop _ => true
  | .nops _ => true
  | _ => false

/-- A directive that the section holds is no filling directive. -/
theorem step_isFill [Labels] {s : Section} {o o' : Nat} {d : Directive} (h : step s o d = some o') :
    isFill d = false := by
  cases d with
  | align _ _ => exact nomatch h
  | nop _ => exact nomatch h
  | nops _ => exact nomatch h
  | _ => rfl

/-! ## The two kinds of parts -/

/-- A directive of a code part: an instruction or a label. -/
def isCodeDir : Directive → Bool
  | .instr _ => true
  | .label _ => true
  | _ => false

/-- A directive of a table part: a label, or a byte array or a word that holds a number, of at most `chunkBytes`
bytes. -/
def isTableDir : Directive → Bool
  | .label _ => true
  | .byteArray arr => decide (arr.size ≤ chunkBytes)
  | .word n (.int64 _) => decide (n ≤ chunkBytes)
  | _ => false

end Doppio.Bytes
