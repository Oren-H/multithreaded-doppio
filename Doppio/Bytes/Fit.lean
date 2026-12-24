module

public import Doppio.Bytes.Walk

open Kraken.X64

/-!
# An instruction of the text against the bytes of the section, in few steps

`step` (`Doppio/Bytes/Walk.lean`) decodes the bytes at an offset (`decode`), replaces the labels of the text's instruction
by their addresses (`resolve`) and asks whether the two are EQUAL. That is what the theorems say. Lean's kernel needs
thousands of steps for one instruction that way: `decode` works on a list of bytes and measures its length, and the
equality of two instructions is decided through the whole of Kraken's syntax. `fit` does both at once on numbers: it
reads the bytes from one number, in the decoder's order, and compares each field with the text's instruction as a
number. `fit_sound` proves that where `fit` finds a length, `decode` reads an instruction of that length and it is the
text's (`resolve`). Nothing here is a part of what a reader has to trust: the decoder stays the one of
`Doppio/Bytes/Decode.lean`.

* `Raw`: an instruction as the bytes spell it, with registers, conditions and constants as numbers; `Raw.decoded`: the
  instruction of the decoder that it stands for.
* `modrmN`, `immN`, `rowN`, `row0FN`, `readN`: `modrm`, `imm`, `row`, `row0F` and `decode` on a number. Each hands what it
  read to a continuation `ret`; the answer 0 means: not an instruction of the table, or not the text's.
* `isRaw`: a text's instruction against a `Raw`.
-/

@[expose] public section

set_option linter.constructorNameAsVariable false

namespace Doppio.Bytes

open Kraken (Labels label? label!)

theorem beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-! ## Instructions with numbers in the place of names -/

/-- The number of a register in an encoding. -/
def regEnc : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

theorem reg64_enc (r : Reg64) : reg64 (regEnc r) = r := by cases r <;> rfl

theorem regEnc_lt (r : Reg64) : regEnc r < 16 := by cases r <;> decide

/-- The number of a condition. -/
def condEnc : CondCode → Nat
  | .o => 0 | .no => 1 | .c => 2 | .nc => 3 | .z => 4 | .nz => 5 | .be => 6 | .a => 7
  | .s => 8 | .ns => 9 | .p => 10 | .np => 11 | .l => 12 | .ge => 13 | .le => 14 | .g => 15

theorem cond_enc (c : CondCode) : cond (condEnc c) = c := by cases c <;> rfl

/-- The number of a width. -/
def widthEnc : Width → Nat
  | .W8 => 0 | .W16 => 1 | .W32 => 2 | .W64 => 3

theorem widthEnc_inj {a b : Width} (h : Nat.beq (widthEnc a) (widthEnc b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- An r/m operand: a register, or base, index with scale, and displacement of an address. -/
inductive RawRM where
  | reg (n : Nat)
  | mem (base idx disp : Nat)

/-- The base of an address: 16 is none, 17 is `rip`. -/
def baseOf (n : Nat) : Option RegOrRip :=
  if n = 16 then none else if n = 17 then some .rip else some (.reg (reg64 n))

/-- The index of an address: 0 is none. -/
def idxOf : Nat → Option AddrIndex
  | 0 => none
  | n + 1 => some ⟨reg64 (n / 4), scale (n % 4)⟩

def RawRM.rm : RawRM → RM
  | .reg n => .reg n
  | .mem b i d => .mem ⟨baseOf b, idxOf i, .int64 (Int64.ofNat d)⟩

/-- A source operand. -/
inductive RawSrc where
  | rm (m : RawRM)
  | imm (v : Nat)

def RawSrc.operand (p : Prefixes) (w : Width) : RawSrc → Operand w
  | .rm m => .regOrMem (rmAt p w m.rm)
  | .imm v => .imm (.int64 (Int64.ofNat v))

/-- **An instruction as the bytes spell it.** In `two`, `k` is 0 to 7 for the eight binary operations of `binop`, 8 for
`mov`, 9 for `test`; in `one` 0 to 6 for `pop inc dec neg not mul div`; in the shifts 4 for `shl`, 5 for `shr`, 7 for `sar`; in
`rel` 0 for `jmp`, 1 for `call`. -/
inductive Raw where
  | two (k : Nat) (d : RawRM) (s : RawSrc)
  | one (k : Nat) (d : RawRM)
  | push (s : RawSrc)
  | setcc (cc : Nat) (d : RawRM)
  | cmov (cc r : Nat) (s : RawRM)
  | movzx (v : Width) (r : Nat) (s : RawRM)
  | movsx (v : Width) (r : Nat) (s : RawRM)
  | lea (r base idx disp : Nat)
  | imul2 (r : Nat) (s : RawRM)
  | imul3 (r : Nat) (s : RawRM) (v : Nat)
  | shiftImm (k : Nat) (d : RawRM) (v : Nat)
  | shiftCl (k : Nat) (d : RawRM)
  | bswap (r : Nat)
  | bsr (r : Nat) (s : RawRM)
  | xchg (d : RawRM) (r : Nat)
  | prefetcht0 (base idx disp : Nat)
  | rel (k d : Nat)
  | ret
  | jcc (cc d : Nat)

/-- The operation of a `two`. -/
def twoOp {w : Width} (k : Nat) : RegOrMem w → Operand w → Operation w :=
  if k = 8 then .mov else if k = 9 then .test else binop k

/-- The operation of a `one`. -/
def oneOp {w : Width} (k : Nat) : RegOrMem w → Operation w :=
  match k with
  | 0 => .pop | 1 => .inc | 2 => .dec | 3 => .neg | 4 => .not | 5 => .mul | _ => .div

/-- The operation of a shift. -/
def shiftOp {w : Width} (k : Nat) : RegOrMem w → ShiftCountExpr → Operation w :=
  if k = 4 then .shl else if k = 5 then .shr else .sar

/-- The operation of a relative jump or call. -/
def relOp {w : Width} (k : Nat) : RelRegOrMem → Operation w := if k = 0 then .jmp else .call

/-- **The instruction of the decoder** that a `Raw` stands for, with the prefixes `p`, at the width `w`. -/
def Raw.decoded (p : Prefixes) (w : Width) : Raw → Decoded
  | .two k d s => .instr (.regular .W64 w (twoOp k (rmAt p w d.rm) (s.operand p w)))
  | .one k d => .instr (.regular .W64 w (oneOp k (rmAt p w d.rm)))
  | .push s => .instr (.regular .W64 w (.push (s.operand p w)))
  | .setcc cc d => .instr (.regular .W64 w (.setcc (cond cc) (rmAt p w d.rm)))
  | .cmov cc r s => .instr (.regular .W64 w (.cmovcc (cond cc) (reg p w r) (rmAt p w s.rm)))
  | .movzx v r s => .instr (.regular .W64 w (.movzx (.reg (reg p w r)) (rmAt p v s.rm)))
  | .movsx v r s => .instr (.regular .W64 w (.movsx (.reg (reg p w r)) (rmAt p v s.rm)))
  | .lea r b i d => .instr (.regular .W64 w (.lea (reg p w r) ⟨baseOf b, idxOf i, .int64 (Int64.ofNat d)⟩))
  | .imul2 r s => .instr (.regular .W64 w (.imul none (.reg (reg p w r)) (.regOrMem (rmAt p w s.rm))))
  | .imul3 r s v =>
    .instr (.regular .W64 w (.imul (some (.reg (reg p w r))) (rmAt p w s.rm) (.imm (.int64 (Int64.ofNat v)))))
  | .shiftImm k d v =>
    .instr (.regular .W64 w (shiftOp k (rmAt p w d.rm) (.imm8 (.int64 (Int64.ofNat v)))))
  | .shiftCl k d => .instr (.regular .W64 w (shiftOp k (rmAt p w d.rm) .cl))
  | .bswap r => .instr (.regular .W64 w (.bswap (reg p w r)))
  | .bsr r s => .instr (.regular .W64 w (.bsr (reg p w r) (rmAt p w s.rm)))
  | .xchg d r => .instr (.regular .W64 w (.xchg (rmAt p w d.rm) (reg p w r)))
  | .prefetcht0 b i d => .instr (.regular .W64 w (.prefetch .t0 ⟨baseOf b, idxOf i, .int64 (Int64.ofNat d)⟩))
  | .rel k d =>
    .instr (.regular .W64 w (relOp k (.rel (.int64 (Int64.ofNat d)))))
  | .ret => .instr (.regular .W64 w .ret)
  | .jcc cc d => .jcc (cond cc) (Int64.ofNat d)

/-! ## The text's side -/

section Text

variable [Labels] (pf : Prefixes) (lo hi : Nat)

/-- The addresses that an instruction takes. -/
abbrev span : Std.Rco Int64 := ⟨Int64.ofNat lo, Int64.ofNat hi⟩

/-- The address of a label, as a number. -/
def labelNat (l : Kraken.Label) : Nat := (label! l).toBitVec.toNat

/-- The value of a constant, as a number below `2 ^ 64`. -/
def constNat : ConstExpr → Nat
  | .int64 v => v.toBitVec.toNat
  | .label l => labelNat l
  | .sub (.label l) .after_current_instruction =>
    Nat.mod (Nat.add (Nat.sub 18446744073709551616 (Nat.mod hi 18446744073709551616)) (labelNat l)) 18446744073709551616
  | e => (e.interp! (span lo hi)).toBitVec.toNat

omit [Labels] in
theorem ofNat_toNat (n : Nat) : (Int64.ofNat n).toBitVec.toNat = n % 2 ^ 64 := by
  show (BitVec.ofNat 64 n).toNat = _
  exact BitVec.toNat_ofNat _ _

omit [Labels] in
theorem int64_ext {a b : Int64} (h : a.toBitVec.toNat = b.toBitVec.toNat) : a = b :=
  Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)

theorem constNat_eq (e : ConstExpr) : constNat lo hi e = (e.interp! (span lo hi)).toBitVec.toNat := by
  unfold constNat
  split
  · rfl
  · rfl
  · rename_i l
    show _ = (label! l - Int64.ofNat hi).toBitVec.toNat
    rw [Int64.toBitVec_sub, BitVec.toNat_sub, ofNat_toNat]
    rfl
  · rfl

theorem const_ok {e : ConstExpr} {v : Nat} (h : Nat.beq (constNat lo hi e) v = true) :
    numConst (span lo hi) e = .int64 (Int64.ofNat v) := by
  have h := beq_eq h
  rw [constNat_eq] at h
  rw [numConst]
  congr 1
  apply int64_ext
  rw [ofNat_toNat, ← h]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

/-- `2 ^ w.bits`. -/
def widthMod : Width → Nat
  | .W8 => 256 | .W16 => 65536 | .W32 => 4294967296 | .W64 => 18446744073709551616

omit [Labels] in
theorem widthMod_eq (w : Width) : widthMod w = 2 ^ w.bits := by cases w <;> rfl

theorem imm_ok {w : Width} {e : ConstExpr} {v : Nat} (h : Nat.beq (Nat.mod (constNat lo hi e) (widthMod w)) v = true) :
    numImm (span lo hi) w e = .int64 (Int64.ofNat v) := by
  have h : constNat lo hi e % widthMod w = v := beq_eq h
  rw [constNat_eq, widthMod_eq] at h
  rw [numImm, h]

/-- The register `r` has the number `n`, with the prefixes `pf`. -/
def isReg {w : Width} (r : Reg w) (n : Nat) : Bool :=
  match r with
  | .low r v =>
    match v with
    | .W8 =>
      bif pf.rex then Nat.beq (regEnc r) n
      else bif Nat.beq (Nat.div (regEnc r) 4) 1 then false else Nat.beq (regEnc r) n
    | _ => Nat.beq (regEnc r) n
  | .ah => bif pf.rex then false else Nat.beq 4 n
  | .ch => bif pf.rex then false else Nat.beq 5 n
  | .dh => bif pf.rex then false else Nat.beq 6 n
  | .bh => bif pf.rex then false else Nat.beq 7 n

omit [Labels] in
theorem reg_ok {w : Width} {r : Reg w} {n : Nat} (h : isReg pf r n = true) : reg pf w n = r := by
  cases r with
  | low r =>
    cases w with
    | W8 =>
      simp only [isReg] at h
      cases hx : pf.rex <;> rw [hx] at h
      · cases hd : Nat.beq (Nat.div (regEnc r) 4) 1 <;> rw [hd] at h
        · obtain rfl := beq_eq h
          simp only [reg, hx, Bool.false_eq_true, ↓reduceIte]
          cases r <;> first | rfl | exact absurd hd (by decide)
        · cases h
      · obtain rfl := beq_eq h
        simp only [reg, hx, ↓reduceIte, reg64_enc]
    | _ =>
      obtain rfl := beq_eq h
      simp only [reg, reg64_enc]
  | _ =>
    simp only [isReg] at h
    cases hx : pf.rex <;> rw [hx] at h
    · obtain rfl := beq_eq h
      simp only [reg, hx, Bool.false_eq_true, ↓reduceIte]
    · cases h

def baseEnc : Option RegOrRip → Nat
  | none => 16
  | some b => match b with
    | .reg r => regEnc r
    | .rip => 17

def idxEnc : Option AddrIndex → Nat
  | none => 0
  | some x => match x with
    | ⟨r, s⟩ => Nat.succ (Nat.add (Nat.mul 4 (regEnc r)) (widthEnc s))

omit [Labels] in
theorem baseOf_enc (b : Option RegOrRip) : baseOf (baseEnc b) = b := by
  rcases b with _ | (r | _)
  · rfl
  · cases r <;> rfl
  · rfl

omit [Labels] in
theorem idxOf_enc (i : Option AddrIndex) : idxOf (idxEnc i) = i := by
  rcases i with _ | ⟨r, s⟩
  · rfl
  · cases r <;> cases s <;> rfl

def isAddr (a : AddrExpr) (b i d : Nat) : Bool :=
  match a with
  | ⟨b', i', d'⟩ =>
    bif Nat.beq (baseEnc b') b then bif Nat.beq (idxEnc i') i then Nat.beq (constNat lo hi d') d else false else false

theorem addr_ok {a : AddrExpr} {b i d : Nat} (h : isAddr lo hi a b i d = true) :
    numAddr (span lo hi) a = ⟨baseOf b, idxOf i, .int64 (Int64.ofNat d)⟩ := by
  obtain ⟨b', i', d'⟩ := a
  simp only [isAddr, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl := beq_eq h1
  obtain rfl := beq_eq h2
  simp only [numAddr, baseOf_enc, idxOf_enc, const_ok lo hi h3]

def isRM {w : Width} (a : RegOrMem w) (m : RawRM) : Bool :=
  match a with
  | .reg r => match m with
    | .reg n => isReg pf r n
    | _ => false
  | .mem a => match m with
    | .mem b i d => isAddr lo hi a b i d
    | _ => false

theorem rm_ok {w : Width} {a : RegOrMem w} {m : RawRM} (h : isRM pf lo hi a m = true) :
    numRM (span lo hi) a = rmAt pf w m.rm := by
  cases a <;> cases m <;> try cases h
  · rw [numRM, RawRM.rm, rmAt, reg_ok pf h]
  · rw [numRM, RawRM.rm, rmAt, addr_ok lo hi h]

def isSrc {w : Width} (a : Operand w) (s : RawSrc) : Bool :=
  match a with
  | .regOrMem a => match s with
    | .rm m => isRM pf lo hi a m
    | _ => false
  | .imm e => match s with
    | .imm v => Nat.beq (Nat.mod (constNat lo hi e) (widthMod w)) v
    | _ => false

theorem src_ok {w : Width} {a : Operand w} {s : RawSrc} (h : isSrc pf lo hi a s = true) :
    numOperand (span lo hi) a = s.operand pf w := by
  cases a <;> cases s <;> try cases h
  · rw [numOperand, RawSrc.operand, rm_ok pf lo hi h]
  · rw [numOperand, RawSrc.operand, imm_ok lo hi h]

def isTwo {w : Width} (k : Nat) (d : RegOrMem w) (s : Operand w) (r : Raw) : Bool :=
  match r with
  | .two k' d' s' => bif Nat.beq k k' then bif isRM pf lo hi d d' then isSrc pf lo hi s s' else false else false
  | _ => false

theorem two_ok {w : Width} {k : Nat} {d : RegOrMem w} {s : Operand w} {r : Raw} (h : isTwo pf lo hi k d s r = true) :
    r.decoded pf w =
      .instr (.regular .W64 w (twoOp k (numRM (span lo hi) d) (numOperand (span lo hi) s))) := by
  cases r <;> try cases h
  simp only [isTwo, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl := beq_eq h1
  rw [Raw.decoded, rm_ok pf lo hi h2, src_ok pf lo hi h3]

def isOne {w : Width} (k : Nat) (d : RegOrMem w) (r : Raw) : Bool :=
  match r with
  | .one k' d' => bif Nat.beq k k' then isRM pf lo hi d d' else false
  | _ => false

theorem one_ok {w : Width} {k : Nat} {d : RegOrMem w} {r : Raw} (h : isOne pf lo hi k d r = true) :
    r.decoded pf w = .instr (.regular .W64 w (oneOp k (numRM (span lo hi) d))) := by
  cases r <;> try cases h
  simp only [isOne, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain rfl := beq_eq h1
  rw [Raw.decoded, rm_ok pf lo hi h2]

def isShift {w : Width} (k : Nat) (d : RegOrMem w) (c : ShiftCountExpr) (r : Raw) : Bool :=
  match c with
  | .imm8 e => match r with
    | .shiftImm k' d' v =>
      bif Nat.beq k k' then bif isRM pf lo hi d d' then Nat.beq (Nat.mod (constNat lo hi e) 256) v else false else false
    | _ => false
  | .cl => match r with
    | .shiftCl k' d' => bif Nat.beq k k' then isRM pf lo hi d d' else false
    | _ => false

theorem shift_ok {w : Width} {k : Nat} {d : RegOrMem w} {c : ShiftCountExpr} {r : Raw}
    (h : isShift pf lo hi k d c r = true) : r.decoded pf w =
      .instr (.regular .W64 w (shiftOp k (numRM (span lo hi) d) (numCount (span lo hi) c))) := by
  cases c with
  | imm8 e =>
    cases r <;> try cases h
    simp only [isShift, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain rfl := beq_eq h1
    rw [Raw.decoded, rm_ok pf lo hi h2, numCount, imm_ok (w := .W8) lo hi h3]
  | cl =>
    cases r <;> try cases h
    simp only [isShift, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := beq_eq h1
    rw [Raw.decoded, rm_ok pf lo hi h2, numCount]

def isRel (k : Nat) (t : RelRegOrMem) (r : Raw) : Bool :=
  match t with
  | .rel e => match r with
    | .rel k' d => bif Nat.beq k k' then Nat.beq (constNat lo hi e) d else false
    | _ => false
  | _ => false

/-- **An operation of the text against what the bytes spell.** -/
def isOp {w : Width} (op : Operation w) (r : Raw) : Bool :=
  match op with
  | .mov d s => isTwo pf lo hi 8 d s r
  | .test d s => isTwo pf lo hi 9 d s r
  | .add d s => isTwo pf lo hi 0 d s r
  | .or d s => isTwo pf lo hi 1 d s r
  | .adc d s => isTwo pf lo hi 2 d s r
  | .sbb d s => isTwo pf lo hi 3 d s r
  | .and d s => isTwo pf lo hi 4 d s r
  | .sub d s => isTwo pf lo hi 5 d s r
  | .xor d s => isTwo pf lo hi 6 d s r
  | .cmp d s => isTwo pf lo hi 7 d s r
  | .pop d => isOne pf lo hi 0 d r
  | .inc d => isOne pf lo hi 1 d r
  | .dec d => isOne pf lo hi 2 d r
  | .neg d => isOne pf lo hi 3 d r
  | .not d => isOne pf lo hi 4 d r
  | .mul d => isOne pf lo hi 5 d r
  | .div d => isOne pf lo hi 6 d r
  | .shl d c => isShift pf lo hi 4 d c r
  | .shr d c => isShift pf lo hi 5 d c r
  | .sar d c => isShift pf lo hi 7 d c r
  | .jmp t => isRel lo hi 0 t r
  | .call t => isRel lo hi 1 t r
  | .push s => match r with
    | .push s' => isSrc pf lo hi s s'
    | _ => false
  | .setcc cc d => match r with
    | .setcc cc' d' => bif Nat.beq (condEnc cc) cc' then isRM pf lo hi d d' else false
    | _ => false
  | .cmovcc cc d s => match r with
    | .cmov cc' d' s' =>
      bif Nat.beq (condEnc cc) cc' then bif isReg pf d d' then isRM pf lo hi s s' else false else false
    | _ => false
  | @Operation.movzx _ v d s => match r with
    | .movzx v' d' s' =>
      bif Nat.beq (widthEnc v) (widthEnc v') then bif isRM pf lo hi d (.reg d') then isRM pf lo hi s s' else false
      else false
    | _ => false
  | @Operation.movsx _ v d s => match r with
    | .movsx v' d' s' =>
      bif Nat.beq (widthEnc v) (widthEnc v') then bif isRM pf lo hi d (.reg d') then isRM pf lo hi s s' else false
      else false
    | _ => false
  | .lea d a => match r with
    | .lea d' b i v => bif isReg pf d d' then isAddr lo hi a b i v else false
    | _ => false
  | .imul d s t => match d with
    | none => match r with
      | .imul2 s' t' => bif isRM pf lo hi s (.reg s') then isSrc pf lo hi t (.rm t') else false
      | _ => false
    | some d => match r with
      | .imul3 d' s' v =>
        bif isRM pf lo hi d (.reg d') then bif isRM pf lo hi s s' then isSrc pf lo hi t (.imm v) else false else false
      | _ => false
  | .bswap r' => match r with
    | .bswap n => isReg pf r' n
    | _ => false
  | .bsr d s => match r with
    | .bsr d' s' => bif isReg pf d d' then isRM pf lo hi s s' else false
    | _ => false
  | .xchg d s => match r with
    | .xchg d' s' => bif isRM pf lo hi d d' then isReg pf s s' else false
    | _ => false
  | .prefetch .t0 a => match r with
    | .prefetcht0 b i v => isAddr lo hi a b i v
    | _ => false
  | .ret => match r with
    | .ret => true
    | _ => false
  | .jcc cc l => match r with
    | .jcc cc' d =>
      bif Nat.beq (condEnc cc) cc' then bif Nat.beq (widthEnc w) 3 then
        Nat.beq (labelNat l) (Nat.mod (Nat.add hi d) 18446744073709551616) else false else false
    | _ => false
  | _ => false

theorem resolve_two {w : Width} {k : Nat} {d : RegOrMem w} {s : Operand w} {r : Raw} {op : Operation w}
    (h : isTwo pf lo hi k d s r = true)
    (ho : resolve (span lo hi) (.regular .W64 w op) =
      some (.instr (.regular .W64 w (twoOp k (numRM (span lo hi) d) (numOperand (span lo hi) s))))) :
    resolve (span lo hi) (.regular .W64 w op) = some (r.decoded pf w) := by
  rw [two_ok pf lo hi h, ho]

theorem resolve_one {w : Width} {k : Nat} {d : RegOrMem w} {r : Raw} {op : Operation w}
    (h : isOne pf lo hi k d r = true)
    (ho : resolve (span lo hi) (.regular .W64 w op) =
      some (.instr (.regular .W64 w (oneOp k (numRM (span lo hi) d))))) :
    resolve (span lo hi) (.regular .W64 w op) = some (r.decoded pf w) := by
  rw [one_ok pf lo hi h, ho]

/-- **What `isOp` finds equal is equal.** -/
theorem op_ok {w : Width} {op : Operation w} {r : Raw} (h : isOp pf lo hi op r = true) :
    resolve (span lo hi) (.regular .W64 w op) = some (r.decoded pf w) := by
  cases op
  case mov | test | add | or | adc | sbb | and | sub | xor | cmp => exact resolve_two pf lo hi h rfl
  case pop | inc | dec | neg | not | mul | div => exact resolve_one pf lo hi h rfl
  case shl | shr | sar => rw [shift_ok pf lo hi h]; rfl
  case jmp t | call t =>
    cases t <;> try cases h
    cases r <;> try cases h
    simp only [isOp, isRel, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := beq_eq h1
    simp only [resolve, ↓reduceIte, numOperation, const_ok lo hi h2, Raw.decoded, Option.map_some]
    rfl
  case push s =>
    cases r <;> try cases h
    simp only [resolve, ↓reduceIte, numOperation, src_ok pf lo hi h, Raw.decoded, Option.map_some]
  case ret =>
    cases r <;> try cases h
    rfl
  case bswap =>
    cases r <;> try cases h
    simp only [resolve, ↓reduceIte, numOperation, reg_ok pf h, Raw.decoded, Option.map_some]
  case setcc cc d =>
    cases r <;> try cases h
    simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := beq_eq h1
    simp only [resolve, ↓reduceIte, numOperation, rm_ok pf lo hi h2, cond_enc, Raw.decoded, Option.map_some]
  case cmovcc cc d s =>
    cases r <;> try cases h
    simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain rfl := beq_eq h1
    simp only [resolve, ↓reduceIte, numOperation, reg_ok pf h2, rm_ok pf lo hi h3, cond_enc, Raw.decoded, Option.map_some]
  case movzx v d s =>
    cases r <;> try cases h
    simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain rfl := widthEnc_inj h1
    simp only [resolve, ↓reduceIte, numOperation, rm_ok pf lo hi h2, rm_ok pf lo hi h3, Raw.decoded, Option.map_some]
    rfl
  case movsx v d s =>
    cases r <;> try cases h
    simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain rfl := widthEnc_inj h1
    simp only [resolve, ↓reduceIte, numOperation, rm_ok pf lo hi h2, rm_ok pf lo hi h3, Raw.decoded, Option.map_some]
    rfl
  case lea d a =>
    cases r <;> try cases h
    simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [resolve, ↓reduceIte, numOperation, reg_ok pf h1, addr_ok lo hi h2, Raw.decoded, Option.map_some]
  case imul d s t =>
    cases d with
    | none =>
      cases r <;> try cases h
      simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [resolve, ↓reduceIte, numOperation, rm_ok pf lo hi h1, src_ok pf lo hi h2, Raw.decoded, Option.map_some,
        Option.map_none]
      rfl
    | some d =>
      cases r <;> try cases h
      simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [resolve, ↓reduceIte, numOperation, rm_ok pf lo hi h1, rm_ok pf lo hi h2, src_ok pf lo hi h3,
        Raw.decoded, Option.map_some]
      rfl
  case bsr d s =>
    cases r <;> try cases h
    simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [resolve, ↓reduceIte, numOperation, reg_ok pf h1, rm_ok pf lo hi h2, Raw.decoded, Option.map_some]
  case xchg d s =>
    cases r <;> try cases h
    simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [resolve, ↓reduceIte, numOperation, rm_ok pf lo hi h1, reg_ok pf h2, Raw.decoded, Option.map_some]
  case prefetch t a =>
    cases t <;> try cases h
    cases r <;> try cases h
    simp only [isOp] at h
    simp only [resolve, ↓reduceIte, numOperation, addr_ok lo hi h, Raw.decoded, Option.map_some]
  case jcc cc l =>
    cases r <;> try cases h
    rename_i cc' d
    simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain rfl := beq_eq h1
    obtain rfl := widthEnc_inj (b := .W64) h2
    have h3 : (label! l).toBitVec.toNat = (hi + d) % 18446744073709551616 := beq_eq h3
    have hd : label! l - (span lo hi).upper = Int64.ofNat d := by
      apply int64_ext
      show (label! l - Int64.ofNat hi).toBitVec.toNat = _
      rw [Int64.toBitVec_sub, BitVec.toNat_sub, ofNat_toNat, ofNat_toNat, h3]
      omega
    simp only [resolve, ↓reduceIte, hd, Raw.decoded, cond_enc]
  all_goals cases h

end Text

/-! ## The bytes' side -/

theorem leBytes_succ (n M : Nat) : leBytes (n + 1) M = Nat.mod M 256 :: leBytes n (Nat.div M 256) := rfl

/-- The first `n` bytes of `M`, as a number. -/
def lowN (n M : Nat) : Nat := Nat.mod M (Nat.pow 256 n)

theorem num_leBytes : ∀ (n k M : Nat), num n (leBytes (n + k) M) = some (lowN n M, leBytes k (Nat.div M (Nat.pow 256 n)))
  | 0, k, M => by
    simp only [num, lowN, Nat.zero_add]
    congr 2
    · exact (Nat.mod_one M).symm
    · congr 1
      exact (Nat.div_one M).symm
  | n + 1, k, M => by
    rw [show n + 1 + k = (n + k) + 1 by omega, leBytes_succ, num, num_leBytes n k, Option.map_some]
    have h1 : M % 256 + 256 * (M / 256 % 256 ^ n) = M % 256 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    have h2 : M / 256 / 256 ^ n = M / 256 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256]
    show some (M % 256 + 256 * (M / 256 % 256 ^ n), leBytes k (M / 256 / 256 ^ n)) = _
    rw [h1, h2]
    rfl

/-- A number `v` of `n` bytes read as signed, modulo `m`. -/
def signedN (n m v : Nat) : Nat :=
  bif Nat.ble (Nat.div (Nat.pow 256 n) 2) v then Nat.sub (Nat.add v m) (Nat.pow 256 n) else v

theorem signedN_eq {n : Nat} (hn : 0 < n) (bits v : Nat) : signed n bits v = signedN n (2 ^ bits) v := by
  have e : 256 ^ n / 2 = 2 ^ (8 * n - 1) := by
    have : (256 : Nat) ^ n = 2 ^ (8 * n - 1) * 2 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_succ]
      congr 1
      omega
    rw [this, Nat.mul_div_cancel _ (by decide)]
  have e2 : (2 : Nat) ^ (8 * n) = 256 ^ n := by rw [Nat.pow_mul]
  show (if v < 2 ^ (8 * n - 1) then v else v + 2 ^ bits - 2 ^ (8 * n)) =
    bif Nat.ble (256 ^ n / 2) v then v + 2 ^ bits - 256 ^ n else v
  rw [e, e2]
  by_cases h : v < 2 ^ (8 * n - 1)
  · rw [ite_eq_left h, show Nat.ble (2 ^ (8 * n - 1)) v = false from by
      rw [Bool.eq_false_iff]
      exact fun hb => by have := Nat.le_of_ble_eq_true hb; omega]
    rfl
  · rw [ite_eq_right h, show Nat.ble (2 ^ (8 * n - 1)) v = true from Nat.ble_eq_true_of_le (by omega)]
    rfl

/-- `rel`, on the number `M` of the bytes. -/
def relN (n M : Nat) : Nat := signedN n 18446744073709551616 (lowN n M)

theorem rel_leBytes {n : Nat} (hn : 0 < n) (k M : Nat) :
    rel n (leBytes (n + k) M) = some (Int64.ofNat (relN n M), leBytes k (Nat.div M (Nat.pow 256 n))) := by
  rw [rel, num_leBytes, Option.map_some]
  show some (Int64.ofNat (signed n 64 _), _) = _
  rw [signedN_eq hn]
  rfl

/-- `imm`, on the number `M` of the bytes. -/
def immN (n : Nat) (w : Width) (M : Nat) : Nat := signedN n (widthMod w) (lowN n M)

theorem imm_leBytes {n : Nat} (hn : 0 < n) (w : Width) (k M : Nat) :
    imm n w (leBytes (n + k) M) = some (.int64 (Int64.ofNat (immN n w M)), leBytes k (Nat.div M (Nat.pow 256 n))) := by
  rw [imm, num_leBytes, Option.map_some]
  show some (ConstExpr.int64 (Int64.ofNat (signed n w.bits _)), _) = _
  rw [signedN_eq hn, ← widthMod_eq]
  rfl

/-- **`modrm`, on the number `M` of the bytes**, of which `c` were taken before: the register field, the r/m operand, the
count and the number after them go to `ret`. -/
def modrmN (p : Prefixes) (c M : Nat) (ret : Nat → RawRM → Nat → Nat → Nat) : Nat :=
  let m := Nat.mod M 256
  let r := Nat.add (Nat.mod (Nat.div m 8) 8) p.r
  bif Nat.ble 192 m then ret r (.reg (Nat.add (Nat.mod m 8) p.b)) (Nat.add c 1) (Nat.div M 256)
  else bif Nat.beq (Nat.mod m 8) 4 then
    let s := Nat.mod (Nat.div M 256) 256
    let index := Nat.add (Nat.mod (Nat.div s 8) 8) p.x
    let i := bif Nat.beq index 4 then 0 else Nat.succ (Nat.add (Nat.mul 4 index) (Nat.div s 64))
    bif Nat.ble 64 m then
      bif Nat.ble 128 m then
        ret r (.mem (Nat.add (Nat.mod s 8) p.b) i (relN 4 (Nat.div M 65536))) (Nat.add c 6)
          (Nat.div M 281474976710656)
      else ret r (.mem (Nat.add (Nat.mod s 8) p.b) i (relN 1 (Nat.div M 65536))) (Nat.add c 3) (Nat.div M 16777216)
    else bif Nat.beq (Nat.mod s 8) 5 then
      ret r (.mem 16 i (relN 4 (Nat.div M 65536))) (Nat.add c 6) (Nat.div M 281474976710656)
    else ret r (.mem (Nat.add (Nat.mod s 8) p.b) i 0) (Nat.add c 2) (Nat.div M 65536)
  else bif Nat.ble 64 m then
    bif Nat.ble 128 m then
      ret r (.mem (Nat.add (Nat.mod m 8) p.b) 0 (relN 4 (Nat.div M 256))) (Nat.add c 5) (Nat.div M 1099511627776)
    else ret r (.mem (Nat.add (Nat.mod m 8) p.b) 0 (relN 1 (Nat.div M 256))) (Nat.add c 2) (Nat.div M 65536)
  else bif Nat.beq (Nat.mod m 8) 5 then
    ret r (.mem 17 0 (relN 4 (Nat.div M 256))) (Nat.add c 5) (Nat.div M 1099511627776)
  else ret r (.mem (Nat.add (Nat.mod m 8) p.b) 0 0) (Nat.add c 1) (Nat.div M 256)

/-- The fields of the prefixes are what a REX byte holds. -/
structure Prefixes.Ok (p : Prefixes) : Prop where
  r : p.r = 0 ∨ p.r = 8
  x : p.x = 0 ∨ p.x = 8
  b : p.b = 0 ∨ p.b = 8

theorem baseOf_reg {n : Nat} (h : n < 16) : baseOf n = some (.reg (reg64 n)) := by
  rw [baseOf, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem idxOf_reg {i s : Nat} (h : s < 4) : idxOf (Nat.succ (Nat.add (Nat.mul 4 i) s)) = some ⟨reg64 i, scale s⟩ := by
  show some (AddrIndex.mk (reg64 ((4 * i + s) / 4)) (scale ((4 * i + s) % 4))) = _
  rw [show (4 * i + s) / 4 = i by omega, show (4 * i + s) % 4 = s by omega]

theorem idxOf_sib {i s : Nat} (h : s < 4) :
    idxOf (bif Nat.beq i 4 then 0 else Nat.succ (Nat.add (Nat.mul 4 i) s)) =
      if i = 4 then none else some ⟨reg64 i, scale s⟩ := by
  cases hi : Nat.beq i 4
  · rw [ite_eq_right (fun he => by rw [he] at hi; cases hi)]
    exact idxOf_reg h
  · rw [ite_eq_left (beq_eq hi)]
    rfl

theorem div_div (M a b c : Nat) (h : a * b = c) : Nat.div (Nat.div M a) b = Nat.div M c := by
  rw [← h]
  exact Nat.div_div_eq_div_mul M a b

/-- **What `modrmN` hands on is what `modrm` reads.** -/
theorem modrm_leBytes {p : Prefixes} (hp : p.Ok) {c M k v : Nat} {ret : Nat → RawRM → Nat → Nat → Nat}
    (h : modrmN p c M ret = v) : ∃ r m j M', modrm p (leBytes (6 + k) M) = some (r, m.rm, leBytes (6 + k - j) M') ∧
      j ≤ 6 ∧ ret r m (c + j) M' = v := by
  have hr4 : ∀ (k M : Nat), rel 4 (leBytes (4 + k) M) =
      some (Int64.ofNat (relN 4 M), leBytes k (Nat.div M 4294967296)) := fun k M => rel_leBytes (by decide) k M
  have hr1 : ∀ (k M : Nat), rel 1 (leBytes (1 + k) M) =
      some (Int64.ofNat (relN 1 M), leBytes k (Nat.div M 256)) := fun k M => rel_leBytes (by decide) k M
  have hr0 : ∀ bs : List Nat, rel 0 bs = some (Int64.ofNat 0, bs) := fun bs => rfl
  have hm : M % 256 < 256 := Nat.mod_lt _ (by decide)
  have hs : M / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb := hp.b
  have hx := hp.x
  rw [show 6 + k = (5 + k) + 1 by omega, leBytes_succ]
  unfold modrmN at h
  unfold modrm
  dsimp only at h ⊢
  generalize hme : Nat.mod M 256 = m at h ⊢
  have hm : m < 256 := hme ▸ hm
  cases h192 : Nat.ble 192 m <;> rw [h192] at h
  · have h192 : m < 192 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h192; cases h192
    have hmod3 : ¬ m / 64 = 3 := by omega
    rw [ite_eq_right hmod3]
    cases h4 : Nat.beq (Nat.mod m 8) 4 <;> rw [h4] at h
    · have h4 : ¬ m % 8 = 4 := fun he => by rw [show Nat.mod m 8 = 4 from he] at h4; cases h4
      rw [ite_eq_right h4]
      cases h64 : Nat.ble 64 m <;> rw [h64] at h
      · have h64 : m < 64 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h64; cases h64
        have h0 : m / 64 = 0 := by omega
        cases h5 : Nat.beq (Nat.mod m 8) 5 <;> rw [h5] at h
        · have h5 : ¬ m % 8 = 5 := fun he => by rw [show Nat.mod m 8 = 5 from he] at h5; cases h5
          refine ⟨_, _, 1, _, ?_, by omega, h⟩
          rw [ite_eq_right (fun hc => h5 hc.1), ite_eq_left h0, hr0, RawRM.rm, baseOf_reg (by show m % 8 + p.b < 16; omega)]
          rfl
        · have h5 : m % 8 = 5 := beq_eq h5
          refine ⟨_, _, 5, _, ?_, by omega, h⟩
          rw [ite_eq_left ⟨h5, h0⟩, show 5 + k = 4 + (1 + k) by omega, hr4, RawRM.rm, div_div _ _ _ 1099511627776 rfl]
          rw [show 4 + (1 + k) + 1 - 5 = 1 + k by omega]
          rfl
      · have h64 : 64 ≤ m := Nat.le_of_ble_eq_true h64
        have hn0 : ¬ m / 64 = 0 := by omega
        rw [ite_eq_right (fun hc => hn0 hc.2), ite_eq_right hn0]
        cases h128 : Nat.ble 128 m <;> rw [h128] at h
        · have h128 : m < 128 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h128; cases h128
          refine ⟨_, _, 2, _, ?_, by omega, h⟩
          rw [ite_eq_left (show m / 64 = 1 by omega), show 5 + k = 1 + (4 + k) by omega, hr1, RawRM.rm,
            baseOf_reg (by show m % 8 + p.b < 16; omega), div_div _ _ _ 65536 rfl,
            show 1 + (4 + k) + 1 - 2 = 4 + k by omega]
          rfl
        · have h128 : 128 ≤ m := Nat.le_of_ble_eq_true h128
          refine ⟨_, _, 5, _, ?_, by omega, h⟩
          rw [ite_eq_right (show ¬ m / 64 = 1 by omega), show 5 + k = 4 + (1 + k) by omega, hr4, RawRM.rm,
            baseOf_reg (by show m % 8 + p.b < 16; omega), div_div _ _ _ 1099511627776 rfl,
            show 4 + (1 + k) + 1 - 5 = 1 + k by omega]
          rfl
    · have h4 : m % 8 = 4 := beq_eq h4
      rw [ite_eq_left h4, show 5 + k = (4 + k) + 1 by omega, leBytes_succ]
      dsimp only
      generalize hse : Nat.mod (Nat.div M 256) 256 = s at h ⊢
      have hs : s < 256 := hse ▸ hs
      have hi := idxOf_sib (i := s / 8 % 8 + p.x) (s := s / 64) (by omega)
      cases h64 : Nat.ble 64 m <;> rw [h64] at h
      · have h64 : m < 64 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h64; cases h64
        have h0 : m / 64 = 0 := by omega
        cases h5 : Nat.beq (Nat.mod s 8) 5 <;> rw [h5] at h
        · have h5 : ¬ s % 8 = 5 := fun he => by rw [show Nat.mod s 8 = 5 from he] at h5; cases h5
          refine ⟨_, _, 2, _, ?_, by omega, h⟩
          rw [ite_eq_right (fun hc => h5 hc.1), ite_eq_left h0, hr0, RawRM.rm,
            baseOf_reg (by show s % 8 + p.b < 16; omega), div_div _ _ _ 65536 rfl, ← hi,
            show 4 + k + 1 + 1 - 2 = 4 + k by omega]
          rfl
        · have h5 : s % 8 = 5 := beq_eq h5
          refine ⟨_, _, 6, _, ?_, by omega, h⟩
          rw [ite_eq_left ⟨h5, h0⟩, hr4, RawRM.rm, div_div _ _ _ 65536 rfl, div_div _ _ _ 281474976710656 rfl, ← hi,
            show 4 + k + 1 + 1 - 6 = k by omega]
          rfl
      · have h64 : 64 ≤ m := Nat.le_of_ble_eq_true h64
        have hn0 : ¬ m / 64 = 0 := by omega
        rw [ite_eq_right (fun hc => hn0 hc.2), ite_eq_right hn0]
        cases h128 : Nat.ble 128 m <;> rw [h128] at h
        · have h128 : m < 128 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h128; cases h128
          refine ⟨_, _, 3, _, ?_, by omega, h⟩
          rw [ite_eq_left (show m / 64 = 1 by omega), show 4 + k = 1 + (3 + k) by omega, hr1, RawRM.rm,
            baseOf_reg (by show s % 8 + p.b < 16; omega), div_div _ _ _ 65536 rfl, div_div _ _ _ 16777216 rfl, ← hi,
            show 1 + (3 + k) + 1 + 1 - 3 = 3 + k by omega]
          rfl
        · have h128 : 128 ≤ m := Nat.le_of_ble_eq_true h128
          refine ⟨_, _, 6, _, ?_, by omega, h⟩
          rw [ite_eq_right (show ¬ m / 64 = 1 by omega), hr4, RawRM.rm,
            baseOf_reg (by show s % 8 + p.b < 16; omega), div_div _ _ _ 65536 rfl, div_div _ _ _ 281474976710656 rfl,
            ← hi, show 4 + k + 1 + 1 - 6 = k by omega]
          rfl
  · refine ⟨_, _, 1, _, ?_, by omega, h⟩
    have h3 : m / 64 = 3 := by have := Nat.le_of_ble_eq_true h192; omega
    rw [ite_eq_left h3]
    rfl

/-- **The one-byte opcodes that an instruction of a text can have** (`row`), on the number `M` of the bytes, of which `c`
were taken before. `v` is the width `Prefixes.width`, `z` the bytes of the immediate `Prefixes.immBytes`. The width, the
instruction and the count go to `ret`. The order of the tests is by how often an opcode occurs. -/
def rowN (p : Prefixes) (v : Width) (z op c M : Nat) (ret : Width → Raw → Nat → Nat) : Nat :=
  bif Nat.ble 128 op then
    bif Nat.ble 144 op then
      bif Nat.ble 192 op then
        bif Nat.beq op 0xE8 then ret .W64 (.rel 1 (relN 4 M)) (Nat.add c 4)
        else bif Nat.beq op 0xEB then ret .W64 (.rel 0 (relN 1 M)) (Nat.add c 1)
        else bif Nat.beq op 0xC3 then ret .W64 .ret c
        else bif Nat.beq op 0xC1 then modrmN p c M fun k m c M =>
          let k := Nat.mod k 8
          bif Nat.beq k 4 then ret v (.shiftImm 4 m (immN 1 .W8 M)) (Nat.add c 1)
          else bif Nat.beq k 5 then ret v (.shiftImm 5 m (immN 1 .W8 M)) (Nat.add c 1)
          else bif Nat.beq k 7 then ret v (.shiftImm 7 m (immN 1 .W8 M)) (Nat.add c 1) else 0
        else bif Nat.beq op 0xE9 then ret .W64 (.rel 0 (relN 4 M)) (Nat.add c 4)
        else bif Nat.beq op 0xC7 then modrmN p c M fun k m c M =>
          bif Nat.beq (Nat.mod k 8) 0 then ret v (.two 8 m (.imm (immN z v M))) (Nat.add c z) else 0
        else bif Nat.beq op 0xF7 then modrmN p c M fun k m c M =>
          let k := Nat.mod k 8
          bif Nat.beq k 0 then ret v (.two 9 m (.imm (immN z v M))) (Nat.add c z)
          else bif Nat.beq k 2 then ret v (.one 4 m) c
          else bif Nat.beq k 3 then ret v (.one 3 m) c
          else bif Nat.beq k 4 then ret v (.one 5 m) c
          else bif Nat.beq k 6 then ret v (.one 6 m) c else 0
        else bif Nat.beq op 0xFF then modrmN p c M fun k m c _ =>
          let k := Nat.mod k 8
          bif Nat.beq k 0 then ret v (.one 1 m) c
          else bif Nat.beq k 1 then ret v (.one 2 m) c
          else bif Nat.beq k 6 then ret .W64 (.push (.rm m)) c else 0
        else bif Nat.beq op 0xD3 then modrmN p c M fun k m c _ =>
          let k := Nat.mod k 8
          bif Nat.beq k 4 then ret v (.shiftCl 4 m) c else bif Nat.beq k 5 then ret v (.shiftCl 5 m) c
          else bif Nat.beq k 7 then ret v (.shiftCl 7 m) c else 0
        else bif Nat.beq op 0xD1 then modrmN p c M fun k m c _ =>
          let k := Nat.mod k 8
          bif Nat.beq k 4 then ret v (.shiftImm 4 m 1) c else bif Nat.beq k 5 then ret v (.shiftImm 5 m 1) c
          else bif Nat.beq k 7 then ret v (.shiftImm 7 m 1) c else 0
        else bif Nat.beq op 0xC6 then modrmN p c M fun k m c M =>
          bif Nat.beq (Nat.mod k 8) 0 then ret .W8 (.two 8 m (.imm (immN 1 .W8 M))) (Nat.add c 1) else 0
        else bif Nat.beq op 0xF6 then modrmN p c M fun k m c M =>
          bif Nat.beq (Nat.mod k 8) 0 then ret .W8 (.two 9 m (.imm (immN 1 .W8 M))) (Nat.add c 1) else 0
        else 0
      else bif Nat.ble 0xB8 op then
        ret v (.two 8 (.reg (Nat.add (Nat.sub op 0xB8) p.b)) (.imm (immN v.bytes v M))) (Nat.add c v.bytes)
      else bif Nat.beq op 0xA9 then ret v (.two 9 (.reg 0) (.imm (immN z v M))) (Nat.add c z)
      else bif Nat.beq op 0xA8 then ret .W8 (.two 9 (.reg 0) (.imm (immN 1 .W8 M))) (Nat.add c 1)
      else 0
    else bif Nat.beq op 0x89 then modrmN p c M fun r m c _ => ret v (.two 8 m (.rm (.reg r))) c
    else bif Nat.beq op 0x8B then modrmN p c M fun r m c _ => ret v (.two 8 (.reg r) (.rm m)) c
    else bif Nat.beq op 0x83 then modrmN p c M fun k m c M =>
      ret v (.two (Nat.mod k 8) m (.imm (immN 1 v M))) (Nat.add c 1)
    else bif Nat.beq op 0x8D then modrmN p c M fun r m c _ =>
      match m with
      | .mem b i d => ret v (.lea r b i d) c
      | .reg _ => 0
    else bif Nat.beq op 0x85 then modrmN p c M fun r m c _ => ret v (.two 9 m (.rm (.reg r))) c
    else bif Nat.beq op 0x80 then modrmN p c M fun k m c M =>
      ret .W8 (.two (Nat.mod k 8) m (.imm (immN 1 .W8 M))) (Nat.add c 1)
    else bif Nat.beq op 0x81 then modrmN p c M fun k m c M =>
      ret v (.two (Nat.mod k 8) m (.imm (immN z v M))) (Nat.add c z)
    else bif Nat.beq op 0x88 then modrmN p c M fun r m c _ => ret .W8 (.two 8 m (.rm (.reg r))) c
    else bif Nat.beq op 0x8A then modrmN p c M fun r m c _ => ret .W8 (.two 8 (.reg r) (.rm m)) c
    else bif Nat.beq op 0x84 then modrmN p c M fun r m c _ => ret .W8 (.two 9 m (.rm (.reg r))) c
    else bif Nat.beq op 0x87 then modrmN p c M fun r m c _ => ret v (.xchg m r) c
    else 0
  else bif Nat.ble 64 op then
    bif Nat.ble 0x70 op then ret .W64 (.jcc (Nat.sub op 0x70) (relN 1 M)) (Nat.add c 1)
    else bif Nat.ble 0x60 op then
      bif Nat.beq op 0x69 then modrmN p c M fun r m c M => ret v (.imul3 r m (immN z v M)) (Nat.add c z)
      else bif Nat.beq op 0x6B then modrmN p c M fun r m c M => ret v (.imul3 r m (immN 1 v M)) (Nat.add c 1)
      else bif Nat.beq op 0x6A then ret .W64 (.push (.imm (immN 1 .W64 M))) (Nat.add c 1)
      else bif Nat.beq op 0x63 then bif p.w then modrmN p c M fun r m c _ => ret .W64 (.movsx .W32 r m) c else 0
      else 0
    else bif Nat.ble 0x58 op then ret .W64 (.one 0 (.reg (Nat.add (Nat.sub op 0x58) p.b))) c
    else bif Nat.ble 0x50 op then ret .W64 (.push (.rm (.reg (Nat.add (Nat.sub op 0x50) p.b)))) c
    else 0
  else
    let k := Nat.div op 8
    let f := Nat.mod op 8
    bif Nat.beq f 1 then modrmN p c M fun r m c _ => ret v (.two k m (.rm (.reg r))) c
    else bif Nat.beq f 3 then modrmN p c M fun r m c _ => ret v (.two k (.reg r) (.rm m)) c
    else bif Nat.beq f 4 then ret .W8 (.two k (.reg 0) (.imm (immN 1 .W8 M))) (Nat.add c 1)
    else bif Nat.beq f 0 then modrmN p c M fun r m c _ => ret .W8 (.two k m (.rm (.reg r))) c
    else bif Nat.beq f 2 then modrmN p c M fun r m c _ => ret .W8 (.two k (.reg r) (.rm m)) c
    else bif Nat.beq f 5 then ret v (.two k (.reg 0) (.imm (immN z v M))) (Nat.add c z)
    else 0

/-- **The two-byte opcodes `0F op`** (`row0F`), the same way. -/
def row0FN (p : Prefixes) (v : Width) (op c M : Nat) (ret : Width → Raw → Nat → Nat) : Nat :=
  bif Nat.ble 0x80 op then
    bif Nat.ble 0x90 op then
      bif Nat.beq op 0xB6 then modrmN p c M fun r m c _ => ret v (.movzx .W8 r m) c
      else bif Nat.beq op 0xAF then modrmN p c M fun r m c _ => ret v (.imul2 r m) c
      else bif Nat.beq op 0xB7 then modrmN p c M fun r m c _ => ret v (.movzx .W16 r m) c
      else bif Nat.beq op 0xBD then modrmN p c M fun r m c _ => ret v (.bsr r m) c
      else bif Nat.ble op 0x9F then modrmN p c M fun _ m c _ => ret .W8 (.setcc (Nat.sub op 0x90) m) c
      else bif Nat.ble 0xC8 op then
        bif Nat.ble op 0xCF then ret v (.bswap (Nat.add (Nat.sub op 0xC8) p.b)) c else 0
      else 0
    else ret .W64 (.jcc (Nat.sub op 0x80) (relN 4 M)) (Nat.add c 4)
  else bif Nat.ble 0x40 op then
    bif Nat.ble op 0x4F then modrmN p c M fun r m c _ => ret v (.cmov (Nat.sub op 0x40) r m) c else 0
  else bif Nat.beq op 0x18 then modrmN p c M fun k m c _ =>
    match m with
    | .mem b i d => bif Nat.beq (Nat.mod k 8) 1 then ret .W64 (.prefetcht0 b i d) c else 0
    | .reg _ => 0
  else 0

/-- **What a fast row must hand on**: the row reads an instruction and leaves the rest of the bytes, and that instruction
at its width and the count of the bytes taken so far went to `ret` with the answer `v`. `n` is the length of the list that
the row was given. -/
def RowOk (p : Prefixes) (out : Out) (n c : Nat) (ret : Width → Raw → Nat → Nat) (v : Nat) : Prop :=
  ∃ w r j M', out = some (r.decoded p w, leBytes (n - j) M') ∧ j ≤ n ∧ ret w r (c + j) = v

theorem twoOp_binop {w : Width} {k : Nat} (h : k < 8) : @twoOp w k = binop k := by
  rw [twoOp, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem imm_leBytes' {n L : Nat} (hn : 0 < n) (hl : n ≤ L) (w : Width) (M : Nat) :
    imm n w (leBytes L M) = some (.int64 (Int64.ofNat (immN n w M)), leBytes (L - n) (Nat.div M (Nat.pow 256 n))) := by
  have := imm_leBytes hn w (L - n) M
  rwa [show n + (L - n) = L by omega] at this

theorem rel_leBytes' {n L : Nat} (hn : 0 < n) (hl : n ≤ L) (M : Nat) :
    rel n (leBytes L M) = some (Int64.ofNat (relN n M), leBytes (L - n) (Nat.div M (Nat.pow 256 n))) := by
  have := rel_leBytes hn (L - n) M
  rwa [show n + (L - n) = L by omega] at this

theorem immBytes_pos (p : Prefixes) : 0 < p.immBytes ∧ p.immBytes ≤ 4 := by
  unfold Prefixes.immBytes
  split
  · decide
  · split <;> decide

section Leaves

variable {p : Prefixes} (hp : p.Ok) {c M k u : Nat} {ret : Width → Raw → Nat → Nat} {w : Width}

/-- An instruction that ends here. -/
theorem leaf_end {out : Out} {n : Nat} {r : Raw} {M' : Nat} (h : ret w r c = u)
    (ho : out = some (r.decoded p w, leBytes n M')) : RowOk p out n c ret u :=
  ⟨w, r, 0, M', ho, Nat.zero_le _, h⟩

/-- An instruction that ends with an immediate. -/
theorem leaf_imm {f : ConstExpr × List Nat → Out} {n j : Nat} {w' : Width} {g : Nat → Raw} (hj : 0 < j) (hl : j ≤ n)
    (h : ret w (g (immN j w' M)) (Nat.add c j) = u)
    (hf : ∀ x rest, f (.int64 (Int64.ofNat x), rest) = some ((g x).decoded p w, rest)) :
    RowOk p ((imm j w' (leBytes n M)).bind f) n c ret u :=
  ⟨w, _, j, _, by rw [imm_leBytes' hj hl]; exact hf _ _, hl, h⟩

/-- An instruction that ends with a relative target. -/
theorem leaf_rel {f : Int64 × List Nat → Out} {n j : Nat} {g : Nat → Raw} (hj : 0 < j) (hl : j ≤ n)
    (h : ret w (g (relN j M)) (Nat.add c j) = u)
    (hf : ∀ x rest, f (Int64.ofNat x, rest) = some ((g x).decoded p w, rest)) :
    RowOk p ((rel j (leBytes n M)).bind f) n c ret u :=
  ⟨w, _, j, _, by rw [rel_leBytes' hj hl]; exact hf _ _, hl, h⟩

include hp in
/-- An instruction that goes on after ModRM. -/
theorem leaf_modrm {f : Nat × RM × List Nat → Out} {kont : Nat → RawRM → Nat → Nat → Nat}
    (h : modrmN p c M kont = u)
    (hf : ∀ r m n c M, 4 ≤ n → kont r m c M = u → RowOk p (f (r, m.rm, leBytes n M)) n c ret u) :
    RowOk p ((modrm p (leBytes (10 + k) M)).bind f) (10 + k) c ret u := by
  obtain ⟨r, m, j, M', hm, hj, h⟩ := modrm_leBytes hp (k := 4 + k) h
  obtain ⟨w, r', j', M'', ho, hj', h⟩ := hf r m (6 + (4 + k) - j) (c + j) M' (by omega) h
  refine ⟨w, r', j + j', M'', ?_, by omega, by rw [← Nat.add_assoc]; exact h⟩
  rw [show 10 + k = 6 + (4 + k) by omega, hm, show 6 + (4 + k) - (j + j') = 6 + (4 + k) - j - j' by omega]
  exact ho

end Leaves

/-- **What `rowN` hands on is what `row` reads.** -/
theorem row_ok {p : Prefixes} (hp : p.Ok) {op c M k u : Nat} {ret : Width → Raw → Nat → Nat} (hu : u ≠ 0)
    (h : rowN p p.width p.immBytes op c M ret = u) :
    RowOk p (row p op (leBytes (10 + k) M)) (10 + k) c ret u := by
  obtain ⟨hz, hz4⟩ := immBytes_pos p
  have hno : ∀ {P : Prop}, 0 = u → P := fun h => absurd h.symm hu
  unfold rowN at h
  cases h128 : Nat.ble 128 op <;> rw [h128] at h
  · have h128 : op < 128 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h128; cases h128
    cases h64 : Nat.ble 64 op <;> rw [h64] at h
    · have h64 : op < 64 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h64; cases h64
      have hk : op / 8 < 8 := by omega
      have h64' : op < 0x40 := h64
      unfold row
      rw [ite_eq_left h64']
      dsimp only [Bool.cond_false] at h
      cases h1 : Nat.beq (Nat.mod op 8) 1 <;> rw [h1] at h
      cases h3 : Nat.beq (Nat.mod op 8) 3 <;> rw [h3] at h
      cases h4 : Nat.beq (Nat.mod op 8) 4 <;> rw [h4] at h
      cases h0 : Nat.beq (Nat.mod op 8) 0 <;> rw [h0] at h
      cases h2 : Nat.beq (Nat.mod op 8) 2 <;> rw [h2] at h
      cases h5 : Nat.beq (Nat.mod op 8) 5 <;> rw [h5] at h
      all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
      · exact hno h
      · rw [show op % 8 = 5 from beq_eq h5]
        exact leaf_imm (g := fun x => .two (op / 8) (.reg 0) (.imm x)) hz (by omega) h fun x rest => by
          rw [Raw.decoded, twoOp_binop hk]; rfl
      · rw [show op % 8 = 2 from beq_eq h2]
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h (by rw [Raw.decoded, twoOp_binop (k := Nat.div op 8) hk]; rfl)
      · rw [show op % 8 = 0 from beq_eq h0]
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h (by rw [Raw.decoded, twoOp_binop (k := Nat.div op 8) hk]; rfl)
      · rw [show op % 8 = 4 from beq_eq h4]
        exact leaf_imm (g := fun x => .two (op / 8) (.reg 0) (.imm x)) (by decide) (by omega) h fun x rest => by
          rw [Raw.decoded, twoOp_binop hk]; rfl
      · rw [show op % 8 = 3 from beq_eq h3]
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h (by rw [Raw.decoded, twoOp_binop (k := Nat.div op 8) hk]; rfl)
      · rw [show op % 8 = 1 from beq_eq h1]
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h (by rw [Raw.decoded, twoOp_binop (k := Nat.div op 8) hk]; rfl)
    · have h64 : 64 ≤ op := Nat.le_of_ble_eq_true h64
      have c40 : ¬ op < 0x40 := by omega
      cases h70 : Nat.ble 0x70 op <;> rw [h70] at h
      · have h70 : op < 0x70 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h70; cases h70
        cases h60 : Nat.ble 0x60 op <;> rw [h60] at h
        · have h60 : op < 0x60 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h60; cases h60
          unfold row
          rw [ite_eq_right c40]
          cases h58 : Nat.ble 0x58 op <;> rw [h58] at h
          · have h58 : op < 0x58 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h58; cases h58
            cases h50 : Nat.ble 0x50 op <;> rw [h50] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · have h50 := Nat.le_of_ble_eq_true h50
              rw [ite_eq_left ⟨h50, h58⟩]
              exact leaf_end h rfl
          · have h58 := Nat.le_of_ble_eq_true h58
            dsimp only [Bool.cond_false, Bool.cond_true] at h
            rw [ite_eq_right (fun hc => by omega), ite_eq_left ⟨h58, h60⟩]
            exact leaf_end h rfl
        · cases h69 : Nat.beq op 0x69 <;> rw [h69] at h
          cases h6B : Nat.beq op 0x6B <;> rw [h6B] at h
          cases h6A : Nat.beq op 0x6A <;> rw [h6A] at h
          cases h63 : Nat.beq op 0x63 <;> rw [h63] at h
          all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
          · exact hno h
          · obtain rfl := beq_eq h63
            cases hw : p.w <;> rw [hw] at h <;> dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · unfold row
              dsimp only
              rw [ite_eq_right c40, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
                ite_eq_right (by decide), ite_eq_left hw]
              exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
          · obtain rfl := beq_eq h6A
            exact leaf_imm (g := fun x => .push (.imm x)) (by decide) (by omega) h fun x rest => rfl
          · obtain rfl := beq_eq h6B
            exact leaf_modrm hp h fun r m n c M hn h =>
              leaf_imm (g := fun x => .imul3 r m x) (by decide) (by omega) h fun x rest => rfl
          · obtain rfl := beq_eq h69
            exact leaf_modrm hp h fun r m n c M hn h =>
              leaf_imm (g := fun x => .imul3 r m x) hz (by omega) h fun x rest => rfl
      · have h70 := Nat.le_of_ble_eq_true h70
        dsimp only [Bool.cond_false, Bool.cond_true] at h
        unfold row
        rw [ite_eq_right c40, ite_eq_right (fun hc => by omega), ite_eq_right (fun hc => by omega),
          ite_eq_left ⟨h70, h128⟩, Option.map_eq_bind]
        exact leaf_rel (g := fun x => .jcc (op - 0x70) x) (by decide) (by omega) h fun x rest => rfl
  · have h128 := Nat.le_of_ble_eq_true h128
    cases h144 : Nat.ble 144 op <;> rw [h144] at h
    · cases h89 : Nat.beq op 0x89 <;> rw [h89] at h
      cases h8B : Nat.beq op 0x8B <;> rw [h8B] at h
      cases h83 : Nat.beq op 0x83 <;> rw [h83] at h
      cases h8D : Nat.beq op 0x8D <;> rw [h8D] at h
      cases h85 : Nat.beq op 0x85 <;> rw [h85] at h
      cases h80 : Nat.beq op 0x80 <;> rw [h80] at h
      cases h81 : Nat.beq op 0x81 <;> rw [h81] at h
      cases h88 : Nat.beq op 0x88 <;> rw [h88] at h
      cases h8A : Nat.beq op 0x8A <;> rw [h8A] at h
      cases h84 : Nat.beq op 0x84 <;> rw [h84] at h
      cases h87 : Nat.beq op 0x87 <;> rw [h87] at h
      all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
      · exact hno h
      · obtain rfl := beq_eq h87
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq h84
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq h8A
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq h88
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq h81
        exact leaf_modrm hp h fun r m n c M hn h =>
          leaf_imm (g := fun x => .two (r % 8) m (.imm x)) hz (by omega) h fun x rest => by
            rw [Raw.decoded, twoOp_binop (Nat.mod_lt _ (by decide))]; rfl
      · obtain rfl := beq_eq h80
        exact leaf_modrm hp h fun r m n c M hn h =>
          leaf_imm (g := fun x => .two (r % 8) m (.imm x)) (by decide) (by omega) h fun x rest => by
            rw [Raw.decoded, twoOp_binop (Nat.mod_lt _ (by decide))]; rfl
      · obtain rfl := beq_eq h85
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq h8D
        exact leaf_modrm hp h fun r m n c M hn h => by
          cases m with
          | reg => exact hno h
          | mem b i d => exact leaf_end h rfl
      · obtain rfl := beq_eq h83
        exact leaf_modrm hp h fun r m n c M hn h =>
          leaf_imm (g := fun x => .two (r % 8) m (.imm x)) (by decide) (by omega) h fun x rest => by
            rw [Raw.decoded, twoOp_binop (Nat.mod_lt _ (by decide))]; rfl
      · obtain rfl := beq_eq h8B
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq h89
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
    · have h144 := Nat.le_of_ble_eq_true h144
      cases h192 : Nat.ble 192 op <;> rw [h192] at h
      · have h192 : op < 192 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h192; cases h192
        cases hB8 : Nat.ble 0xB8 op <;> rw [hB8] at h
        · cases hA9 : Nat.beq op 0xA9 <;> rw [hA9] at h
          cases hA8 : Nat.beq op 0xA8 <;> rw [hA8] at h
          all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
          · exact hno h
          · obtain rfl := beq_eq hA8
            exact leaf_imm (g := fun x => .two 9 (.reg 0) (.imm x)) (by decide) (by omega) h fun x rest => rfl
          · obtain rfl := beq_eq hA9
            exact leaf_imm (g := fun x => .two 9 (.reg 0) (.imm x)) hz (by omega) h fun x rest => rfl
        · have hB8 := Nat.le_of_ble_eq_true hB8
          dsimp only [Bool.cond_false, Bool.cond_true] at h
          have hb : 0 < p.width.bytes ∧ p.width.bytes ≤ 8 := by cases p.width <;> decide
          unfold row
          rw [ite_eq_right (fun hc => by omega), ite_eq_right (fun hc => by omega), ite_eq_right (fun hc => by omega),
            ite_eq_right (fun hc => by omega), ite_eq_left ⟨hB8, h192⟩]
          exact leaf_imm (g := fun x => .two 8 (.reg (op - 0xB8 + p.b)) (.imm x)) hb.1 (by omega) h fun x rest => rfl
      · cases hE8 : Nat.beq op 0xE8 <;> rw [hE8] at h
        cases hEB : Nat.beq op 0xEB <;> rw [hEB] at h
        cases hC3 : Nat.beq op 0xC3 <;> rw [hC3] at h
        cases hC1 : Nat.beq op 0xC1 <;> rw [hC1] at h
        cases hE9 : Nat.beq op 0xE9 <;> rw [hE9] at h
        cases hC7 : Nat.beq op 0xC7 <;> rw [hC7] at h
        cases hF7 : Nat.beq op 0xF7 <;> rw [hF7] at h
        cases hFF : Nat.beq op 0xFF <;> rw [hFF] at h
        cases hD3 : Nat.beq op 0xD3 <;> rw [hD3] at h
        cases hD1 : Nat.beq op 0xD1 <;> rw [hD1] at h
        cases hC6 : Nat.beq op 0xC6 <;> rw [hC6] at h
        cases hF6 : Nat.beq op 0xF6 <;> rw [hF6] at h
        all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
        · exact hno h
        · obtain rfl := beq_eq hF6
          exact leaf_modrm hp h fun r m n c M hn h => by
            try dsimp only at h
            cases h0 : Nat.beq (Nat.mod r 8) 0 <;> rw [h0] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · dsimp only
              rw [ite_eq_left (show r % 8 = 0 from beq_eq h0)]
              exact leaf_imm (g := fun x => .two 9 m (.imm x)) (by decide) (by omega) h fun x rest => rfl
        · obtain rfl := beq_eq hC6
          exact leaf_modrm hp h fun r m n c M hn h => by
            try dsimp only at h
            cases h0 : Nat.beq (Nat.mod r 8) 0 <;> rw [h0] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · exact leaf_imm (g := fun x => .two 8 m (.imm x)) (by decide) (by omega) h fun x rest => by
                dsimp only
                rw [ite_eq_left (show r % 8 = 0 from beq_eq h0)]
                rfl
        · obtain rfl := beq_eq hD1
          exact leaf_modrm hp h fun r m n c M hn h => by
            try dsimp only at h ⊢
            cases h4 : Nat.beq (Nat.mod r 8) 4 <;> rw [h4] at h
            cases h5 : Nat.beq (Nat.mod r 8) 5 <;> rw [h5] at h
            cases h7 : Nat.beq (Nat.mod r 8) 7 <;> rw [h7] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · rw [show r % 8 = 7 from beq_eq h7]
              exact leaf_end h rfl
            · rw [show r % 8 = 5 from beq_eq h5]
              exact leaf_end h rfl
            · rw [show r % 8 = 4 from beq_eq h4]
              exact leaf_end h rfl
        · obtain rfl := beq_eq hD3
          exact leaf_modrm hp h fun r m n c M hn h => by
            try dsimp only at h ⊢
            cases h4 : Nat.beq (Nat.mod r 8) 4 <;> rw [h4] at h
            cases h5 : Nat.beq (Nat.mod r 8) 5 <;> rw [h5] at h
            cases h7 : Nat.beq (Nat.mod r 8) 7 <;> rw [h7] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · rw [show r % 8 = 7 from beq_eq h7]
              exact leaf_end h rfl
            · rw [show r % 8 = 5 from beq_eq h5]
              exact leaf_end h rfl
            · rw [show r % 8 = 4 from beq_eq h4]
              exact leaf_end h rfl
        · obtain rfl := beq_eq hFF
          exact leaf_modrm hp h fun r m n c M hn h => by
            try dsimp only at h ⊢
            cases h0 : Nat.beq (Nat.mod r 8) 0 <;> rw [h0] at h
            cases h1 : Nat.beq (Nat.mod r 8) 1 <;> rw [h1] at h
            cases h6 : Nat.beq (Nat.mod r 8) 6 <;> rw [h6] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · rw [show r % 8 = 6 from beq_eq h6]
              exact leaf_end h rfl
            · rw [show r % 8 = 1 from beq_eq h1]
              exact leaf_end h rfl
            · rw [show r % 8 = 0 from beq_eq h0]
              exact leaf_end h rfl
        · obtain rfl := beq_eq hF7
          exact leaf_modrm hp h fun r m n c M hn h => by
            try dsimp only at h ⊢
            cases h0 : Nat.beq (Nat.mod r 8) 0 <;> rw [h0] at h
            cases h2 : Nat.beq (Nat.mod r 8) 2 <;> rw [h2] at h
            cases h3 : Nat.beq (Nat.mod r 8) 3 <;> rw [h3] at h
            cases h4 : Nat.beq (Nat.mod r 8) 4 <;> rw [h4] at h
            cases h6 : Nat.beq (Nat.mod r 8) 6 <;> rw [h6] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · rw [show r % 8 = 6 from beq_eq h6]
              exact leaf_end h rfl
            · rw [show r % 8 = 4 from beq_eq h4]
              exact leaf_end h rfl
            · rw [show r % 8 = 3 from beq_eq h3]
              exact leaf_end h rfl
            · rw [show r % 8 = 2 from beq_eq h2]
              exact leaf_end h rfl
            · rw [show r % 8 = 0 from beq_eq h0]
              exact leaf_imm (g := fun x => .two 9 m (.imm x)) hz (by omega) h fun x rest => rfl
        · obtain rfl := beq_eq hC7
          exact leaf_modrm hp h fun r m n c M hn h => by
            try dsimp only at h
            cases h0 : Nat.beq (Nat.mod r 8) 0 <;> rw [h0] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · exact leaf_imm (g := fun x => .two 8 m (.imm x)) hz (by omega) h fun x rest => by
                dsimp only
                rw [ite_eq_left (show r % 8 = 0 from beq_eq h0)]
                rfl
        · obtain rfl := beq_eq hE9
          exact leaf_rel (g := fun x => .rel 0 x) (by decide) (by omega) h fun x rest => rfl
        · obtain rfl := beq_eq hC1
          exact leaf_modrm hp h fun r m n c M hn h => by
            try dsimp only at h
            cases h4 : Nat.beq (Nat.mod r 8) 4 <;> rw [h4] at h
            cases h5 : Nat.beq (Nat.mod r 8) 5 <;> rw [h5] at h
            cases h7 : Nat.beq (Nat.mod r 8) 7 <;> rw [h7] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · exact leaf_imm (g := fun x => .shiftImm 7 m x) (by decide) (by omega) h fun x rest => by
                dsimp only
                rw [show r % 8 = 7 from beq_eq h7]
                rfl
            · exact leaf_imm (g := fun x => .shiftImm 5 m x) (by decide) (by omega) h fun x rest => by
                dsimp only
                rw [show r % 8 = 5 from beq_eq h5]
                rfl
            · exact leaf_imm (g := fun x => .shiftImm 4 m x) (by decide) (by omega) h fun x rest => by
                dsimp only
                rw [show r % 8 = 4 from beq_eq h4]
                rfl
        · obtain rfl := beq_eq hC3
          exact leaf_end h rfl
        · obtain rfl := beq_eq hEB
          exact leaf_rel (g := fun x => .rel 0 x) (by decide) (by omega) h fun x rest => rfl
        · obtain rfl := beq_eq hE8
          exact leaf_rel (g := fun x => .rel 1 x) (by decide) (by omega) h fun x rest => rfl

/-- **What `row0FN` hands on is what `row0F` reads.** -/
theorem row0F_ok {p : Prefixes} (hp : p.Ok) {op c M k u : Nat} {ret : Width → Raw → Nat → Nat} (hu : u ≠ 0)
    (h : row0FN p p.width op c M ret = u) :
    RowOk p (row0F p op (leBytes (10 + k) M)) (10 + k) c ret u := by
  have hno : ∀ {P : Prop}, 0 = u → P := fun h => absurd h.symm hu
  unfold row0FN at h
  cases h80 : Nat.ble 0x80 op <;> rw [h80] at h
  · have h80 : op < 0x80 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h80; cases h80
    cases h40 : Nat.ble 0x40 op <;> rw [h40] at h
    · cases h18 : Nat.beq op 0x18 <;> rw [h18] at h
      all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
      · exact hno h
      · obtain rfl := beq_eq h18
        exact leaf_modrm hp h fun r m n c M hn h => by
          cases m with
          | reg => exact hno h
          | mem b i d =>
            dsimp only at h
            cases h1 : Nat.beq (Nat.mod r 8) 1 <;> rw [h1] at h
            all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
            · exact hno h
            · dsimp only [RawRM.rm]
              rw [ite_eq_left (show r % 8 = 1 from beq_eq h1)]
              exact leaf_end h rfl
    · have h40 := Nat.le_of_ble_eq_true h40
      cases h4F : Nat.ble op 0x4F <;> rw [h4F] at h
      · exact hno h
      · have h4F := Nat.le_of_ble_eq_true h4F
        dsimp only [Bool.cond_false, Bool.cond_true] at h
        unfold row0F
        rw [ite_eq_left (show 0x40 ≤ op ∧ op < 0x50 by omega)]
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
  · have h80 := Nat.le_of_ble_eq_true h80
    have c40 : ¬ (0x40 ≤ op ∧ op < 0x50) := by omega
    cases h90 : Nat.ble 0x90 op <;> rw [h90] at h
    · have h90 : op < 0x90 := Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq_true_of_le hl] at h90; cases h90
      dsimp only [Bool.cond_false, Bool.cond_true] at h
      unfold row0F
      rw [ite_eq_right c40, ite_eq_left ⟨h80, h90⟩, Option.map_eq_bind]
      exact leaf_rel (g := fun x => .jcc (op - 0x80) x) (by decide) (by omega) h fun x rest => rfl
    · have h90 := Nat.le_of_ble_eq_true h90
      cases hB6 : Nat.beq op 0xB6 <;> rw [hB6] at h
      cases hAF : Nat.beq op 0xAF <;> rw [hAF] at h
      cases hB7 : Nat.beq op 0xB7 <;> rw [hB7] at h
      cases hBD : Nat.beq op 0xBD <;> rw [hBD] at h
      cases h9F : Nat.ble op 0x9F <;> rw [h9F] at h
      cases hC8 : Nat.ble 0xC8 op <;> rw [hC8] at h
      · exact hno h
      · have hC8 := Nat.le_of_ble_eq_true hC8
        cases hCF : Nat.ble op 0xCF <;> rw [hCF] at h
        · exact hno h
        · have hCF := Nat.le_of_ble_eq_true hCF
          unfold row0F
          rw [ite_eq_right c40, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          exact leaf_end h rfl
      all_goals dsimp only [Bool.cond_false, Bool.cond_true] at h
      · have h9F := Nat.le_of_ble_eq_true h9F
        unfold row0F
        rw [ite_eq_right c40, ite_eq_right (by omega), ite_eq_left (by omega)]
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq hBD
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq hB7
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq hAF
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl
      · obtain rfl := beq_eq hB6
        exact leaf_modrm hp h fun r m n c M hn h => leaf_end h rfl

/-- **`decode`, on the number `M` of the bytes**, for an instruction of the text at the address `lo`: the opcode and the
rows after the prefixes. -/
def opN (p : Prefixes) (v : Width) (z c M : Nat) (ret : Width → Raw → Nat → Nat) : Nat :=
  let op := Nat.mod M 256
  bif Nat.beq op 15 then row0FN p v (Nat.mod (Nat.div M 256) 256) (Nat.add c 2) (Nat.div M 65536) ret
  else rowN p v z op (Nat.add c 1) (Nat.div M 256) ret

/-- The prefixes, then `opN`. With the prefix `66` the width that goes to `ret` must be 16 bits. -/
def readN (M : Nat) (ret : Prefixes → Width → Raw → Nat → Nat) : Nat :=
  let b := Nat.mod M 256
  bif Nat.beq (Nat.div b 16) 4 then
    let r := Nat.mul (Nat.mod (Nat.div b 4) 2) 8
    let x := Nat.mul (Nat.mod (Nat.div b 2) 2) 8
    let bb := Nat.mul (Nat.mod b 2) 8
    bif Nat.beq (Nat.mod (Nat.div b 8) 2) 1 then
      opN ⟨false, true, true, r, x, bb⟩ .W64 4 1 (Nat.div M 256) (ret ⟨false, true, true, r, x, bb⟩)
    else opN ⟨false, true, false, r, x, bb⟩ .W32 4 1 (Nat.div M 256) (ret ⟨false, true, false, r, x, bb⟩)
  else bif Nat.beq b 0x66 then
    let b := Nat.mod (Nat.div M 256) 256
    bif Nat.beq (Nat.div b 16) 4 then
      let r := Nat.mul (Nat.mod (Nat.div b 4) 2) 8
      let x := Nat.mul (Nat.mod (Nat.div b 2) 2) 8
      let bb := Nat.mul (Nat.mod b 2) 8
      bif Nat.beq (Nat.mod (Nat.div b 8) 2) 1 then 0
      else opN ⟨true, true, false, r, x, bb⟩ .W16 2 2 (Nat.div M 65536) fun w i c =>
        bif Nat.beq (widthEnc w) 1 then ret ⟨true, true, false, r, x, bb⟩ w i c else 0
    else opN ⟨true, false, false, 0, 0, 0⟩ .W16 2 1 (Nat.div M 256) fun w i c =>
      bif Nat.beq (widthEnc w) 1 then ret ⟨true, false, false, 0, 0, 0⟩ w i c else 0
  else opN ⟨false, false, false, 0, 0, 0⟩ .W32 4 0 M (ret ⟨false, false, false, 0, 0, 0⟩)

theorem prefixes_leBytes (n M : Nat) : prefixes (leBytes (n + 2) M) =
    if M % 256 = 0x66 then
      if 0x40 ≤ M / 256 % 256 ∧ M / 256 % 256 < 0x50 then
        (⟨true, true, M / 256 % 256 / 8 % 2 = 1, M / 256 % 256 / 4 % 2 * 8, M / 256 % 256 / 2 % 2 * 8,
          M / 256 % 256 % 2 * 8⟩, leBytes n (M / 256 / 256))
      else (⟨true, false, false, 0, 0, 0⟩, leBytes (n + 1) (M / 256))
    else if 0x40 ≤ M % 256 ∧ M % 256 < 0x50 then
      (⟨false, true, M % 256 / 8 % 2 = 1, M % 256 / 4 % 2 * 8, M % 256 / 2 % 2 * 8, M % 256 % 2 * 8⟩,
        leBytes (n + 1) (M / 256))
    else (⟨false, false, false, 0, 0, 0⟩, leBytes (n + 2) M) := by
  show prefixes (M % 256 :: M / 256 % 256 :: leBytes n (M / 256 / 256)) = _
  by_cases h : M % 256 = 0x66
  · rw [ite_eq_left h, h]
    rfl
  · rw [ite_eq_right h]
    unfold prefixes
    split
    rename_i o bs heq
    split at heq
    · rename_i rest hc
      exact absurd (List.cons.inj hc).1 h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rfl

/-- What `decode` reads after the prefixes. -/
def afterPrefixes (p : Prefixes) : List Nat → Out
  | [] => none
  | op :: rest =>
    if op = 0x0F then
      match rest with
      | [] => none
      | op :: rest => row0F p op rest
    else row p op rest

theorem RowOk.later {p : Prefixes} {out : Out} {n c i u : Nat} {ret : Width → Raw → Nat → Nat}
    (h : RowOk p out n (Nat.add c i) ret u) : RowOk p out (n + i) c ret u := by
  obtain ⟨w, r, j, M', ho, hj, h⟩ := h
  refine ⟨w, r, i + j, M', ?_, by omega, by rw [← Nat.add_assoc]; exact h⟩
  rw [show n + i - (i + j) = n - j by omega]
  exact ho

theorem opN_ok {p : Prefixes} (hp : p.Ok) {c M k u : Nat} {ret : Width → Raw → Nat → Nat} (hu : u ≠ 0)
    (h : opN p p.width p.immBytes c M ret = u) :
    RowOk p (afterPrefixes p (leBytes (12 + k) M)) (12 + k) c ret u := by
  unfold opN at h
  dsimp only at h
  rw [show 12 + k = (10 + (1 + k)) + 1 by omega, leBytes_succ]
  unfold afterPrefixes
  dsimp only
  cases hF : Nat.beq (Nat.mod M 256) 15 <;> rw [hF] at h
  · rw [ite_eq_right (fun he => by rw [he] at hF; cases hF)]
    exact (row_ok hp hu h).later
  · rw [ite_eq_left (beq_eq hF), show 10 + (1 + k) = (10 + k) + 1 by omega, leBytes_succ]
    dsimp only
    have := (row0F_ok hp (k := k) hu h).later
    rwa [div_div _ _ _ 65536 rfl]

/-- **What `readN` hands on is what `decode` reads**, when an instruction with the prefix `66` is 16 bits wide. -/
theorem readN_ok {M u : Nat} {ret : Prefixes → Width → Raw → Nat → Nat} (hu : u ≠ 0) (h : readN M ret = u)
    (hc : ∀ p w r, ret p w r 0 = u → False) :
    ∃ p w r n, ret p w r n = u ∧ (p.opsize = true → w = .W16) ∧
      ((p.opsize = true → (r.decoded p w).wide16 = true) → decode (leBytes 15 M) = some (r.decoded p w, n)) := by
  have bit : ∀ x : Nat, x % 2 * 8 = 0 ∨ x % 2 * 8 = 8 := fun x => by omega
  have h40 : ∀ {b : Nat}, Nat.beq (Nat.div b 16) 4 = true → 0x40 ≤ b ∧ b < 0x50 := fun {b} h => by
    have : b / 16 = 4 := beq_eq h
    omega
  have h40' : ∀ {b : Nat}, Nat.beq (Nat.div b 16) 4 = false → ¬ (0x40 ≤ b ∧ b < 0x50) := fun {b} h hc => by
    rw [show Nat.div b 16 = 4 from show b / 16 = 4 by omega] at h
    cases h
  have h66 : ∀ {b : Nat}, 0x40 ≤ b ∧ b < 0x50 → ¬ b = 0x66 := fun h => by omega
  -- from the row to `decode`
  have fin : ∀ (p : Prefixes) (i M' : Nat) (ret' : Width → Raw → Nat → Nat), p.Ok → i ≤ 3 →
      prefixes (leBytes 15 M) = (p, leBytes (15 - i) M') →
      opN p p.width p.immBytes i M' ret' = u →
      (∀ w r n, ret' w r n = u → ret p w r n = u ∧ (p.opsize = true → w = .W16)) →
      ∃ p w r n, ret p w r n = u ∧ (p.opsize = true → w = .W16) ∧
        ((p.opsize = true → (r.decoded p w).wide16 = true) → decode (leBytes 15 M) = some (r.decoded p w, n)) := by
    intro p i M' ret' hp hi hpre hop hret
    have := opN_ok hp (k := 3 - i) hu hop
    rw [show 12 + (3 - i) = 15 - i by omega] at this
    obtain ⟨w, r, j, M'', ho, hj, hr⟩ := this
    obtain ⟨h1, h2⟩ := hret _ _ _ hr
    refine ⟨p, w, r, i + j, h1, h2, fun hw => ?_⟩
    have hpos : 0 < i + j := Nat.pos_of_ne_zero fun h0 => hc p w r (by rw [← h0]; exact h1)
    have hdec : decode (leBytes 15 M) = (afterPrefixes p (leBytes (15 - i) M')).bind fun (d, rest) =>
        if p.opsize ∧ ¬ d.wide16 then none
        else if rest.length < (leBytes 15 M).length then some (d, (leBytes 15 M).length - rest.length) else none := by
      unfold decode
      rw [hpre]
      rfl
    rw [hdec, ho, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun hc => hc.2 (hw hc.1)), leBytes_length, leBytes_length, ite_eq_left (by omega)]
    congr 2
    omega
  have hN : ∀ w : Width, (bif Nat.beq (widthEnc w) 1 then true else false) = true → w = .W16 := fun w hw => by
    cases w <;> first | rfl | cases hw
  have h16 : ∀ (p : Prefixes) (w : Width) (r : Raw) (n : Nat),
      (bif Nat.beq (widthEnc w) 1 then ret p w r n else 0) = u → ret p w r n = u ∧ (p.opsize = true → w = .W16) := by
    intro p w r n h
    cases hw : Nat.beq (widthEnc w) 1 <;> rw [hw] at h
    · exact absurd h.symm hu
    · exact ⟨h, fun _ => widthEnc_inj (b := .W16) hw⟩
  have hpre := prefixes_leBytes 13 M
  have hd : M / 256 / 256 = M / 65536 := div_div _ _ _ 65536 rfl
  rw [hd] at hpre
  unfold readN at h
  dsimp only at h
  cases hb : Nat.beq (Nat.div (Nat.mod M 256) 16) 4 <;> rw [hb] at h
  · cases h6 : Nat.beq (Nat.mod M 256) 0x66 <;> rw [h6] at h
    · have h6 : ¬ M % 256 = 0x66 := fun he => by rw [show Nat.mod M 256 = 0x66 from he] at h6; cases h6
      rw [ite_eq_right h6, ite_eq_right (h40' (b := M % 256) hb)] at hpre
      exact fin ⟨false, false, false, 0, 0, 0⟩ 0 M _ ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩ (by decide) hpre h
        fun w r n h => ⟨h, nofun⟩
    · have h6 : M % 256 = 0x66 := beq_eq h6
      rw [ite_eq_left h6] at hpre
      cases hb2 : Nat.beq (Nat.div (Nat.mod (Nat.div M 256) 256) 16) 4 <;> rw [hb2] at h
      · rw [ite_eq_right (h40' (b := M / 256 % 256) hb2)] at hpre
        exact fin ⟨true, false, false, 0, 0, 0⟩ 1 _ _ ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩ (by decide) hpre h
          fun w r n h => h16 _ w r n h
      · rw [ite_eq_left (h40 (b := M / 256 % 256) hb2)] at hpre
        cases hw : Nat.beq (Nat.mod (Nat.div (Nat.mod (Nat.div M 256) 256) 8) 2) 1 <;> rw [hw] at h
        · have hw : ¬ M / 256 % 256 / 8 % 2 = 1 := fun he => by
            rw [show Nat.mod (Nat.div (Nat.mod (Nat.div M 256) 256) 8) 2 = 1 from he] at hw; cases hw
          rw [decide_eq_false hw] at hpre
          exact fin ⟨true, true, false, _, _, _⟩ 2 _ _ ⟨bit _, bit _, bit _⟩ (by decide) hpre h
            fun w r n h => h16 _ w r n h
        · exact absurd h.symm hu
  · rw [ite_eq_right (h66 (h40 (b := M % 256) hb)), ite_eq_left (h40 (b := M % 256) hb)] at hpre
    cases hw : Nat.beq (Nat.mod (Nat.div (Nat.mod M 256) 8) 2) 1 <;> rw [hw] at h
    · have hw : ¬ M % 256 / 8 % 2 = 1 := fun he => by
        rw [show Nat.mod (Nat.div (Nat.mod M 256) 8) 2 = 1 from he] at hw; cases hw
      rw [decide_eq_false hw] at hpre
      exact fin ⟨false, true, false, _, _, _⟩ 1 _ _ ⟨bit _, bit _, bit _⟩ (by decide) hpre h fun w r n h => ⟨h, nofun⟩
    · rw [decide_eq_true (show M % 256 / 8 % 2 = 1 from beq_eq hw)] at hpre
      exact fin ⟨false, true, true, _, _, _⟩ 1 _ _ ⟨bit _, bit _, bit _⟩ (by decide) hpre h fun w r n h => ⟨h, nofun⟩

/-! ## The two sides together -/

/-- **The length of the instruction that the bytes `M` begin with, when it is the text's instruction `i`** at the address
`lo`; 0 when it is not, or when `fit` does not know the encoding. -/
def fit [Labels] (lo M : Nat) (i : Instr) : Nat :=
  match i with
  | .regular a w op =>
    bif Nat.beq (widthEnc a) 3 then
      readN M fun pf w' r n =>
        bif Nat.beq (widthEnc w) (widthEnc w') then bif isOp pf lo (Nat.add lo n) op r then n else 0 else 0
    else 0
  | .avx .. => 0

/-- **Where `fit` finds a length, `decode` reads an instruction of that length, and it is the text's.** -/
theorem fit_sound [Labels] {lo M n : Nat} {i : Instr} (h : fit lo M i = n) (hn : n ≠ 0) :
    ∃ d, decode (leBytes 15 M) = some (d, n) ∧ resolve ⟨Int64.ofNat lo, Int64.ofNat (lo + n)⟩ i = some d := by
  cases i with
  | avx => exact absurd h.symm hn
  | regular a w op =>
    unfold fit at h
    dsimp only at h
    cases ha : Nat.beq (widthEnc a) 3 <;> rw [ha] at h
    · exact absurd h.symm hn
    · obtain rfl := widthEnc_inj (b := .W64) ha
      dsimp only [Bool.cond_true] at h
      obtain ⟨p, w', r, m, hr, hp, hd⟩ := readN_ok hn h fun p w' r h0 => by
        cases h1 : Nat.beq (widthEnc w) (widthEnc w') <;> rw [h1] at h0
        · exact hn h0.symm
        · cases h2 : isOp p lo (Nat.add lo 0) op r <;> rw [h2] at h0 <;> exact hn h0.symm
      cases hw : Nat.beq (widthEnc w) (widthEnc w') <;> rw [hw] at hr
      · exact absurd hr.symm hn
      · obtain rfl := widthEnc_inj hw
        cases hop : isOp p lo (Nat.add lo m) op r <;> rw [hop] at hr
        · exact absurd hr.symm hn
        · obtain rfl : m = n := hr
          have hres := op_ok p lo (Nat.add lo m) hop
          refine ⟨_, hd fun ho => ?_, hres⟩
          obtain rfl := hp ho
          cases r <;> first | rfl | skip
          cases op
          case imul d _ _ => cases d <;> cases hop
          case shl _ c | shr _ c | sar _ c => cases c <;> cases hop
          case jmp t | call t => cases t <;> cases hop
          case prefetch t _ => cases t <;> cases hop
          case jcc =>
            simp only [isOp, Bool.cond_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at hop
            exact absurd hop.2.1 (by decide)
          all_goals cases hop

end Doppio.Bytes
