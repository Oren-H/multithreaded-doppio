module

public import Doppio.Bytes.Walk

open Kraken.X64

/-!
# `resolve` keeps the meaning of an instruction

`Holds` compares what `decode` reads from the bytes with `resolve` of the instruction of the text. This file shows
that `resolve` changes nothing that Kraken's semantics looks at: at the same addresses and with the same labels,
the resolved instruction has the meaning of the instruction of the text (`resolve_meaning`). So `resolve` is not
a part of what the theorems about the bytes ask a reader to trust: what is left to trust is that a
processor runs the bytes as `Decoded.interp` says of what `decode` reads from them.
-/

@[expose] public section

namespace Doppio.Bytes

open Kraken (Labels label!)

/-- **What a decoded instruction means** at the addresses `p`: an instruction of Kraken's syntax what Kraken's
semantics says (`Instr.interp`); a conditional jump over `rel` bytes a jump to the end of the instruction plus
`rel` when the condition holds, the next instruction when it does not (after the same check that the
instruction's own bytes may be executed). A system call has no meaning here: Kraken has none for it, and what the
operating system does is not in this model (`unimplemented`, at which no run goes on). -/
def Decoded.interp [Labels] (d : Decoded) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  match d with
  | .instr i => i.interp s p next jmp
  | .jcc cc rel =>
    Kraken.Effects.require_exec_access p fun _ => if cc.interp s.status then jmp (p.upper + rel) s else next s
  | .syscall => .unimplemented "syscall: Kraken has no meaning for a system call"

/-- Cutting a 64-bit number to its low `k` bits first does not change its low `k` bits. -/
theorem truncate_low (x : BitVec 64) (k : Nat) (hk : k ≤ 64) :
    (Int64.ofNat (x.toNat % 2 ^ k)).toBitVec.truncate k = x.truncate k := by
  apply BitVec.eq_of_toNat_eq
  have h : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  simp only [Int64.toBitVec_ofNat', BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ h, Nat.mod_mod]

section

variable [Labels] (p : Std.Rco Int64)

theorem numAddr_interp [AddressSize] (a : AddrExpr) (s : Reg64s) : (numAddr p a).interp s p = a.interp s p :=
  rfl

theorem numRM_interp [AddressSize] {w : Width} (o : RegOrMem w) (s : MachineData)
    (ret : w.type → MachineData → Effects) : (numRM p o).interp s p ret = o.interp s p ret := by
  cases o <;> rfl

theorem numRM_set [AddressSize] {w : Width} (d : RegOrMem w) (s : MachineData) (v : w.type)
    (ret : MachineData → Effects) : s.set (numRM p d) v p ret = s.set d v p ret := by
  cases d <;> rfl

theorem numOperand_interp [AddressSize] {w : Width} (o : Operand w) (s : MachineData)
    (ret : w.type → MachineData → Effects) : (numOperand p o).interp s p ret = o.interp s p ret := by
  cases o with
  | regOrMem m => exact numRM_interp p m s ret
  | imm v =>
    show ret (((numImm p w v).interp! p).toBitVec.truncate _) s = ret ((v.interp! p).toBitVec.truncate _) s
    congr 1
    cases w <;> exact truncate_low _ _ (by decide)

theorem numCount_interp (c : ShiftCountExpr) (s : MachineData) : (numCount p c).interp s p = c.interp s p := by
  cases c with
  | cl => rfl
  | imm8 v =>
    show ((numImm p .W8 v).interp! p).toBitVec.take _ = (v.interp! p).toBitVec.take _
    exact truncate_low _ 8 (by decide)

/-- An operation with its constants as numbers has the meaning of the operation. -/
theorem numOperation_interp [AddressSize] {w : Width} (op op' : Operation w) (h : numOperation p op = some op')
    (s : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    op'.interp p s next jmp = op.interp p s next jmp := by
  cases op
  case jmp t => cases t <;> cases h; rfl
  case call t => cases t <;> cases h; rfl
  case imul d s1 s2 =>
    cases h
    cases d <;> simp only [Operation.interp, numOperand_interp, numRM_interp, numRM_set, Option.map]
  case xchg d r =>
    cases d with
    | reg _ => cases h; rfl
    | mem _ => cases h; rfl
  case shl d c =>
    cases h
    simp only [Operation.interp, numRM_interp, numRM_set, ShiftCountExpr.interpMasked, numCount_interp]
    rfl
  case shr d c =>
    cases h
    simp only [Operation.interp, numRM_interp, numRM_set, ShiftCountExpr.interpMasked, numCount_interp]
    rfl
  case sar d c =>
    cases h
    simp only [Operation.interp, numRM_interp, numRM_set, ShiftCountExpr.interpMasked, numCount_interp]
    rfl
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (cases h; simp only [Operation.interp, numOperand_interp, numRM_interp, numRM_set]; done)

/-- **`resolve` keeps the meaning**: when `resolve` gives `d` for the instruction `i` of the text at the
addresses `p`, then `d` means at `p` what Kraken's semantics says of `i` at `p`, in every state and with every
continuation. -/
theorem resolve_meaning (i : Instr) (d : Decoded) (h : resolve p i = some d)
    (s : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    d.interp s p next jmp = i.interp s p next jmp := by
  cases i with
  | avx a w op => simp [resolve] at h
  | regular a w op =>
    simp only [resolve] at h
    split at h
    · rename_i ha
      subst ha
      split at h
      · rename_i cc l
        split at h
        · rename_i hw
          subst hw
          cases h
          have e : p.upper + (label! l - p.upper) = label! l := by
            rw [Int64.add_comm, Int64.sub_add_cancel]
          simp only [Decoded.interp, Instr.interp, Operation.interp, e]
        · simp at h
      · cases hop : numOperation p op with
        | none => simp [hop] at h
        | some op' =>
          simp only [hop, Option.map_some, Option.some.injEq] at h
          subst h
          have e := @numOperation_interp _ p (AddressSize.mk .W64) w op op' hop s next jmp
          simp only [Decoded.interp, Instr.interp, e]
    · simp at h

end

end Doppio.Bytes
