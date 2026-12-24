import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.F2.Prove.F1.Gap.Steps
import ConLecheX86.F2.Prove.F1.MaskMode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdImg any_absorb)
open ConLecheX86.F2.Prove.F1.Masks (lmask beyond)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F1.Gap

/-- The id has a mask. -/
theorem lmask_of_lt {l : List (BitVec 32)} {u : BitVec 64} (hl : l.length = 2 ^ 17) (h : u.ult 131072#64 = true) : u.toNat < l.length ∧ l.getD u.toNat 0#32 = lmask l u.toNat := by
  have hu : u.toNat < 131072 := by simpa only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] using h
  have hu' : u.toNat < l.length := by rw [hl]; exact hu
  refine ⟨hu', ?_⟩
  rw [lmask, ite_eq_left hu']

/-- It has none. -/
theorem lmask_of_ge {l : List (BitVec 32)} {u : BitVec 64} (hl : l.length = 2 ^ 17) (h : u.ult 131072#64 = false) : beyond = lmask l u.toNat := by
  have hu : 131072 ≤ u.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
    omega
  rw [lmask, ite_eq_right (by rw [hl]; exact Nat.not_lt.mpr hu)]

/-- A give-up behind the push: what lay before the caller's cells is anything. -/
theorem away8 {A B C D E F G H R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ (B ∗ (C ∗ (D ∗ (E ∗ (F ∗ (G ∗ (H ∗ R)))))))) : m ⊨ anyHeap ∗ R :=
  any_absorb (any_absorb (any_absorb (any_absorb (away4 hm))))

variable [XHost]

/-- What an applier was given, of its entry's state `t`. -/
structure Asked {α : Type} (c : Contract α) (d : Nat) (x : α) (t : MachineData) : Prop where
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  args : c.args x t
  acc : c.acc x t
  stk : StackAt d t.regs.rsp.toBitVec

omit [XHost] in
/-- The registers behind the push of the line's id: the operands as at the entry (`rdi` is the first node's soon). -/
structure PushRegs (cap : Nat) (b : BitVec 64) (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  kept : Kept t s
  rsi : s.regs.rsi = t.regs.rsi
  rdx : s.regs.rdx = t.regs.rdx
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 cap
  r10 : s.regs.r10.toBitVec = b

/-- The memory behind the push; `C`: the ids' cells. -/
def PushMem {V : Tables2} (dg : Nat) (img : StoreImg2) (vi : V.Img) (C R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
    (memRegion (t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dg) dg ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ (V.cells t.regs.r14.toBitVec vi ∗ (C ∗ R))))))

end ConLecheX86.F2.Prove.F1.Gap
