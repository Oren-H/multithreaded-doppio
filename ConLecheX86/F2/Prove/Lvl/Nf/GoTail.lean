import ConLecheX86.F2.Prove.Lvl.Nf.GoState
import ConLecheX86.F2.Prove.Lvl.Nf.Table
import X86WP.Loop.Tactic

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

variable [XHost]

/-! ## The frame of 72 bytes -/

theorem Env.stk {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (h : Env x d lo t) : RdOK (bas t) 80 ∧ WrOK (bas t) 80 :=
  h.area.guard (slack := 72) (by have := h.room; lia)

theorem Env.bas {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (h : Env x d lo t) : (bas t).toNat + 72 = t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec = Nf.bas t + 72#64 ∧
    lo.toNat + (80 * d + 72) ≤ (Nf.bas t).toNat := by
  have h1 := bas_toNat h.room
  have h2 := h.room
  exact ⟨h1, by unfold Nf.bas; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by lia⟩

omit [XHost] in
/-- The body's memory with nothing said of the locals. -/
theorem BM_any {x : GoA} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t : MachineData} {L : SepProp} {f : Fr} (h : L ⊢ anyL (bas t)) : BM x lo R ra t L f ⊢ BM x lo R ra t (anyL (bas t)) f :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h))

/-- **The body's memory at the return.** -/
theorem BM_back {x : GoA} {d : Nat} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t : MachineData} (hE : Env x d lo t) (f : Fr) :
    BM x lo R ra t (anyL (bas t)) f ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F f) ∗ R)) := by
  obtain ⟨h1, h2, h3⟩ := hE.bas
  have e1 : memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) = memRegion lo ((bas t).toNat - lo.toNat) ∗ (memRegion (bas t) 64 ∗ memRegion (bas t + 64#64) 8) := by
    rw [← h1, show (bas t).toNat + 72 - lo.toNat = ((bas t).toNat - lo.toNat) + 72 by lia, memRegion_split lo _ 72 (by have := t.regs.rsp.toBitVec.isLt; lia)]
    have e2 : lo + BitVec.ofNat 64 ((bas t).toNat - lo.toNat) = bas t := by
      apply BitVec.eq_of_toNat_eq
      have := (bas t).isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [e2, show (72 : Nat) = 64 + 8 from rfl, memRegion_split (bas t) 64 8 (by decide)]
  unfold BM anyL
  rw [e1, h2]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
  xent

omit [XHost] in
/-- Two states with the same `rax` and `rdx` (said by registers: the states themselves are never compared). -/
theorem Found.congr {F : BitVec 64} {r : Option (Nat × Nat)} {s s' : MachineData} (h : Found F r s) (ha : s'.regs.rax = s.regs.rax) (hd : s'.regs.rdx = s.regs.rdx) : Found F r s' := by
  cases r with
  | none => exact (congrArg UInt64.toBitVec ha).trans h
  | some q => exact ⟨(congrArg UInt64.toBitVec ha).trans h.1, (congrArg UInt64.toBitVec hd).trans h.2⟩

/-! ## Numbers -/

omit [XHost] in
/-- The low 32 bits of a place's offset from the frame. -/
theorem off_word {F : BitVec 64} {i : Nat} (hi : i ≤ 5200) : (BitVec.setWidth 32 (At (F + 33096#64) i - F)).toNat = 33096 + 40 * i := by
  unfold At
  rw [show F + 33096#64 + BitVec.ofNat 64 (40 * i) - F = 33096#64 + BitVec.ofNat 64 (40 * i) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The handle's home, for the product as the code has made it (`w` stands for it: the kernel must never compare two states with this product written out). -/
theorem home_word {b w : BitVec 64} {h : Nat} (hb : b.toNat = h) (hw : b * 11400714819323198485#64 = w) : (w >>> 53).toNat = home h := by
  have h2 : b = BitVec.ofNat 64 h := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hb]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  unfold home
  rw [← hw, h2]

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 2000000 in
theorem r_fail (f : Fr) : Goal x d lo R ra t (.fail f) := by
  xenter hk
  obtain ⟨hE, hG, hL, hrun⟩ := hpre
  obtain ⟨b1, b2, b3⟩ := hE.bas
  obtain ⟨hrs, hws⟩ := hE.stk
  have hsp := hG.sp
  have hback := BM_back (R := R) (ra := ra) hE f
  simp only [cutMem]
  unfold BM
  rw [← hsp] at hrs hws ⊢
  xrun hk
  xend
  refine Proc.out_ret (c := goAt (d + 1)) f (by lia) hE.top ?_ hG.df ⟨rfl, hG.rbp, hG.r14, hG.r15⟩ ⟨hL, ?_⟩ ?_
  · show s.regs.rsp.toBitVec + 80#64 = _
    rw [b2, hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hrun]; rfl
  · refine Satisfies.mono hback ?_
    unfold BM
    rw [← hsp]
    exact hm

end

end ConLecheX86.F2.Prove.Lvl.Nf
