import ConLecheX86.Hand.Prove.Lpu.Cuts
import ConLecheX86.F2.Prove.F9.LpOut
import ConLecheX86.F2.Prove.F9.LpSet2
import ConLecheX86.Prove.F9.LpFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp

namespace ConLecheX86.Hand.Prove.Lpu

/-- The slot number of a handle: its bits 1..20 (the slot's index is twice it). -/
def uslot (h : BitVec 64) : Nat := (h.toNat / 2) % 2 ^ 20

theorem uslot_lt (h : BitVec 64) : uslot h < 2 ^ 20 := by
  unfold uslot
  omega

/-- The register's index is twice the slot number. -/
theorem uidx_toNat (h : BitVec 64) : (uidx h).toNat = 2 * uslot h := by
  unfold uidx uslot
  have e0 : (h &&& 2097150#64) &&& (h &&& 1#64) = 0#64 := by
    rw [show (h &&& 2097150#64) &&& (h &&& 1#64) = (h &&& h) &&& (2097150#64 &&& 1#64) by ac_rfl,
      BitVec.and_self, show (2097150#64 &&& 1#64) = 0#64 by decide, BitVec.and_zero]
  have e1 : (h &&& 2097150#64) + (h &&& 1#64) = h &&& 2097151#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ e0, ← BitVec.and_or_distrib_left]
    rfl
  have e2 := congrArg BitVec.toNat e1
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e2
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hle : h.toNat &&& 2097150 % 2 ^ 64 ≤ 2097150 := Nat.and_le_right
  rw [show (2097151 % 2 ^ 64 : Nat) = 2 ^ 21 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (1 % 2 ^ 64 : Nat) = 1 by decide, Nat.and_one_is_mod] at e2
  omega

theorem uslot_words (h : BitVec 64) : 2 * uslot h + 1 < tWords := by
  have := uslot_lt h
  unfold tWords; omega

/-- The register after `movl` and `andl $0x1ffffe` holds the slot index. -/
theorem idx_eq (h : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 h &&& 2097150#32) = uidx h := by
  apply BitVec.eq_of_toNat_eq
  unfold uidx
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have hle : h.toNat &&& 2097150 % 2 ^ 64 ≤ 2097150 := Nat.and_le_right
  rw [show (2097150 % 2 ^ 32 : Nat) = 2097150 % 2 ^ 32 from rfl, ← Nat.and_mod_two_pow,
    show (2097150 % 2 ^ 64 : Nat) = 2097150 by decide] at *
  omega

/-- The same, when the handle was loaded as a 32-bit word: `movl` of the word, then `andl $0x1ffffe`. -/
theorem idx_eq32 (w : BitVec 32) : BitVec.setWidth 64 (w &&& 2097150#32) = uidx (BitVec.setWidth 64 w) := by
  rw [← idx_eq]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := w.isLt
  omega

theorem uoff_toNat (h : BitVec 64) : (uoff h).toNat = 16 * uslot h := by
  unfold uoff
  have := uslot_lt h
  rw [BitVec.toNat_mul, uidx_toNat, BitVec.toNat_ofNat]
  omega

/-- The slot's key word address: the table plus `16 * uslot h`. -/
theorem slot_key (x : UArgs) (h : BitVec 64) :
    slotA x h + tOff = (x.R + tOff) + BitVec.ofNat 64 (16 * uslot h) := by
  have hu := uslot_lt h
  have hR' := x.R.isLt
  unfold slotA tOff
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, uoff_toNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- The slot's mask word address. -/
theorem slot_mask (x : UArgs) (h : BitVec 64) :
    slotA x h + tOff8 = (x.R + tOff) + BitVec.ofNat 64 (16 * uslot h) + 8#64 := by
  rw [← slot_key x h, BitVec.add_assoc]
  rfl

variable [XHost]

omit [XHost] in
theorem u_post_intro {x : UArgs} {s : MachineData} {D : List Handle} {dw : List (BitVec 32)}
    {ws : List (BitVec 64)} {r : BitVec 64} (hok : UPost x s D dw ws) :
    UCells x D dw ws r ⊢ ∃∗ D' : List Handle, ∃∗ dw' : List (BitVec 32), ∃∗ ws' : List (BitVec 64),
      ⌜UPost x s D' dw' ws'⌝ ∗ UCells x D' dw' ws' r :=
  X86WP.Heap.Entails.sepExists_right D (X86WP.Heap.Entails.sepExists_right dw
    (X86WP.Heap.Entails.sepExists_right ws (SepProp.pure_intro hok)))

/-- **A return with nothing pushed**, the region at `D`, `dw`, `ws`. -/
theorem u_ret0 {x : UArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {D : List Handle}
    {dw : List (BitVec 32)} {ws : List (BitVec 64)}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : UPost x st.noMem D dw ws)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (UCells x D dw ws t.regs.rsp.toBitVec ∗ R)) :
    lpuC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left (u_post_intro hok)))

/-- **A return after the pops**: the three pushed words go back into the stack area. -/
theorem u_ret3 {x : UArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {D : List Handle}
    {dw : List (BitVec 32)} {ws : List (BitVec 64)} (hlo : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : UPost x st.noMem D dw ws)
    (hm : st.dmem ⊨ Mem3 x R ra t D dw ws) :
    lpuC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine u_ret0 (D := D) (dw := dw) (ws := ws) hrsp hdf hsaved hkept hok (SepProp.Satisfies.mono ?_ hm)
  simp only [Mem3, UCells]
  have hm3 := ConLecheX86.Prove.F9.Lp.frame3_merge hlo t.regs.rbp.toBitVec t.regs.r13.toBitVec
  rw [memRegion_zero]
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
      (pointsTo64_memRegion _ _) (SepProp.entails_refl _))))) ?_
  refine SepProp.entails_trans (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ emp ∗
        (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ RCells x.R D dw ws) ∗
          (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
            memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R)) (by xent) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left hm3)))) ?_
  xent

/-- **A give-up at `cl_exhausted`** with `r14`, `r15`, `df` and the machine constants as at the entry. -/
theorem u_exh {x : UArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {A B : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ A ∗ (B ∗ R)) :
    lpuC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  rw [← SepProp.sepConj_assoc] at hm
  exact Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩,
    SepProp.Satisfies.mono (SepProp.sepConj_mono_left (X86WP.Heap.SepProp.entails_anyHeap _)) hm⟩

end ConLecheX86.Hand.Prove.Lpu
