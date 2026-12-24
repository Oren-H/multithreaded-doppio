import ConLecheX86.Prove.Kept.WalkAt
import ConLecheX86.F2.Prove.Kept.SidePut
import ConLecheX86.F2.Prove.Kept.KrFarX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept

theorem key_lo32 (t : SideImg) (i : Nat) : t.key i = lo32 ((SX t).slot i) := by
  show (t.slot i).toNat % 2 ^ 32 = X86WP.Heap.fld (t.slot i).toNat 0 32
  simp [X86WP.Heap.fld]

theorem side_key {t : SideImg} (h : SideOK t) (i : Nat) (hi : i < (SX t).n) (hs : (SX t).slot i ≠ 0#64) : lo32 ((SX t).slot i) ≠ 0 := by
  have h1 := h.key_pos i hi hs
  rwa [show t.key i = lo32 ((SX t).slot i) from key_lo32 t i] at h1

theorem _root_.ConLecheX86.Prove.Store.T1OK.far {t : SideImg} (h : T1OK t) : KrFarX.FarOK (SX t) := ⟨⟨_, h.ord⟩, h.lg_pos, h.lg_le, h.len, side_key h.toSideOK, SP.free h.toSideOK⟩

theorem _root_.ConLecheX86.Prove.Store.T2OK.far {t : SideImg} (h : T2OK t) : KrFarX.FarOK (SX t) := ⟨⟨_, h.ord⟩, h.lg_pos, h.lg_le, h.len, side_key h.toSideOK, SP.free h.toSideOK⟩

theorem room64 (r : BitVec 64) : memRegion (r - 64#64) 64 = (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - 56#64) 56) := by
  have h := memRegion_split_top (r := r) (n := 8) (d := 64) (by decide) (by decide)
  rw [show r - 8#64 - 56#64 = r - BitVec.ofNat 64 64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  exact h

/-- The stack area below `r`, its top `n` bytes apart. -/
theorem area_top {lo r : BitVec 64} (n : Nat) (hr : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = (memRegion lo (r.toNat - n - lo.toNat) ∗ memRegion (r - BitVec.ofNat 64 n) n) := by
  have hb := r.isLt
  have h := memRegion_split lo (r.toNat - n - lo.toNat) n (by lia)
  rw [show r.toNat - n - lo.toNat + n = r.toNat - lo.toNat by lia] at h
  rw [h]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

/-- **The room of a call beside a table's cells**: an equation of the knot's cells that holds beside nothing holds beside the frame `F`, the stack area and the rest, and there the area's top
`n` bytes stand apart. -/
theorem with_room {K W C F0 F R : SepProp} {lo r : BitVec 64} (n : Nat) (h0 : (K ∗ W ∗ emp) = (C ∗ F0)) (hr : lo.toNat + n ≤ r.toNat) :
    (K ∗ W ∗ (F ∗ memRegion lo (r.toNat - lo.toNat) ∗ R)) = (C ∗ (memRegion (r - BitVec.ofNat 64 n) n ∗ (F0 ∗ F ∗ memRegion lo (r.toNat - n - lo.toNat) ∗ R))) := by
  rw [sepConj_emp] at h0
  rw [area_top n hr, ← sepConj_assoc K W, h0]
  ac_rfl

/-- A word of 32 bits goes through a 32-bit register unchanged. -/
theorem word32 {v : BitVec 64} (h : v.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 v) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

/-- The other cells beside the ones that hold beside nothing. -/
theorem with_area {K W C F0 M : SepProp} (h0 : (K ∗ W ∗ emp) = (C ∗ F0)) : (K ∗ W ∗ M) = (C ∗ (F0 ∗ M)) := by
  rw [sepConj_emp] at h0
  rw [← sepConj_assoc K W, h0, sepConj_assoc]

/-- `testb $127; jne`: inside the group. -/
theorem grp_ne {r : BitVec 64} {q : Nat} (hr : r.toNat = 8 * q) (h : (BitVec.setWidth 8 r &&& 127#8 == 0#8) = false) : q % 16 ≠ 0 := by
  intro h0
  rw [(Path.low7 hr).2 h0] at h
  exact absurd h (by decide)

/-- `testb $127`, not taken: the group's end. -/
theorem grp_eq {r : BitVec 64} {q : Nat} (hr : r.toNat = 8 * q) (h : BitVec.setWidth 8 r &&& 127#8 = 0#8) : q % 16 = 0 := (Path.low7 hr).1 h

/-- The state behind a call of `kr_far` from `s` that came back in `s1`. -/
def farAfter (s s1 : MachineData) : MachineData := { s with regs := { s.regs with rax := s1.regs.rax }, zmms := s1.zmms, status := s1.status, dmem := s1.dmem }

variable [XHost]

/-- **Behind the call of `kr_far`**: the answer's facts as a premise, the state said by the caller's own. -/
theorem far_back {oB oM : BitVec 64} {x : KrFarX.FarArgs} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s s1 : MachineData} {A B F : SepProp} (hdf : s.df = false)
    (h : s1.regs.rax.toBitVec.toNat = 8 * x.X.stop x.h → wpS p Q E (farAfter s s1) (Satisfies (A ∗ B ∗ KrFarX.FarCells oB oM s.regs.r14.toBitVec x.X ∗ F))) :
    wpS p Q E (afterCall s s1) (Satisfies (A ∗ B ∗ (KrFarX.farC oB oM).post x (callEntry s 0).noMem (afterCall s s1).noMem ∗ F)) := by
  intro m hm
  simp only [KrFarX.farC] at hm
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm] at hm
  obtain ⟨m0, hm0, hu⟩ := hm
  rw [pure_sepConj] at hm0
  obtain ⟨⟨hax, hr⟩, hm0⟩ := hm0
  have hm : m ⊨ _ := ⟨m0, hm0, hu⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hr
  simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hax e1 e2 e3 e4 e5 e6 e7 e8 hm
  have hst : afterCall s s1 = farAfter s s1 := by simp only [afterCall, farAfter, e1, e2, e3, e4, e5, e6, e7, e8, hdf]
  rw [hst]
  exact h hax m hm

/-- **The call of a door of `kr_far`**, its 64 bytes of stack and the table's three cells apart from the rest `F`; the state behind it is the caller's but for `rax`, the flags and the vectors. -/
theorem wpS_far {oB oM : BitVec 64} {l : String} {aw : Width} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {X : XImg} {h : Nat}
    (hfar : (KrFarX.farC oB oM).Meets 56 (Kraken.Labels.label! l)) (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗ (KrFarX.FarCells oB oM s.regs.r14.toBitVec X ∗ F))
    (hdi : s.regs.rdi.toBitVec.toNat = h) (hh : h < 2 ^ 32) (hok : KrFarX.FarOK X) (hb : X.Behind h) (hdf : s.df = false) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)
    (hstk : StackAt 56 (s.regs.rsp.toBitVec - 8#64)) (hS : RdOK s.regs.r14.toBitVec 4096) (hT : RdOK X.mbase (8 * X.slots.length))
    (hret : ∀ s1 : MachineData, s1.regs.rax.toBitVec.toNat = 8 * X.stop h →
      wpS rest Q E (farAfter s s1) (Satisfies (memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗ (KrFarX.FarCells oB oM s.regs.r14.toBitVec X ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) :: rest) Q E s (Satisfies P) := by
  xcallHe hfar with (⟨X, h⟩ : KrFarX.FarArgs) (frame := F1)
  case hd => decide
  case hmem =>
    refine entails_trans hP ?_
    rw [room64]
    simp only [KrFarX.farC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hacc => exact ⟨hS, hT⟩
  case hstk => exact hstk
  case hargs => exact ⟨hdi, hh, hok, hb⟩
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 _
    refine far_back hdf (fun hax => wpS_conseq (fun m hm => ?_) (hret s1 hax))
    rw [room64]
    simp only [Reg64s.get64] at hm
    xsep hm

end ConLecheX86.F2.Prove.Kept
