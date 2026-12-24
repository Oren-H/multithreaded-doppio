import ConLecheX86.F2.Prove.F1.PsLines2Masks
import ConLecheX86.F2.Prove.F1.PsLines2Mem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

section
variable {V : Tables2} {W : RestView} [XHost] {B S : BitVec 64} {q : PImg V (withTab W)}

theorem acc_ex (h : PAcc V (withTab W) B S q) : WrOK q.ids.ex.base (4 * q.ids.cap) := h.2.2.1.ex
theorem acc_xm (h : PAcc V (withTab W) B S q) : WrOK (xmB q.ids.ex.base) (4 * q.ids.xl) := h.2.2.1.xm

end

section
variable {S e : BitVec 64} {idx : BitVec 64} {xl : Nat}

theorem sc4 (S : BitVec 64) (idx c : BitVec 64) (hb : idx.toNat < 2 ^ 32) : (S + idx * 4#64 + c - (S + c)).toNat = 4 * idx.toNat := by
  rw [show S + idx * 4#64 + c = S + c + idx * 4#64 by ac_rfl, X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

/-- The place of an expression's mask, as the code comes to it from the expressions' map. -/
theorem xm_at (e : BitVec 64) {idx : BitVec 64} (hb : idx.toNat < 2 ^ 32) : (e + idx * 4#64 - 536868800#64 - xmB e).toNat = 4 * idx.toNat := by
  unfold xmB
  rw [show e + idx * 4#64 - 536868800#64 = e - 536868800#64 + idx * 4#64 by generalize idx * 4#64 = y; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

theorem xm_prev_at (e : BitVec 64) {idx : BitVec 64} (h0 : 0 < idx.toNat) (hb : idx.toNat < 2 ^ 32) :
    (e + idx * 4#64 - 536868804#64 - xmB e).toNat = 4 * (idx.toNat - 1) := by
  unfold xmB
  rw [show e + idx * 4#64 - 536868804#64 = e - 536868800#64 + (idx * 4#64 - 4#64) by generalize idx * 4#64 = y; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), X86WP.bv_add_sub_cancel_left, BitVec.toNat_sub, BitVec.toNat_mul,
    BitVec.toNat_ofNat]; lia

variable [XHost]

theorem xm_ok (h : WrOK (xmB e) (4 * xl)) (hl : xl ≤ 2 ^ 28) (hb : idx.toNat < xl) : WrOK (e + idx * 4#64 - 536868800#64) 4 :=
  WrOK.within h (by rw [xm_at e (by lia)]; lia)

theorem xm_prev_ok (h : WrOK (xmB e) (4 * xl)) (hl : xl ≤ 2 ^ 28) (h0 : 0 < idx.toNat) (hb : idx.toNat ≤ xl) : WrOK (e + idx * 4#64 - 536868804#64) 4 :=
  WrOK.within h (by rw [xm_prev_at e h0 (by lia)]; lia)

theorem lm_ok (h : RdTabAcc S) (hb : idx.toNat < 2 ^ 17) : WrOK (S + idx * 4#64 + 57741376#64) 4 :=
  WrOK.within h.2.2 (by unfold lmB; rw [sc4 S idx _ (by lia)]; lia)

end

/-- Place `i` of an array of words of 32 bits, as the code finds it. -/
theorem at4 (b : BitVec 64) {i : Nat} (hi : 4 * i < 2 ^ 64) : (b + BitVec.ofNat 64 i * 4#64 - b).toNat = 4 * i := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia

/-! ## The masks of the expressions and of the levels -/

section
variable {P F : SepProp} {S e idx : BitVec 64} {xm lm : List (BitVec 32)} {T : ConLecheX86.F2.Prove.F1.Masks.NTab} {k : BitVec 32} {xl : Nat}

/-- **The load of an expression's mask at its number.** -/
theorem xm_rd (h : P ⊢ MaskCells S e xm lm T xl ∗ F) (hl : xm.length = xl ∧ xl ≤ 2 ^ 28) (hb : idx.toNat < xl) :
    X86WP.MemRd (Satisfies P) (e + idx * 4#64 - 536868800#64) .W32 (xm.getD idx.toNat 0#32) := by
  have e4 : 4 * idx.toNat / 4 = idx.toNat := by lia
  unfold MaskCells at h
  rw [sepConj_assoc] at h
  have := ConLecheX86.Prove.Store.MemRd.of_words32_in h (xm_at e (idx := idx) (by lia)) (by lia) (by lia)
  rwa [e4] at this

/-- **The load of the mask before a number.** -/
theorem xm_prev_rd (h : P ⊢ MaskCells S e xm lm T xl ∗ F) (hl : xm.length = xl ∧ xl ≤ 2 ^ 28) (h0 : 0 < idx.toNat) (hb : idx.toNat ≤ xl) :
    X86WP.MemRd (Satisfies P) (e + idx * 4#64 - 536868804#64) .W32 (xm.getD (idx.toNat - 1) 0#32) := by
  have e4 : 4 * (idx.toNat - 1) / 4 = idx.toNat - 1 := by lia
  unfold MaskCells at h
  rw [sepConj_assoc] at h
  have := ConLecheX86.Prove.Store.MemRd.of_words32_in h (xm_prev_at e h0 (by lia)) (by lia) (by lia)
  rwa [e4] at this

/-- **The store of an expression's mask at its number.** -/
theorem xm_wr (h : P ⊢ MaskCells S e xm lm T xl ∗ F) (hl : xm.length = xl ∧ xl ≤ 2 ^ 28) (hb : idx.toNat < xl) :
    X86WP.MemWr (Satisfies P) (e + idx * 4#64 - 536868800#64) .W32 k (Satisfies (MaskCells S e (xm.set idx.toNat k) lm T xl ∗ F)) := by
  have e4 : 4 * idx.toNat / 4 = idx.toNat := by lia
  unfold MaskCells at h ⊢
  rw [sepConj_assoc] at h ⊢
  have := ConLecheX86.Prove.Store.MemWr.of_words32_in (v := k) h (xm_at e (idx := idx) (by lia)) (by lia) (by lia)
  rwa [e4] at this

/-- **The load of the word that says how many expressions have a mask.** -/
theorem xl_rd (h : P ⊢ MaskCells S e xm lm T xl ∗ F) : X86WP.MemRd (Satisfies P) (S + 4048#64) .W64 (BitVec.ofNat 64 xl) := by
  unfold MaskCells at h
  exact MemRd.of_pts64 (F := (ConLecheX86.Prove.Store.pointsToWords32 (xmB e) xm) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (lmB S) lm) ∗
    ((S + 4036#64) ↦₃₂ BitVec.ofNat 32 T.n) ∗ ((S + 3133440#64) ↦₆₄* ConLecheX86.F2.Prove.F1.Masks.packs T.keys T.bits) ∗ F) (entails_trans h (Entails.of_eq (by ac_rfl)))

/-- **The load of a level's mask at its number.** -/
theorem lm_rd (h : P ⊢ MaskCells S e xm lm T xl ∗ F) (hl : lm.length = 2 ^ 17) (hb : idx.toNat < 2 ^ 17) :
    X86WP.MemRd (Satisfies P) (S + idx * 4#64 + 57741376#64) .W32 (lm.getD idx.toNat 0#32) := by
  have e4 : 4 * idx.toNat / 4 = idx.toNat := by lia
  unfold MaskCells at h
  have := ConLecheX86.Prove.Store.MemRd.of_words32_in (a := lmB S) (vs := lm) (F := (ConLecheX86.Prove.Store.pointsToWords32 (xmB e) xm) ∗
    ((S + 4036#64) ↦₃₂ BitVec.ofNat 32 T.n) ∗ ((S + 3133440#64) ↦₆₄* ConLecheX86.F2.Prove.F1.Masks.packs T.keys T.bits) ∗ ((S + 4048#64) ↦₆₄ BitVec.ofNat 64 xl) ∗ F)
    (entails_trans h (Entails.of_eq (by ac_rfl))) (by unfold lmB; exact sc4 S idx _ (by lia)) (by lia) (by lia)
  rwa [e4] at this

end

/-! ## The line's word and the masks beside the tables -/

section
variable {P F : SepProp} {S ea e : BitVec 64} {a v : BitVec 32} {mn ml : List (BitVec 32)} {idx : BitVec 64}

/-- The reader's own memory without the masks. -/
def RdTs (S : BitVec 64) (g : Rd) : SepProp :=
  ((S + 2097152#64) ↦₆₄* g.kn) ∗ (X86WP.Heap.pointsToWords32 (S + 2129920#64) g.vn) ∗
    ((S + 2162688#64) ↦₆₄* g.km) ∗ (X86WP.Heap.pointsToWords32 (S + 2195456#64) g.vm) ∗
    ((S + 2359296#64) ↦₆₄* g.kl) ∗ (X86WP.Heap.pointsToWords32 (S + 2392064#64) g.vl) ∗
    ((S + 2424832#64) ↦₆₄ g.nimg) ∗ ((S + 2424840#64) ↦₆₄ g.pimg) ∗ ((S + 2424848#64) ↦₃₂ g.noff) ∗
    ((S + 2424852#64) ↦₃₂ g.last) ∗ ((S + 2424856#64) ↦₃₂ g.pnam) ∗ memRegion (S + 2424860#64) 28 ∗
    ((S + 2424888#64) ↦₆₄ g.lim) ∗ memRegion (S + 2424896#64) 128

example : True := by have := @RdTs.eq_1; trivial

/-- The masks taken out of the reader's own memory. -/
theorem rdCells_mk (S : BitVec 64) (g : Rd) : RdCells S g = (MkCells S g.macc g.mn g.ml ∗ RdTs S g) := by
  unfold RdCells RdTs; ac_rfl

/-- The line's word is no part of the rest. -/
theorem rdTs_acc (S : BitVec 64) (g : Rd) (a : BitVec 32) : RdTs S { g with macc := a } = RdTs S g := rfl

/-- The closed cell of the masks, opened by a load. -/
theorem mk_acc_rd (h : P ⊢ MkCells S a mn ml ∗ F) : X86WP.MemRd (Satisfies P) (S + 4032#64) .W32 a := by
  unfold MkCells at h
  rw [sepConj_assoc] at h
  exact MemRd.of_pts32 h

theorem mk_acc_wr (h : P ⊢ MkCells S a mn ml ∗ F) : X86WP.MemWr (Satisfies P) (S + 4032#64) .W32 v (Satisfies (MkCells S v mn ml ∗ F)) := by
  unfold MkCells at h ⊢
  rw [sepConj_assoc] at h ⊢
  exact MemWr.of_pts32 h

/-- Place `idx` of the masks beside the number texts, as the code finds it. -/
theorem mk_num_at (S : BitVec 64) {idx : BitVec 64} (hb : idx.toNat < 2 ^ 32) :
    (S + idx * 4#64 + 3112960#64 - (S + 3112960#64)).toNat = 4 * idx.toNat := by
  rw [show S + idx * 4#64 + 3112960#64 = S + 3112960#64 + idx * 4#64 by ac_rfl, X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

/-- **The load of the mask beside a number's text.** -/
theorem mk_num_rd (h : P ⊢ MkCells S a mn ml ∗ F) (hl : mn.length = 4096) (hb : idx.toNat < 4096) :
    X86WP.MemRd (Satisfies P) (S + idx * 4#64 + 3112960#64) .W32 (mn.getD idx.toNat 0#32) := by
  have e4 : 4 * idx.toNat / 4 = idx.toNat := by lia
  unfold MkCells at h
  have := X86WP.Heap.MemRd.of_words32_in (a := S + 3112960#64) (vs := mn) (F := ((S + 4032#64) ↦₃₂ a) ∗ memRegion (S + 4040#64) 8 ∗
    X86WP.Heap.pointsToWords32 (S + 3129344#64) ml ∗ F) (entails_trans h (Entails.of_eq (by ac_rfl))) (mk_num_at S (idx := idx) (by lia)) (by lia) (by lia)
  rwa [e4] at this

/-- **The store of the mask beside a number's text.** -/
theorem mk_num_wr (h : P ⊢ MkCells S a mn ml ∗ F) (hl : mn.length = 4096) (hb : idx.toNat < 4096) :
    X86WP.MemWr (Satisfies P) (S + idx * 4#64 + 3112960#64) .W32 v (Satisfies (MkCells S a (mn.set idx.toNat v) ml ∗ F)) := by
  have e4 : 4 * idx.toNat / 4 = idx.toNat := by lia
  unfold MkCells at h ⊢
  have := X86WP.Heap.MemWr.of_words32_in (a := S + 3112960#64) (vs := mn) (v := v) (F := ((S + 4032#64) ↦₃₂ a) ∗ memRegion (S + 4040#64) 8 ∗
    X86WP.Heap.pointsToWords32 (S + 3129344#64) ml ∗ F) (entails_trans h (Entails.of_eq (by ac_rfl))) (mk_num_at S (idx := idx) (by lia)) (by lia) (by lia)
  rw [e4] at this
  exact X86WP.Heap.MemWr.weaken this fun m hm => Satisfies.mono (Entails.of_eq (by ac_rfl)) hm

end

/-- The line's word holds anything for all that the loop says of itself. -/
theorem LoopCore.setAcc {V : Tables2} {W : RestView} [XHost] {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {k : Nat} {p : PState}
    {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LoopCore LG room dc x t k p q g s) (a : BitVec 32) : LoopCore LG room dc x t k p q { g with macc := a } s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩

theorem LoopRegs.setAcc {V : Tables2} {W : RestView} [XHost] {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {k : Nat} {p : PState}
    {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LoopRegs LG room dc x t k p q g s) (a : BitVec 32) : LoopRegs LG room dc x t k p q { g with macc := a } s :=
  ⟨h.1.setAcc a, h.2.1, h.2.2.1, h.2.2.2⟩

/-- A store that the proof states itself, given to the stepper. -/
theorem wpS_put [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop} (hw : MemWr (Satisfies P) a w v M)
    (k : MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hw

/-- A load that the proof states itself, given to the stepper. -/
theorem wpS_get [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

end ConLecheX86.F2.Prove.F1.PsLines2
