import ConLecheX86.F2.Prove.F7.DefeqFrame
import ConLecheX86.F2.Prove.Kept.PairPutW
import X86WP.Mech.CallRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Kept.PairTwo ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairHome
open ConLecheX86.Prove.Kept (PairImg PairCells PairOK)

namespace ConLecheX86.F2.Prove.F7.Defeq
open_if_ns ConLecheX86.Prove

variable [XHost]

omit [XHost] in
/-- The room below an entry's stack pointer, whatever the slack is. -/
theorem slack_big : 4096 ≤ cStackSlack := by unfold cStackSlack; decide

/-! ## A call with its stack from the area below -/

/-- **A call over a native contract**: the return cell and the callee's `d` bytes come from the area between `lo` and `rsp`, and go back to it. -/
theorem call_area {α : Type} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {d : Nat} (hc : c.Meets d e) {x : α} {F : SepProp} {lo : BitVec 64} (hd : d ≤ 4096) (hlo : lo.toNat + (8 + d) ≤ s.regs.rsp.toBitVec.toNat)
    (harea : StackArea lo s.regs.rsp.toBitVec)
    (hmem : P ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (c.pre x (callEntry s 0).noMem ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hargs : c.args x (callEntry s 0).noMem) (hacc : c.acc x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp := memRegion_split_below (lo := lo) (r := s.regs.rsp.toBitVec) (n := 8 + d) hlo
  have hst : StackAt d (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea.below (n := 8) (by omega)
    exact h.guard (slack := d) (by show _ ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 8).toNat; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 8#64 from rfl, hsub]; omega)
  refine wpS_callR' htgt hc (x := x) (F := memRegion lo (s.regs.rsp.toBitVec.toNat - (8 + d) - lo.toNat) ∗ F) (D := 8 + d) (Nat.le_refl _) (by omega) ?_ hal hdf hargs ?_ ?_ hacc hst
  · refine SepProp.entails_trans hmem ?_
    rw [hsp]
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + d)) (8 + d) ∗ _
    xent
  · intro s' hres
    refine wpS_ent ?_ (hret s' hres)
    rw [hsp]
    show memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + d)) (8 + d) ∗ _ ⊢ _
    xent
  · intro ra a' s' he hm
    refine hend ra a' s' he ?_
    rw [← sepConj_assoc] at hm
    exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- One ghost value out of a contract's post, under a judgement. -/
theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (SepProp.Satisfies (A ∗ (C a ∗ F)))) : wpS p Q E s (SepProp.Satisfies (A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) := by
  intro m hm
  have hm1 : m ⊨ A ∗ emp ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F) := by rw [emp_sepConj]; exact hm
  obtain ⟨a, ha, hm2⟩ := ConLecheX86.F2.Prove.Kept.PairPut.sat_open1 hm1
  rw [emp_sepConj] at hm2
  exact h a ha m hm2

/-! ## The words of the pair's set -/

/-- The address `sa` is the one of the set of `(a, b)` in the sets `p`; the places of its words. -/
structure SetAt (p : PairImg) (a b : Nat) (sa : BitVec 64) : Prop where
  adr : sa.toNat = p.base.toNat + 32 * p.set a b
  room : 4 * p.set a b + 3 < p.ws.length
  wrap : p.base.toNat + 8 * p.ws.length < 2 ^ 64

namespace SetAt
variable {p : PairImg} {a b : Nat} {sa : BitVec 64}

omit [XHost] in
theorem of_ok (h : PairOK p) (a b : Nat) : SetAt p a b (setAddr p a b) := by
  have hlg := h.lg_le
  have hlen := h.len
  have hw := h.wrap
  have hset := ConLecheX86.Prove.Kept.PmGet.set_lt p a b hlg
  have hj : 4 * p.set a b + 3 < p.ws.length := by rw [hlen]; unfold PairImg.n; omega
  refine ⟨?_, hj, hw⟩
  unfold setAddr; rw [BitVec.mul_comm 18446744072069020081#64]
  exact ConLecheX86.Prove.Kept.PmGet.adr_eq p a b hlg (by omega)

omit [XHost] in
/-- **The address in the frame is the one of the same set in a later image** of the same geometry. -/
theorem later {p' : PairImg} (h : SetAt p a b sa) (hok : PairOK p) (hok' : PairOK p') (hb : p'.base = p.base) (hl : p'.ws.length = p.ws.length) : SetAt p' a b sa := by
  have hlg : p'.lg = p.lg := by
    have h1 := hok.len
    have h2 := hok'.len
    unfold PairImg.n at h1 h2
    have e : 2 ^ p'.lg = 2 ^ p.lg := by omega
    exact (Nat.pow_right_inj (by decide)).mp e
  have hs : p'.set a b = p.set a b := by unfold PairImg.set; rw [hlg]
  exact ⟨by rw [h.adr, hb, hs], by rw [hs, hl]; exact h.room, by rw [hb, hl]; exact h.wrap⟩

omit [XHost] in
theorem w32 (h : SetAt p a b sa) : p.base.toNat + 32 * p.set a b + 32 < 2 ^ 64 := by have := h.room; have := h.wrap; omega

omit [XHost] in
theorem i0 (h : SetAt p a b sa) : (sa - p.base).toNat / 8 = 4 * p.set a b := by rw [ConLecheX86.Prove.Kept.PmGet.idx0 h.adr h.w32]; omega

omit [XHost] in
theorem i8 (h : SetAt p a b sa) : (sa + 8#64 - p.base).toNat / 8 = 4 * p.set a b + 1 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 8 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i8m (h : SetAt p a b sa) : (sa + 8#64 - p.base).toNat % 8 = 0 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 8 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i9 (h : SetAt p a b sa) : (sa + 9#64 - p.base).toNat / 8 = 4 * p.set a b + 1 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 9 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i9m (h : SetAt p a b sa) : (sa + 9#64 - p.base).toNat % 8 = 1 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 9 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i12 (h : SetAt p a b sa) : (sa + 12#64 - p.base).toNat / 8 = 4 * p.set a b + 1 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 12 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i12m (h : SetAt p a b sa) : (sa + 12#64 - p.base).toNat % 8 = 4 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 12 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i16 (h : SetAt p a b sa) : (sa + 16#64 - p.base).toNat / 8 = 4 * p.set a b + 2 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 16 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i24 (h : SetAt p a b sa) : (sa + 24#64 - p.base).toNat / 8 = 4 * p.set a b + 3 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 24 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i25 (h : SetAt p a b sa) : (sa + 25#64 - p.base).toNat / 8 = 4 * p.set a b + 3 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 25 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i25m (h : SetAt p a b sa) : (sa + 25#64 - p.base).toNat % 8 = 1 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 25 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i28 (h : SetAt p a b sa) : (sa + 28#64 - p.base).toNat / 8 = 4 * p.set a b + 3 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 28 (by decide) h.adr h.w32]; omega

omit [XHost] in
theorem i28m (h : SetAt p a b sa) : (sa + 28#64 - p.base).toNat % 8 = 4 := by rw [ConLecheX86.Prove.Kept.PmGet.idxc 28 (by decide) h.adr h.w32]; omega

omit [XHost] in
/-- The address as `pm_over` takes it. -/
theorem word (h : SetAt p a b sa) : sa = p.base + BitVec.ofNat 64 (8 * (4 * p.set a b)) := by
  have := h.w32
  apply BitVec.eq_of_toNat_eq
  rw [h.adr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

end SetAt

end ConLecheX86.F2.Prove.F7.Defeq
