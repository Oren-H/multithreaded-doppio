import ConLecheX86.F2.Prove.Lvl.FlatCuts
import ConLecheX86.Prove.F11.RoomArm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat

namespace ConLecheX86.F2.Prove.Lvl.Flat

theorem cat {P Q : SepProp} {a a' : BitVec 64} {n m : Nat} (hP : P ⊢ memRegion a n) (hQ : Q ⊢ memRegion a' m) (ha : a + BitVec.ofNat 64 n = a') (h : n + m ≤ 2 ^ 64) :
    P ∗ Q ⊢ memRegion a (n + m) := by
  rw [memRegion_split a n m h, ha]; exact sepConj_mono hP hQ

theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

/-- The frame's 5,224 bytes, from its cells. -/
theorem frame_back {F : BitVec 64} {cl : BitVec 32} {T ws : List (BitVec 32)} {A B : List (BitVec 64)} {v1 v2 v3 v4 : BitVec 64} (hT : T.length = 64) (hA : A.length = 8)
    (hB : B.length = 8) (hw : ws.length = 1200) (hF : F.toNat + 5224 < 2 ^ 64) :
    (F ↦₃₂ cl) ∗ memRegion (F + 4#64) 4 ∗ (X86WP.Heap.pointsToWords32 (F + 8#64) T) ∗ ((F + 264#64) ↦₆₄* A) ∗ ((F + 328#64) ↦₆₄* B) ∗ (X86WP.Heap.pointsToWords32 (F + 392#64) ws) ∗
      ((F + 5192#64) ↦₆₄ v4) ∗ ((F + 5200#64) ↦₆₄ v3) ∗ ((F + 5208#64) ↦₆₄ v2) ∗ ((F + 5216#64) ↦₆₄ v1) ⊢ memRegion F 5224 := by
  have eT := ConLecheX86.F2.Prove.F11.Dmatch.Tcm.words32_memRegion T (F + 8#64) (by lia)
  have eW := ConLecheX86.F2.Prove.F11.Dmatch.Tcm.words32_memRegion ws (F + 392#64) (by lia)
  have eA := X86WP.Heap.region_of_words64 A (F + 264#64) (by lia)
  have eB := X86WP.Heap.region_of_words64 B (F + 328#64) (by lia)
  rw [hT] at eT; rw [hw] at eW; rw [hA] at eA; rw [hB] at eB
  rw [show (5224 : Nat) = 4 + (4 + (4 * 64 + (8 * 8 + (8 * 8 + (4 * 1200 + (8 + (8 + (8 + 8)))))))) by decide]
  refine cat (pts32_region _ _) (cat (entails_refl _) (cat eT (cat eA (cat eB (cat eW (cat (pointsTo64_memRegion _ _) (cat (pointsTo64_memRegion _ _)
    (cat (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) ?_ (by decide)) ?_ (by decide)) ?_ (by decide)) ?_ (by decide)) ?_ (by decide)) ?_ (by decide)) ?_ (by decide)) ?_ (by decide)) rfl (by decide)
  all_goals (rw [BitVec.add_assoc]; rfl)

/-- **The end**: the frame is bytes of the stack area again. -/
theorem mem_back [XHost] {x : Args} {R : SepProp} {ra : Int64} {t : MachineData} {o : G} (hE : Env x t) (hT : o.T.length = 64) (hA : o.A.length = 8)
    (hB : o.B.length = 8) (hw : o.ws.length = 1200) :
    Mem x R ra t o (fp t) ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Cells x t.regs.rsp.toBitVec ∗ R := by
  have h1 := hE.fp_toNat
  have h2 := hE.room
  have h3 := t.regs.rsp.toBitVec.isLt
  have e : t.regs.rsp.toBitVec = fp t + 5224#64 := by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr : t.regs.rsp.toBitVec.toNat - x.lo.toNat = ((fp t).toNat - x.lo.toNat) + 5224 := by lia
  unfold Cells Mem
  rw [hr, memRegion_split x.lo _ _ (by lia), show x.lo + BitVec.ofNat 64 ((fp t).toNat - x.lo.toNat) = fp t by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia]
  rw [show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) = ((fp t + 5224#64) ↦₆₄ ra.toBitVec) by rw [← e]]
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (frame_back (F := fp t) (cl := o.cl) (v1 := t.regs.rbx.toBitVec)
    (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec) hT hA hB hw (by lia))))))
  xent

/-- The words of a stretch. -/
theorem region_words (k : Nat) (a : BitVec 64) (h : 4 * k ≤ 2 ^ 64) : memRegion a (4 * k) ⊢ ∃∗ vs : List (BitVec 32), ⌜vs.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a vs :=
  ConLecheX86.F2.Prove.F11.Dmatch.Tcm.memRegion_words32 k a h

/-- Eight cells side by side. -/
theorem region8 (a : BitVec 64) : memRegion a 64 = memRegion a 8 ∗ memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8 ∗
    memRegion (a + 40#64) 8 ∗ memRegion (a + 48#64) 8 ∗ memRegion (a + 56#64) 8 := by
  have h : ∀ (b : BitVec 64) (n : Nat), 8 + n ≤ 2 ^ 64 → memRegion b (8 + n) = memRegion b 8 ∗ memRegion (b + 8#64) n := fun b n hn => memRegion_split b 8 n hn
  have e : memRegion a 64 = memRegion a (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))) := rfl
  rw [e, h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide)]
  simp only [BitVec.add_assoc]
  rfl

/-- A stretch below `r` cut in two. -/
theorem cut_below (r : BitVec 64) (c n m T c' : Nat) (h1 : n + m = T) (h2 : c' + n = c) (h3 : T ≤ 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 c) T = memRegion (r - BitVec.ofNat 64 c) n ∗ memRegion (r - BitVec.ofNat 64 c') m := by
  subst h1 h2
  rw [memRegion_split _ _ _ h3]
  congr 2
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 c' = p
  generalize BitVec.ofNat 64 n = q
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **The frame below `r`**, as its fields. -/
theorem frame_open (r : BitVec 64) : memRegion (r - 5224#64) 5224 = memRegion (r - 5224#64) 4 ∗ memRegion (r - 5220#64) 4 ∗ memRegion (r - 5216#64) 256 ∗
    memRegion (r - 4960#64) 64 ∗ memRegion (r - 4896#64) 64 ∗ memRegion (r - 4832#64) 4800 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [cut_below r 5224 4 5220 5224 5220 (by decide) (by decide) (by decide), cut_below r 5220 4 5216 5220 5216 (by decide) (by decide) (by decide),
    cut_below r 5216 256 4960 5216 4960 (by decide) (by decide) (by decide), cut_below r 4960 64 4896 4960 4896 (by decide) (by decide) (by decide),
    cut_below r 4896 64 4832 4896 4832 (by decide) (by decide) (by decide), cut_below r 4832 4800 32 4832 32 (by decide) (by decide) (by decide),
    cut_below r 32 8 24 32 24 (by decide) (by decide) (by decide), cut_below r 24 8 16 24 16 (by decide) (by decide) (by decide), cut_below r 16 8 8 16 8 (by decide) (by decide) (by decide)]

/-- Eight zero words. -/
theorem eight (a : BitVec 64) : (a ↦₆₄* List.replicate 8 0#64) = (a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ ((a + 24#64) ↦₆₄ 0#64) ∗ ((a + 32#64) ↦₆₄ 0#64) ∗
    ((a + 40#64) ↦₆₄ 0#64) ∗ ((a + 48#64) ↦₆₄ 0#64) ∗ ((a + 56#64) ↦₆₄ 0#64) := by
  show (a ↦₆₄* [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]) = _
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc]
  rfl

end ConLecheX86.F2.Prove.Lvl.Flat
