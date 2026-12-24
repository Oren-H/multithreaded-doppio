import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

/-! ## Helpers -/

omit [XHost] in
/-- `a.ult b = false` on small numbers. -/
theorem ra_ult_falseK {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false) : b ≤ a := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_false_iff_not] at h
  lia

omit [XHost] in
/-- `getD` of a `set`. -/
theorem ra_gsK (l : List (BitVec 64)) (i j : Nat) (v d : BitVec 64) :
    (l.set i v).getD j d = if i = j ∧ j < l.length then v else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

omit [XHost] in
/-- The grant of 664 bytes below the entry `rsp`: the four pushed words, then the 632 bytes of locals. -/
theorem ra_grant664K (r : BitVec 64) :
    memRegion (r - 664#64) 664 =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion (r - 664#64) 632))) := by
  have e1 : r - 664#64 + BitVec.ofNat 64 632 = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    have := r.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq
    have := r.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    have := r.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    have := r.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have h1 := memRegion_split (r - 664#64) 632 32 (by lia)
  have h2 := memRegion_split (r - 32#64) 8 24 (by lia)
  have h3 := memRegion_split (r - 24#64) 8 16 (by lia)
  have h4 := memRegion_split (r - 16#64) 8 8 (by lia)
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  simp only [Nat.reduceAdd] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ac_rfl

/-- The 632 bytes of locals are 79 words. -/
theorem ra_region632K (q : BitVec 64) :
    memRegion q 632 = (∃∗ ws : List (BitVec 64), ⌜ws.length = 79⌝ ∗ (q ↦₆₄* ws)) :=
  region_words q 79 (by lia)

omit [XHost] in
/-- The locals brought to the front of the entry's memory. -/
theorem ra_frontK (A B1 B2 B3 B4 G P : SepProp) :
    A ∗ ((B1 ∗ (B2 ∗ (B3 ∗ (B4 ∗ G)))) ∗ P) = G ∗ (A ∗ (B1 ∗ (B2 ∗ (B3 ∗ (B4 ∗ P))))) := by
  ac_rfl

/-- **Opening a ghost of the memory** before stepping: an existential under a pure fact at the front. -/
theorem ra_openK {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {C : α → SepProp} {φ : α → Prop} {F : SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a ∗ F))) :
    wpS p Q E s (Satisfies ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) := by
  intro m hm
  obtain ⟨hp, hh, hk⟩ := hm
  rw [sepExists_sepConj] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc, pure_sepConj] at hh
  exact h a hh.1 m ⟨hp, hh.2, hk⟩

omit [XHost] in
/-- One factor of a memory fact kept, everything else forgotten. -/
theorem ra_pickK {W F : SepProp} {m : Mem 64} (h : m ⊨ anyHeap ∗ (W ∗ F)) : m ⊨ W ∗ anyHeap := by
  rw [sepConj_left_comm] at h
  exact Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) h

/-- Keep the factor the goal names in a memory fact, forget the rest. -/
macro "ra_keepK " h:ident : tactic =>
  `(tactic| (replace $h := any_frame $h;
             repeat (first | exact ra_pickK $h | replace $h := any_absorb $h)))

omit [XHost] in
/-- A list of 32-bit cells in a satisfied memory bounds its own length. -/
theorem ra_len32K {a : BitVec 64} {vs : List (BitVec 32)} {F : SepProp} {m : Mem 64}
    (h : m ⊨ (ConLecheX86.Prove.Store.pointsToWords32 a vs) ∗ F) : 4 * vs.length ≤ 2 ^ 64 := by
  rw [pointsToWords32_eq_u32Bytes] at h
  have hl := sat_length h
  rwa [u32Bytes_length] at hl

/-- The contract's `pre` written out. -/
theorem ra_hoistC_preK (x : HArgs hoistV) (u : MachineData) :
    (hoistC hoistV).pre x u =
      (StoreCells2 u.regs.r15.toBitVec u.regs.r14.toBitVec x.img ∗
        (DeclCells u.regs.r14.toBitVec x.d ∗
          (OrderCells u.regs.r14.toBitVec x.o ∗ HCells u.regs.r14.toBitVec x.hi))) := rfl

omit [XHost] in
/-- The entry's measure dominates the cap loop's. -/
theorem ra_measK : (2 : Nat) ^ 720 + 90 < 2 ^ 800 := by
  have e : (2 : Nat) ^ 800 = 2 ^ 720 * 2 ^ 80 := by rw [← Nat.pow_add]
  have h := @Nat.one_le_two_pow 720
  rw [e]
  lia

/-- The frame words the entry writes: 0 M, 256 N, 32 BTOP, 8 ORDER, 16 DECL, 24 BLOCK. -/
def ra_fwAK (x : HArgs hoistV) (fw : List (BitVec 64)) : List (BitVec 64) :=
  ((((((fw.set 0 (BitVec.ofNat 64 x.o.m)).set 32 (BitVec.ofNat 64 x.d.n)).set 4
    (BitVec.ofNat 64 x.d.top)).set 1 x.o.ob).set 2 x.d.db).set 3 x.d.bb)

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entryK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hds, hneeds, hmle, hcb⟩, ⟨hsa, hda, hoa, hha⟩, hstk⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hnle := hds.nle
  have hcap58 := hds.cap58
  have htle := hds.tle
  have hb32 := hds.bcap32
  have hcl : 4 * x.o.cells.length ≤ 2 ^ 64 := by
    have hz := hmem
    rw [ra_hoistC_preK] at hz
    simp only [StoreCells2, DeclCells, OrderCells, HCells, sepConj_assoc] at hz
    refine ra_len32K (a := x.o.ob) (vs := x.o.cells) (F := anyHeap) (m := m) ?_
    ra_keepK hz
  have hmlt : x.o.m < 2 ^ 64 := by lia
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hsr := hstk.1
  have hsw := hstk.2
  rw [ra_hoistC_preK]
  simp only [StoreCells2, DeclCells, OrderCells, HCells]
  rw [← h14, ← h15]
  rw [ra_grant664K, ra_region632K, ra_frontK]
  refine ra_openK (fun fw0 hfw0 => ?_)
  xrun hk
  all_goals try (xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm))
  have hm5' : 5 ≤ x.o.m :=
    ra_ult_falseK (a := x.o.m) (b := 5) (by lia) (by decide) (by assumption)
  have hmn' : x.o.m ≤ x.d.n :=
    ra_ult_falseK (a := x.d.n) (b := x.o.m) (by lia) (by lia) (by assumption)
  have hn28' : x.d.n ≤ 2 ^ 28 :=
    Nat.le_trans (ra_ult_falseK (a := x.d.cap) (b := x.d.n) (by lia) (by lia) (by assumption))
      (show HNeeds x.st x.img x.all x.d x.hi from hneeds).cap28
  have ht30' : x.d.top ≤ 2 ^ 30 :=
    Nat.le_trans (ra_ult_falseK (a := x.d.bcap) (b := x.d.top) (by lia) (by lia) (by assumption))
      (show HNeeds x.st x.img x.all x.d x.hi from hneeds).bcap30
  xcut (.cap (ra_fwAK x fw0))
  · refine ⟨⟨?_, h14, h15, hdf, hkept, ?_, ?_, ⟨hok, hds, hneeds, hmle, hcb⟩,
      ⟨hsa, hda, hoa, hha⟩, hm5', hmn', hn28', ht30'⟩, ?_, ?_, ?_, 10, by lia, Or.inl rfl, ?_, ?_⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 664#64 + 664#64
      rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show RdOK (s.regs.rsp.toBitVec - 664#64) 672
      exact hsr
    · show WrOK (s.regs.rsp.toBitVec - 664#64) 672
      exact hsw
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [ra_fwAK, ra_gsK, List.length_set, hfw0, Nat.reduceEqDiff, Nat.reduceLT,
        false_and, and_false, true_and, and_true, ↓reduceIte]
      all_goals first | rfl | assumption
    · rfl
    · apply BitVec.eq_of_toNat_eq
      simp only [needOf, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Width.bits]
      lia
    · decide
    · decide
  · simp only [fr, bodyU, ra_fwAK, StoreCells2, DeclCells, OrderCells, HCells]
    rw [← hbx, ← hbp, ← h12, ← h13]
    xnorm_at hm
    xnormt
    xsep hm
  · exact ra_measK

end ConLecheX86.F2.Prove.F10.HoistC16
