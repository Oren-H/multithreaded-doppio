import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.Prove.Walk.AbsGoModel
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.Prove.Walk

variable [XHost]

/-! ## Opening a callee's post -/

omit [XHost] in
theorem rMiss_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem rMiss_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := rMiss_sat_openE hm; h a m hm'

omit [XHost] in
theorem rMiss_sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem rMiss_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := rMiss_sat_pure hm; h hφ m hm'

/-! ## `abs_go__miss` -/

omit [XHost] in
/-- Every tag is below 256. -/
theorem rMiss_tag_lt (v : NodeE) : tagOf (.e v) < 256 := by
  cases v <;> simp [tagOf]

omit [XHost] in
theorem rMiss_tag_eq {v : NodeE} {n : Nat} (hn : n < 256)
    (h : BitVec.ofNat 8 (tagOf (.e v)) = BitVec.ofNat 8 n) : tagOf (.e v) = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (rMiss_tag_lt v), Nat.mod_eq_of_lt hn] at this
  exact this

omit [XHost] in
theorem rMiss_tag2 (v : NodeE) : tagOf (.e v) = 2 ↔ ∃ i ty, v = .fvar i ty := by
  cases v <;> simp [tagOf]

omit [XHost] in
theorem rMiss_v5 {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp_all [tagOf]

omit [XHost] in
/-- The reservation at `abs_go__miss` (`r` = the entry's `rsp`): the two words it pushes, the rest. -/
theorem rMiss_split (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - BitVec.ofNat 64 dd) (dd - 16)) := by
  rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : r - 16#64 - BitVec.ofNat 64 (dd - 8 - 8) = r - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [e, show dd - 8 - 8 = dd - 16 by lia]

omit [XHost] in
/-- The text's F_FVAR test (`testl $256` on the low half of a header word, as the normaliser writes the read) is
bit 8 clear. -/
theorem rMiss_fvt (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 256#32 = 0#32) ↔ fld w 8 1 = 0 := by
  have e : (256#32 : BitVec 32) = BitVec.twoPow 32 8 := by decide
  rw [e, BitVec.and_twoPow]
  have hb : (BitVec.setWidth 32 w).getLsbD 8 = decide (w.toNat / 2 ^ 8 % 2 = 1) := by
    simp only [BitVec.getLsbD_setWidth]
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    simp
  rw [hb]
  have hf : fld w 8 1 = w.toNat / 2 ^ 8 % 2 := by simp only [fld, Nat.pow_one]
  rw [hf]
  by_cases h : w.toNat / 2 ^ 8 % 2 = 1
  · simp only [h, decide_true, ite_true]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by decide)⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨fun _ => by lia, fun _ => trivial⟩

end ConLecheX86.Prove.Walk.AbsGo
