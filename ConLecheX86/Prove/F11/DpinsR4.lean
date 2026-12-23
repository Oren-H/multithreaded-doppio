import ConLecheX86.Prove.F11.DpinsCuts
import ConLecheX86.Prove.F7.KCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

syntax "r4callK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| r4callK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R4

omit [XHost] in
/-- The end of a run with only the caller's frame kept (a give-up). -/
theorem toEnd {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- The live list is readable (it lies in the room's free bytes at the entry). -/
theorem listRd {rt L top rl : BitVec 64} {lv : List (BitVec 32)} (hacc : WrOK rt (rl.toNat - rt.toNat))
    (hok : ListsOK rt L lv top) (hle : top.toNat ≤ rl.toNat) : RdOK L (4 * lv.length) := by
  obtain ⟨h1, h2, h3⟩ := hok
  refine RdOK.within_wr hacc ?_
  have := L.isLt; have := rt.isLt
  rw [BitVec.toNat_sub]; omega

omit [XHost] in
/-- Two pieces of a read-only assertion, both in front. -/
theorem ro_two {P X Y : SepProp} (hP : ROPlain P) (h1 : P ⊢ X ∗ anyHeap) (h2 : P ⊢ Y ∗ anyHeap) :
    P ⊢ (X ∗ Y) ∗ anyHeap := by
  refine entails_trans (Lend.dup hP) (entails_trans (sepConj_mono h1 h2) ?_)
  have e : (X ∗ anyHeap) ∗ (Y ∗ anyHeap) = (X ∗ Y) ∗ (anyHeap ∗ anyHeap) := by ac_rfl
  rw [e]; exact sepConj_mono_right (entails_anyHeap _)

/-- One word of a read-only word list, at an address written as the code computes it. -/
theorem one_at {A ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (hj : j < ws.length)
    (he : A + BitVec.ofNat 64 (8 * j) = ea) : (A ↦₆₄ᵣ* ws) ⊢ (ea ↦₆₄ᵣ ws.getD j 0#64) ∗ anyHeap :=
  he ▸ words64RO_one A ws j hj

theorem wc_rs (a : PinsA) (w : W) : W.cells a w ⊢ (shRecs a.hdr ↦₆₄ᵣ* w.rw) ∗ anyHeap := by
  have e : W.cells a w = (shRecs a.hdr ↦₆₄ᵣ* w.rw) ∗ ((a.pa ↦₆₄ᵣ* a.hdr) ∗ (shMembers a.hdr ↦₆₄ᵣ* w.mw) ∗
      ((shCtors a.hdr ↦₆₄ᵣ* w.cw) ∗ csLpsRO w.cw a.p.allCtors) ∗ rsLpsRO w.rw a.p.recs ∗
      (shLps a.hdr ↦₃₂ᵣ* (BitVec.ofNat 32 a.p.lps.length :: w.vl)) ∗ (w.bb ↦₆₄ᵣ* w.bw)) := by
    unfold W.cells; ac_rfl
  rw [e]; exact sepConj_mono_right (entails_anyHeap _)

theorem wc_hdr (a : PinsA) (w : W) : W.cells a w ⊢ (a.pa ↦₆₄ᵣ* a.hdr) ∗ anyHeap := by
  unfold W.cells; exact sepConj_mono_right (entails_anyHeap _)

theorem wc_ms (a : PinsA) (w : W) : W.cells a w ⊢ (shMembers a.hdr ↦₆₄ᵣ* w.mw) ∗ anyHeap := by
  have e : W.cells a w = (shMembers a.hdr ↦₆₄ᵣ* w.mw) ∗ ((a.pa ↦₆₄ᵣ* a.hdr) ∗
      ((shCtors a.hdr ↦₆₄ᵣ* w.cw) ∗ csLpsRO w.cw a.p.allCtors) ∗
      ((shRecs a.hdr ↦₆₄ᵣ* w.rw) ∗ rsLpsRO w.rw a.p.recs) ∗
      (shLps a.hdr ↦₃₂ᵣ* (BitVec.ofNat 32 a.p.lps.length :: w.vl)) ∗ (w.bb ↦₆₄ᵣ* w.bw)) := by
    unfold W.cells; ac_rfl
  rw [e]; exact sepConj_mono_right (entails_anyHeap _)

/-- The opened views (the fifth factor of a cut's memory) give a read-only piece `X`, put in front. -/
theorem ro_front {F1 F2 F3 F4 Wc G X : SepProp} {m : Mem 64} (hP : ROPlain Wc) (hs : Wc ⊢ X ∗ anyHeap)
    (hm : m ⊨ F1 ∗ F2 ∗ F3 ∗ F4 ∗ Wc ∗ G) : m ⊨ X ∗ (F1 ∗ F2 ∗ F3 ∗ F4 ∗ Wc ∗ G) := by
  have e : (F1 ∗ F2 ∗ F3 ∗ F4 ∗ Wc ∗ G) = Wc ∗ (F1 ∗ F2 ∗ F3 ∗ F4 ∗ G) := by ac_rfl
  rw [e] at hm ⊢
  exact sat_ro_get hP hs hm

omit [XHost] in
/-- A callee's give-up: only the caller's frame kept. -/
theorem toEnd2 {X R Q : SepProp} {m : DataMem} (h : X ⊢ R ∗ Q) (hm : m ⊨ anyHeap ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono (sepConj_mono_right h) hm
  have e : anyHeap ∗ (R ∗ Q) = R ∗ (anyHeap ∗ Q) := by ac_rfl
  rw [e] at h1
  have h2 := SepProp.Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) h1
  rw [sepConj_comm] at h2
  exact h2

theorem wpS_pure3 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B X F : SepProp} {φ : Prop} (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (X ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ X) ∗ F))) := fun m hm => by
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm] at hm
  obtain ⟨hh, hh2, hk⟩ := hm
  rw [pure_sepConj] at hh2
  exact h hh2.1 m ⟨hh, hh2.2, hk⟩

omit [XHost] in
/-- `ib_alloc`'s new bytes and the old lists become the new list (`hL`, `lists_alloc`); the read-only header
cells `H` (a copy of `W.cells`'s) are dropped. -/
theorem alloc_mem {A B I Mr C K W Ml H Fr Wc Ls R : SepProp} {α : Type} {P : α → Prop} {L' : α → SepProp}
    {m : DataMem} (hL : Ls ∗ Mr ⊢ ∃∗ x, ⌜P x⌝ ∗ L' x)
    (hm : m ⊨ A ∗ B ∗ ((I ∗ Mr) ∗ (C ∗ K ∗ W ∗ Ml ∗ H ∗ Fr ∗ Wc ∗ Ls ∗ R))) :
    ∃ x, P x ∧ m ⊨ A ∗ B ∗ (I ∗ C ∗ K ∗ W ∗ Ml ∗ Fr ∗ Wc ∗ L' x ∗ R) := by
  have e1 : (A ∗ B ∗ ((I ∗ Mr) ∗ (C ∗ K ∗ W ∗ Ml ∗ H ∗ Fr ∗ Wc ∗ Ls ∗ R))) =
      ((Ls ∗ Mr) ∗ (H ∗ (A ∗ B ∗ I ∗ C ∗ K ∗ W ∗ Ml ∗ Fr ∗ Wc ∗ R))) := by ac_rfl
  rw [e1] at hm
  have hm2 := SepProp.Satisfies.mono (sepConj_mono_left hL) hm
  rw [sepExists_sepConj_left] at hm2
  obtain ⟨h, ⟨x, hx⟩, hmt⟩ := hm2
  replace hx : ((⌜P x⌝ ∗ L' x) ∗ (H ∗ (A ∗ B ∗ I ∗ C ∗ K ∗ W ∗ Ml ∗ Fr ∗ Wc ∗ R))).holds h := hx
  rw [sepConj_assoc, pure_sepConj] at hx
  refine ⟨x, hx.1, ?_⟩
  have hm3 : m ⊨ L' x ∗ (H ∗ (A ∗ B ∗ I ∗ C ∗ K ∗ W ∗ Ml ∗ Fr ∗ Wc ∗ R)) := ⟨h, hx.2, hmt⟩
  rw [sepConj_left_comm] at hm3
  have hm4 := SepProp.Satisfies.drop_left hm3
  have e2 : (A ∗ B ∗ (I ∗ C ∗ K ∗ W ∗ Ml ∗ Fr ∗ Wc ∗ L' x ∗ R)) =
      (L' x ∗ (A ∗ B ∗ I ∗ C ∗ K ∗ W ∗ Ml ∗ Fr ∗ Wc ∗ R)) := by ac_rfl
  rw [e2]; exact hm4

/-- `alloc_mem` under the WP judgement. -/
theorem wpS_alloc {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B I Mr C K W Ml H Fr Wc Ls R : SepProp} {α : Type} {P : α → Prop} {L' : α → SepProp}
    (hL : Ls ∗ Mr ⊢ ∃∗ x, ⌜P x⌝ ∗ L' x)
    (h : ∀ x, P x → wpS p Q E s (Satisfies (A ∗ B ∗ (I ∗ C ∗ K ∗ W ∗ Ml ∗ Fr ∗ Wc ∗ L' x ∗ R)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((I ∗ Mr) ∗ (C ∗ K ∗ W ∗ Ml ∗ H ∗ Fr ∗ Wc ∗ Ls ∗ R)))) := fun m hm => by
  obtain ⟨x, hx, hm'⟩ := alloc_mem hL hm
  exact h x hx m hm'

/-- `alloc_mem`'s step with the rest of the memory found by `xent` (`hM`). -/
theorem wpS_alloc2 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M Ls Mr Rest : SepProp} {α : Type} {P : α → Prop} {L' : α → SepProp}
    (hM : M ⊢ (Ls ∗ Mr) ∗ Rest) (hL : Ls ∗ Mr ⊢ ∃∗ x, ⌜P x⌝ ∗ L' x)
    (h : ∀ x, P x → wpS p Q E s (Satisfies (L' x ∗ Rest))) : wpS p Q E s (Satisfies M) := fun m hm => by
  have hm2 := SepProp.Satisfies.mono (entails_trans hM (sepConj_mono_left hL)) hm
  rw [sepExists_sepConj_left] at hm2
  obtain ⟨hh, ⟨x, hx⟩, hmt⟩ := hm2
  replace hx : ((⌜P x⌝ ∗ L' x) ∗ Rest).holds hh := hx
  rw [sepConj_assoc, pure_sepConj] at hx
  exact h x hx.1 m ⟨hh, hx.2, hmt⟩

omit [XHost] in
theorem drop2 {A X B : SepProp} {m : DataMem} (hm : m ⊨ A ∗ (X ∗ B)) : m ⊨ A ∗ B := by
  rw [sepConj_left_comm] at hm
  exact SepProp.Satisfies.drop_left hm

omit [XHost] in
/-- The own and the auxiliary recursors split the recursors. -/
theorem own_aux (p : BlockShape) : (ownR p).length + (auxR p).length = p.recs.length := by
  simp only [ownR, auxR]
  generalize p.recs = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.tgt < p.k <;> simp [h] <;> omega

omit [XHost] in
/-- `nR - k` in 32 bits. -/
theorem sub32 {x y : BitVec 32} (hle : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have := x.isLt
  have := y.isLt
  omega

omit [XHost] in
/-- A 32-bit count, zero-extended and shifted left by 2. -/
theorem shl2 (d : BitVec 32) : (BitVec.setWidth 64 d <<< 2).toNat = 4 * d.toNat := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have := d.isLt
  rw [Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64)]
  omega

omit [XHost] in
/-- A 32-bit count, zero-extended. -/
theorem ext64 (d : BitVec 32) : (BitVec.setWidth 64 d).toNat = d.toNat := by
  rw [BitVec.toNat_setWidth]
  have := d.isLt
  exact Nat.mod_eq_of_lt (by omega)

end R4

end ConLecheX86.Prove.F11.Pins
