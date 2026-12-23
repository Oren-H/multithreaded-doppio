import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F11.WalkArena
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F11.MentionsC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.MentionsGo

open ConLecheX86.Prove.F11

variable [XHost]

/-- The node shapes the walk memoises (tags 2, 5, 6, 7, 8, 11). -/
def IsComp : NodeE → Prop
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

omit [XHost] in
theorem setWidth8_eq (w : BitVec 64) : BitVec.setWidth 8 w = BitVec.ofNat 8 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

omit [XHost] in
/-- The slot address of kind 1 as one offset from the area's base. -/
theorem slot1 (wbase key : BitVec 64) :
    wbase + BitVec.ofNat 64 (16 * slotOf key) + 1048576#64 = wbase + BitVec.ofNat 64 (16 * slotOf key + 1048576) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem off_eq (wbase : BitVec 64) {J : Nat} (hJ : J < 2 ^ 64) : (wbase + BitVec.ofNat 64 J - wbase).toNat = J := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ]

omit [XHost] in
/-- A u32 name handle in the list, as the list's `contains`. -/
theorem contains_names (as : List (BitVec 32)) {c : Nat} (hc : c < 2 ^ 32) :
    (names as).contains c = decide (BitVec.ofNat 32 c ∈ as) := by
  unfold names
  rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_iff, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro h; exact ⟨_, h, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]⟩

omit [XHost] in
theorem bw_or (a b : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (bw a) ||| BitVec.setWidth 32 (bw b)) = bw (a || b) := by
  cases a <;> cases b <;> decide

omit [XHost] in
theorem bw_lo (b : Bool) : BitVec.setWidth 64 (BitVec.setWidth 32 (bw b)) = bw b := by
  cases b <;> decide

omit [XHost] in
/-- The top 16 bytes of the stack area below `r`, as two cells, and the area below them. -/
theorem area_top2 (lo r : BitVec 64) (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion lo ((r - 16#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 16#64).toNat - lo.toNat) + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega)]
  have a1 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a2 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [a1, a2]
  simp only [sepConj_assoc]
  rw [sepConj_comm (memRegion lo ((r - 16#64).toNat - lo.toNat))]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8)]

omit [XHost] in
theorem end_mem {m : DataMem} {A B R : SepProp} (hm : m ⊨ A ∗ B ∗ R) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem mentP_const {st : Store} {nm : List Handle} {h c us : Handle} (hv : st.viewE? h = some (.const c us)) :
    mentP st nm h = nm.contains c := by
  rw [mentP, hv]

omit [XHost] in
theorem bw_mem (as : List (BitVec 32)) (y : BitVec 32) :
    bw (decide (y ∈ as)) = if y ∈ as then 1#64 else 0#64 := by
  by_cases h : y ∈ as <;> simp [bw, h]

omit [XHost] in
/-- The top 32 bytes of the stack area below `r`, as four cells, and the area below them (DepthGo's). -/
theorem area_top4 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)))) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 32#64).toNat - lo.toNat) + 8 + 8 + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega),
    memRegion_split lo _ 8 (by omega)]
  have a1 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat) = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a2 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8) = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a3 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8 + 8) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a4 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8 + 8 + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [a1, a2, a3, a4]
  simp only [sepConj_assoc]
  rw [sepConj_comm (memRegion lo ((r - 32#64).toNat - lo.toNat))]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 32#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 16#64) 8),
    sepConj_left_comm (memRegion (r - 32#64) 8) (memRegion (r - 16#64) 8),
    sepConj_left_comm (memRegion (r - 32#64) 8) (memRegion (r - 24#64) 8)]

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

omit [XHost] in
theorem mentP_fvar {st : Store} {nm : List Handle} {h i ty : Handle} (hv : st.viewE? h = some (.fvar i ty))
    (hty : ty < h) : mentP st nm h = mentP st nm ty := by
  rw [mentP, hv]; simp [hty]

omit [XHost] in
theorem mentP_two {st : Store} {nm : List Handle} {h f a : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hk : v = .app f a ∨ v = .lam f a ∨ v = .forallE f a) (hf : f < h) (ha : a < h) :
    mentP st nm h = (mentP st nm f || mentP st nm a) := by
  rw [mentP, hv]; rcases hk with rfl | rfl | rfl <;> simp [hf, ha]

omit [XHost] in
theorem mentP_let {st : Store} {nm : List Handle} {h a b c : Handle} (hv : st.viewE? h = some (.letE a b c))
    (ha : a < h) (hb : b < h) (hc : c < h) :
    mentP st nm h = (mentP st nm a || mentP st nm b || mentP st nm c) := by
  rw [mentP, hv]; simp [ha, hb, hc]

omit [XHost] in
theorem mentP_proj {st : Store} {nm : List Handle} {h sn e : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i e))
    (he : e < h) : mentP st nm h = (nm.contains sn || mentP st nm e) := by
  rw [mentP, hv]; simp [he]

omit [XHost] in
theorem fvar_idx_lt {st : Store} (hwf : st.WF) {h i ty : Handle} (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

/-- `xstf`: a fact of a stepped state that is, after `xnormt`, `rfl` or a hypothesis (syntactically). -/
macro "xstf" : tactic => `(tactic| (xnormt <;> first | rfl | assumption))

/-! ## A miss's calls, once for all sites (the states are variables here: no stepped record for the kernel) -/

inductive Cut | entry | memo | miss | put (mws : List (BitVec 64))

end ConLecheX86.Prove.F11.MentionsGo
