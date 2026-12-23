import ConLecheX86.Prove.F11.HoleMCuts
import X86WP.Heap.LendContract

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rfv

theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `xaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

/-- A part `J` of the memory dropped. -/
theorem sat_drop {P Q : SepProp} (J : SepProp) {m : Mem 64} (h : P ⊢ Q ∗ J) (hm : m ⊨ P) : m ⊨ Q := by
  have h1 := Satisfies.mono h hm
  have h2 : m ⊨ Q ∗ (J ∗ emp) := by rw [sepConj_emp]; exact h1
  have h3 := Satisfies.drop_mid h2
  rwa [sepConj_emp] at h3

/-! ## Loaded fields -/

theorem ld_lo (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := w.isLt
  omega

/-- The rest of the grant below the three pushed words as a callee's return cell, its reservation `D` and the
rest. -/
theorem grant_call24 (r : BitVec 64) {dd D : Nat} (h : 32 + D ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) =
      memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 D) D ∗
        memRegion (r - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 32 - D) := by
  rw [region_top_split (r := r - 24#64) (n := 8) (by omega) (by omega),
    show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by bv_omega]
  rw [region_top_split (r := r - 32#64) (d := dd - 24 - 8) (n := D) (by omega) (by omega),
    show dd - 24 - 8 - D = dd - 32 - D by omega]
  congr 3
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sw64 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; have := v.isLt; omega

theorem lo32_toNat (ws : List (BitVec 64)) (j : Nat) : (lo32 ws j).toNat = (ws.getD j 0#64).toNat % 2 ^ 32 := by
  simp only [lo32, BitVec.toNat_setWidth]

theorem sum_m1 {a b r : BitVec 64} (ha : a.toNat < 2 ^ 33) (hb : b.toNat < 2 ^ 33) (hr : r.toNat < 2 ^ 33)
    (h1 : 1 ≤ r.toNat) : (a + b + r - 1#64).toNat = a.toNat + b.toNat + r.toNat - 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The model's facts -/

theorem getD_map_toNat (l : List (BitVec 32)) (j : Nat) (hj : j < l.length) :
    (l.map BitVec.toNat).getD j default = (l.getD j 0#32).toNat := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem getD_mem' {α : Type} [Inhabited α] {l : List α} {k : Nat} (hk : k < l.length) : l.getD k default ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

variable [XHost]

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  wpS_conseq (fun _ hm => Satisfies.mono he hm) h

theorem wpS_eqm {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P = P') (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  he ▸ h

/-- An existential and a pure fact opened from a memory (by an entailment into that form). -/
theorem wpS_open {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {φ : α → Prop} {C : α → SepProp}
    (he : P ⊢ ∃∗ a, ⌜φ a⌝ ∗ C a) (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := Satisfies.mono he hm
  obtain ⟨a, ha⟩ := hp
  have ha' : (⌜φ a⌝ ∗ C a).holds hh := ha
  rw [pure_sepConj] at ha'
  exact h a ha'.1 m ⟨hh, ha'.2, hk⟩

/-! ## A scaled-index load from a read-only list of 32-bit cells (`movl (%a,%idx,4)`) -/

omit [XHost] in
@[xside] theorem MemRd.of_words32RO_ix0 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ (a ↦₃₂ᵣ* vs) ∗ F) (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD idx.toNat 0#32) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [ConLecheX86.Prove.F9.words32RO_splitB a idx vs hb, sepConj_assoc, sepConj_assoc, sepConj_left_comm] at h
  exact MemRd.of_pts32RO h

/-! ## Opening a callee's post (at the third place of the call's memory) -/

theorem wpS_openE3 {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hp
  obtain ⟨a, hp⟩ := hp
  exact h a m ⟨hh, hp, hk⟩

theorem wpS_pure3 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp} (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-! ## The stack below the entry -/

/-- The top `n` bytes of a reservation and the return cell above them are readable and writable. -/
theorem stack_top {dd n : Nat} {r : BitVec 64} (h : StackAt dd r) (hn : n ≤ dd) :
    RdOK (r - BitVec.ofNat 64 n) (n + 8) ∧ WrOK (r - BitVec.ofNat 64 n) (n + 8) := by
  have key : ∀ j, j < n + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - n + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n).toNat + j) % 2 ^ 64 := by
    intro j _
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n + j) (by omega); rwa [key j hj] at this
  · have := h.2 (dd - n + j) (by omega); rwa [key j hj] at this

/-- A callee's stack `n` bytes below the entry's (`n + D ≤ dd`). -/
theorem stk_sub {dd D n : Nat} {r : BitVec 64} (h : StackAt dd r) (hD : n + D ≤ dd) (hn : n < 2 ^ 64) :
    StackAt D (r - BitVec.ofNat 64 n) := by
  have hr := r.isLt
  have key : ∀ j, j < D + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - n - D + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n - BitVec.ofNat 64 D).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n - D + j) (by omega); rwa [key j hj] at this
  · have := h.2 (dd - n - D + j) (by omega); rwa [key j hj] at this

end ConLecheX86.Prove.F11.Rfv.HoleM
