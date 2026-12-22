module

public import X86WP.Heap.Extra

@[expose] public section

namespace X86WP.Heap

open SepProp

/-! ## Two lemmas of ARM's ProofLib on `Satisfies` -/

/-- Drop the left conjunct. -/
theorem SepProp.Satisfies.drop_left {m : Mem 64} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ Q := by
  obtain ⟨_, ⟨h₁, h₂, hd, rfl, _, hq⟩, hm⟩ := h
  exact ⟨h₂, hq, Heap.KMatches.union_right hd hm⟩

/-- Drop the middle conjunct. -/
theorem SepProp.Satisfies.drop_mid {P F R : SepProp} {m : Mem 64} (h : m ⊨ P ∗ (F ∗ R)) : m ⊨ P ∗ R := by
  obtain ⟨_, ⟨h₁, _, hd1, rfl, hp, ⟨h₂, h₃, hd2, rfl, _, hr⟩⟩, hm⟩ := h
  obtain ⟨hd12, hd13⟩ := (Heap.disjoint_union_right hd2).mp hd1
  refine ⟨h₁.union h₃, ⟨h₁, h₃, hd13, rfl, hp, hr⟩, ?_⟩
  have h1 : h₁.KMatches m := Heap.KMatches.union_left hm
  have h23 : (h₂.union h₃).KMatches m := Heap.KMatches.union_right hd1 hm
  exact Heap.KMatches.union h1 (Heap.KMatches.union_right hd2 h23)

namespace Lend

/-! ## Heaps: exact assertions, the read-only image, plain parts -/

theorem holds_exactly {h h' : Heap} : (exactly h).holds h' ↔ h' = h := Iff.rfl

/-- The read-only image of a heap: every read-write cell becomes a read-only cell with the same byte;
other cells stay; no mapping tokens. -/
def roImage (h : Heap) : Heap :=
  { phys := fun a => match h.phys a with
      | some (.rw b) => some (.ro b)
      | c => c }

theorem roImage_phys (h : Heap) (a : BitVec 64) :
    (roImage h).phys a = match h.phys a with
      | some (.rw b) => some (.ro b)
      | c => c := rfl

@[simp] theorem roImage_mapped (h : Heap) (a : BitVec 64) : (roImage h).mapped a = false := rfl

/-- A heap of byte cells only: every cell read-write or read-only, no mapping token (ARM: also no ghost
entry). -/
structure Plain (h : Heap) : Prop where
  cells : ∀ a c, h.phys a = some c → (∃ b, c = .rw b) ∨ (∃ b, c = .ro b)
  mapped : h.mapped = fun _ => false

/-- `hl` is a part of `h` made of byte cells only (its cells are cells of `h`). -/
structure SubPlain (hl h : Heap) : Prop where
  cells : ∀ a c, hl.phys a = some c → h.phys a = some c
  mapped : hl.mapped = fun _ => false

/-- Every cell of the x86 heap is read-write or read-only (ARM has three more kinds). -/
theorem cells_rw_or_ro (c : HeapCell) : (∃ b, c = .rw b) ∨ (∃ b, c = .ro b) := by
  cases c with
  | rw b => exact Or.inl ⟨b, rfl⟩
  | ro b => exact Or.inr ⟨b, rfl⟩

/-- On x86 a heap without mapping tokens is plain. -/
theorem Plain.of_mapped {h : Heap} (hm : h.mapped = fun _ => false) : Plain h :=
  ⟨fun _ c _ => cells_rw_or_ro c, hm⟩

theorem roImage_cells_ro {h : Heap} (hp : Plain h) {a : BitVec 64} {c : HeapCell}
    (hc : (roImage h).phys a = some c) : ∃ b, c = .ro b := by
  rw [roImage_phys] at hc
  cases ha : h.phys a with
  | none => rw [ha] at hc; cases hc
  | some c' =>
    rw [ha] at hc
    rcases hp.cells a c' ha with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · cases hc; exact ⟨b, rfl⟩
    · cases hc; exact ⟨b, rfl⟩

theorem roImage_of_rw {h : Heap} {a : BitVec 64} {b : BitVec 8} (ha : h.phys a = some (.rw b)) :
    (roImage h).phys a = some (.ro b) := by
  rw [roImage_phys, ha]

theorem roImage_of_ro {h : Heap} {a : BitVec 64} {b : BitVec 8} (ha : h.phys a = some (.ro b)) :
    (roImage h).phys a = some (.ro b) := by
  rw [roImage_phys, ha]

theorem roImage_of_none {h : Heap} {a : BitVec 64} (ha : h.phys a = none) :
    (roImage h).phys a = none := by
  rw [roImage_phys, ha]

/-- The cell of a union at an address where the left heap has a cell. -/
theorem union_phys_left {h₁ h₂ : Heap} {a : BitVec 64} {c : HeapCell} (h : h₁.phys a = some c) :
    (h₁.union h₂).phys a = some c := by
  simp [h]

/-- The cell of a union at an address where the left heap has none. -/
theorem union_phys_right {h₁ h₂ : Heap} {a : BitVec 64} (h : h₁.phys a = none) :
    (h₁.union h₂).phys a = h₂.phys a := by
  simp [h]

/-- A heap united with itself (ARM: `Heap.union_self` of ProofLib). -/
theorem union_self (h : Heap) : h.union h = h := by
  ext a <;> simp

/-- At an address where one heap has a read-write cell, a disjoint heap has none. -/
theorem disj_none_of_rw {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {a : BitVec 64} {b : BitVec 8}
    (h : h₁.phys a = some (.rw b)) : h₂.phys a = none := by
  have := hd.1 a
  rw [h] at this
  exact Heap.CellDisjoint.rw_left.mp this

/-- At an address where one heap has a read-only cell, a disjoint heap has none or the same cell. -/
theorem disj_of_ro {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {a : BitVec 64} {b : BitVec 8}
    (h : h₁.phys a = some (.ro b)) : h₂.phys a = none ∨ h₂.phys a = some (.ro b) := by
  rcases hd.1 a with h1 | h2 | ⟨_, h1, h2⟩
  · rw [h] at h1; cases h1
  · exact Or.inl h2
  · rw [h] at h1; cases h1; exact Or.inr h2

/-! ## Moves on `Satisfies` -/

/-- What `m ⊨ exactly h ∗ F` says: `h` beside a disjoint heap of `F`, the union matched by `m` (new on x86;
ARM's proofs unfold the same with `satisfies_iff` and `holds_sepConj_iff`). -/
theorem sat_exactly_sepConj_iff {h₁ : Heap} {F : SepProp} {m : Mem 64} :
    (m ⊨ exactly h₁ ∗ F) ↔ ∃ hF, h₁.Disjoint hF ∧ F.holds hF ∧ (h₁.union hF).KMatches m := by
  constructor
  · rintro ⟨_, ⟨hx, hF, hd, rfl, hx1, hFh⟩, hM⟩
    have e : hx = h₁ := hx1
    subst e
    exact ⟨hF, hd, hFh, hM⟩
  · rintro ⟨hF, hd, hFh, hM⟩
    exact ⟨_, ⟨h₁, hF, hd, rfl, rfl, hFh⟩, hM⟩

/-- The heap of the first conjunct, made exact. -/
theorem sat_narrow {P F : SepProp} {m : Mem 64} (h : m ⊨ P ∗ F) :
    ∃ hp, P.holds hp ∧ (m ⊨ exactly hp ∗ F) := by
  obtain ⟨_, ⟨hp, hf, hd, rfl, hP, hF⟩, hM⟩ := h
  exact ⟨hp, hP, ⟨_, ⟨hp, hf, hd, rfl, rfl, hF⟩, hM⟩⟩

theorem exactly_union_split {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    exactly (h₁.union h₂) ⊢ exactly h₁ ∗ exactly h₂ :=
  fun _ hh => ⟨h₁, h₂, hd, hh, rfl, rfl⟩

theorem exactly_union_join {h₁ h₂ : Heap} :
    exactly h₁ ∗ exactly h₂ ⊢ exactly (h₁.union h₂) := by
  rintro _ ⟨_, _, _, rfl, rfl, rfl⟩
  rfl

theorem exactly_le {P : SepProp} {h : Heap} (hP : P.holds h) : exactly h ⊢ P := by
  intro _ hh
  rw [holds_exactly.mp hh]
  exact hP

/-- **Weakening to read-only**: exclusive byte cells give their read-only image. -/
theorem sat_toRO {h₁ : Heap} {F : SepProp} {m : Mem 64} (hp : Plain h₁)
    (h : m ⊨ exactly h₁ ∗ F) : m ⊨ exactly (roImage h₁) ∗ F := by
  obtain ⟨hF, hd, hFh, hM⟩ := sat_exactly_sepConj_iff.mp h
  refine sat_exactly_sepConj_iff.mpr ⟨hF, ⟨fun a => ?_, fun a => Or.inl rfl⟩, hFh, ?_⟩
  · cases ha : h₁.phys a with
    | none => rw [roImage_of_none ha]; exact Heap.CellDisjoint.none_left _
    | some c =>
      rcases hp.cells a c ha with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rw [disj_none_of_rw hd ha]; exact Heap.CellDisjoint.none_right _
      · rw [roImage_of_ro ha]
        rcases disj_of_ro hd ha with h2 | h2
        · rw [h2]; exact Heap.CellDisjoint.none_right _
        · rw [h2]; exact Or.inr (Or.inr ⟨b, rfl, rfl⟩)
  · refine Heap.KMatches.union ?_ (Heap.KMatches.union_right hd hM)
    intro a c hc
    cases ha : h₁.phys a with
    | none => rw [roImage_of_none ha] at hc; cases hc
    | some c' =>
      have hm := hM a c' (union_phys_left ha)
      rcases hp.cells a c' ha with ⟨b', rfl⟩ | ⟨b', rfl⟩
      · rw [roImage_of_rw ha] at hc; cases hc; exact hm
      · rw [roImage_of_ro ha] at hc; cases hc; exact hm

/-- **Sharing a read-only part**: a heap of read-only cells holds any part of itself besides itself. -/
theorem exactly_dup {X hl : Heap} (hro : ∀ a c, X.phys a = some c → ∃ b, c = .ro b)
    (hsub : SubPlain hl X) : exactly X ⊢ exactly hl ∗ exactly X := by
  intro h hh
  rw [show h = X from hh]
  have hd : hl.Disjoint X := by
    refine ⟨fun a => ?_, fun a => Or.inl (congrFun hsub.mapped a)⟩
    cases ha : hl.phys a with
    | none => exact Heap.CellDisjoint.none_left _
    | some c =>
      have hX := hsub.cells a c ha
      obtain ⟨b, rfl⟩ := hro a c hX
      rw [hX]
      exact Or.inr (Or.inr ⟨b, rfl, rfl⟩)
  have heq : X = hl.union X := by
    ext a
    · simp only [Heap.union_phys]
      cases ha : hl.phys a with
      | none => simp
      | some c => rw [hsub.cells a c ha]; simp
    · simp [congrFun hsub.mapped a]
  exact ⟨hl, X, hd, heq, rfl, rfl⟩

/-- The frame restricted to heaps with no cell where `h₁` has a read-write cell. -/
def restrictRW (h₁ : Heap) (F : SepProp) : SepProp :=
  ⟨fun h => F.holds h ∧ ∀ a b, h₁.phys a = some (.rw b) → h.phys a = none⟩

theorem restrictRW_le (h₁ : Heap) (F : SepProp) : restrictRW h₁ F ⊢ F :=
  fun _ hh => hh.1

theorem restrictRW_sepConj (h₁ : Heap) (A B : SepProp) :
    restrictRW h₁ (A ∗ B) ⊢ restrictRW h₁ A ∗ restrictRW h₁ B := by
  rintro h ⟨⟨hA, hB, hd, rfl, hAh, hBh⟩, hn⟩
  refine ⟨hA, hB, hd, rfl, ⟨hAh, fun a b ha => ?_⟩, ⟨hBh, fun a b ha => ?_⟩⟩
  · have := hn a b ha
    simp only [Heap.union_phys] at this
    cases hA' : hA.phys a with
    | none => rfl
    | some c => rw [hA'] at this; simp at this
  · have := hn a b ha
    simp only [Heap.union_phys] at this
    cases hA' : hA.phys a with
    | none => rw [hA'] at this; simpa using this
    | some c => rw [hA'] at this; simp at this

/-- **Restricting the frame**: next to exclusive cells, the frame has no cell there. -/
theorem sat_restrict {h₁ : Heap} {F : SepProp} {m : Mem 64} (h : m ⊨ exactly h₁ ∗ F) :
    m ⊨ exactly h₁ ∗ restrictRW h₁ F := by
  obtain ⟨hF, hd, hFh, hM⟩ := sat_exactly_sepConj_iff.mp h
  exact sat_exactly_sepConj_iff.mpr ⟨hF, hd, ⟨hFh, fun _ _ ha => disj_none_of_rw hd ha⟩, hM⟩

/-- `G` keeps away from the read-write cells of `h₁`, next to the read-only image of `h₁`. -/
def AvoidRW (h₁ : Heap) (G : SepProp) : Prop :=
  ∀ hG, G.holds hG → (roImage h₁).Disjoint hG → ∀ a b, h₁.phys a = some (.rw b) → hG.phys a = none

theorem AvoidRW.of_noRO {h₁ : Heap} {G : SepProp} (hG : SepProp.NoRO G) : AvoidRW h₁ G := by
  intro hg hgh hd a b ha
  rcases disj_of_ro hd (roImage_of_rw ha) with h2 | h2
  · exact h2
  · exact absurd h2 (hG hg hgh a b)

theorem AvoidRW.exactly {h₁ h₂ : Heap} (hn : ∀ a b, h₁.phys a = some (.rw b) → h₂.phys a = none) :
    AvoidRW h₁ (X86WP.Heap.exactly h₂) := by
  intro hg hgh _ a b ha
  rw [holds_exactly.mp hgh]
  exact hn a b ha

theorem AvoidRW.restrict (h₁ : Heap) (F : SepProp) : AvoidRW h₁ (restrictRW h₁ F) :=
  fun _ hgh _ a b ha => hgh.2 a b ha

theorem AvoidRW.sepConj {h₁ : Heap} {A B : SepProp} (hA : AvoidRW h₁ A) (hB : AvoidRW h₁ B) :
    AvoidRW h₁ (A ∗ B) := by
  rintro _ ⟨gA, gB, hdAB, rfl, hAh, hBh⟩ hd a b ha
  obtain ⟨hdA, hdB⟩ := (Heap.disjoint_union_right hdAB).mp hd
  rw [union_phys_right (hA gA hAh hdA a b ha)]
  exact hB gB hBh hdB a b ha

/-- **Taking the exclusive cells back**: next to the read-only image of `h₁`, with nothing else at its
read-write cells, the memory holds `h₁` itself again. (ARM also needs `rw` permission at those cells, premise
`hrw`; Kraken's memory has no permissions, and the read-only image already fixes every byte.) -/
theorem sat_regain {h₁ : Heap} {G : SepProp} {m : Mem 64} (hp : Plain h₁) (hav : AvoidRW h₁ G)
    (h : m ⊨ exactly (roImage h₁) ∗ G) : m ⊨ exactly h₁ ∗ G := by
  obtain ⟨hG, hd, hGh, hM⟩ := sat_exactly_sepConj_iff.mp h
  have hn := hav hG hGh hd
  refine sat_exactly_sepConj_iff.mpr ⟨hG, ⟨fun a => ?_, fun a => Or.inl (congrFun hp.mapped a)⟩, hGh, ?_⟩
  · cases ha : h₁.phys a with
    | none => exact Heap.CellDisjoint.none_left _
    | some c =>
      rcases hp.cells a c ha with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rw [hn a b ha]; exact Heap.CellDisjoint.none_right _
      · rcases disj_of_ro hd (roImage_of_ro ha) with h2 | h2
        · rw [h2]; exact Heap.CellDisjoint.none_right _
        · rw [h2]; exact Or.inr (Or.inr ⟨b, rfl, rfl⟩)
  · refine Heap.KMatches.union ?_ (Heap.KMatches.union_right hd hM)
    intro a c hc
    rcases hp.cells a c hc with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact hM a (.ro b) (union_phys_left (roImage_of_rw hc))
    · exact hM a (.ro b) (union_phys_left (roImage_of_ro hc))

end Lend

open Lend in
/-- **`Own` can be lent as `Lent`**: every heap of `Own` is a part `h₁` of byte cells and a rest `h₂`, and
`Lent` holds on a part of the read-only image of `h₁`. -/
def Lends (Own Lent : SepProp) : Prop :=
  ∀ h, Own.holds h → ∃ h₁ h₂, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ Plain h₁ ∧
    ∃ hl, Lent.holds hl ∧ SubPlain hl (roImage h₁)

namespace Lend

/-- **The core of lending**, on memories: from the caller's `Own ∗ Q` with frame `R` at the call, the
callee's `Lent ∗ Q` with a frame `R''` such that (1) at any end, `R''` gives back `R`; (2) at a return with a
kept part `Q'` without read-only cells, `Q' ∗ R''` gives back `Own ∗ Q'` with `R`. (ARM's clause (2) also
assumes `PermSafe m0 m`; not needed on x86, see the header.) -/
theorem core {Own Lent Q R : SepProp} {m0 : Mem 64} (hlend : Lends Own Lent)
    (h0 : m0 ⊨ (Own ∗ Q) ∗ R) :
    ∃ R'' : SepProp, (m0 ⊨ (Lent ∗ Q) ∗ R'') ∧
      (∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ R'') → m ⊨ X ∗ R) ∧
      (∀ (m : Mem 64) (Q' : SepProp), SepProp.NoRO Q' →
        (m ⊨ Q' ∗ R'') → m ⊨ (Own ∗ Q') ∗ R) := by
  rw [sepConj_assoc] at h0
  obtain ⟨ho, hOwn, h1⟩ := sat_narrow h0
  obtain ⟨h₁, h₂, hd12, rfl, hp, hl, hLent, hsub⟩ := hlend ho hOwn
  have h2 : m0 ⊨ exactly h₁ ∗ (exactly h₂ ∗ (Q ∗ R)) := by
    have := Satisfies.mono (sepConj_mono_left (exactly_union_split hd12)) h1
    rwa [sepConj_assoc] at this
  have h3 : m0 ⊨ exactly h₁ ∗ (exactly h₂ ∗ (Q ∗ restrictRW h₁ R)) := by
    have := sat_restrict h2
    refine Satisfies.mono (sepConj_mono_right ?_) this
    refine entails_trans (restrictRW_sepConj h₁ _ _) (sepConj_mono (restrictRW_le _ _) ?_)
    exact entails_trans (restrictRW_sepConj h₁ _ _) (sepConj_mono_left (restrictRW_le _ _))
  have h4 := sat_toRO hp h3
  have hro : ∀ a c, (roImage h₁).phys a = some c → ∃ b, c = .ro b := fun _ _ hc => roImage_cells_ro hp hc
  have h5 := Satisfies.mono (sepConj_mono_left (exactly_dup hro hsub)) h4
  refine ⟨exactly (roImage h₁) ∗ (exactly h₂ ∗ restrictRW h₁ R), ?_, ?_, ?_⟩
  ·
    have e : ((exactly hl ∗ exactly (roImage h₁)) ∗ (exactly h₂ ∗ (Q ∗ restrictRW h₁ R))) =
        ((exactly hl ∗ Q) ∗ (exactly (roImage h₁) ∗ (exactly h₂ ∗ restrictRW h₁ R))) := by
      rw [sepConj_assoc (exactly hl) (exactly (roImage h₁)), sepConj_assoc (exactly hl) Q,
        sepConj_left_comm (exactly h₂) Q, sepConj_left_comm (exactly (roImage h₁)) Q]
    rw [e] at h5
    exact Satisfies.mono (sepConj_mono_left (sepConj_mono_left (exactly_le hLent))) h5
  ·
    intro m X hm
    have := Satisfies.drop_mid (Satisfies.drop_mid hm)
    exact Satisfies.mono (sepConj_mono_right (restrictRW_le _ _)) this
  ·
    intro m Q' hnoro hm
    rw [sepConj_left_comm] at hm
    have hav : AvoidRW h₁ (Q' ∗ (exactly h₂ ∗ restrictRW h₁ R)) :=
      AvoidRW.sepConj (AvoidRW.of_noRO hnoro)
        (AvoidRW.sepConj (AvoidRW.exactly fun _ _ ha => disj_none_of_rw hd12 ha) (AvoidRW.restrict _ _))
    have h6 := sat_regain hp hav hm
    rw [sepConj_left_comm Q' (exactly h₂), ← sepConj_assoc (exactly h₁) (exactly h₂)] at h6
    have h7 := Satisfies.mono (sepConj_mono_left (entails_trans exactly_union_join (exactly_le hOwn))) h6
    have h8 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (restrictRW_le h₁ R))) h7
    rwa [← sepConj_assoc] at h8

/-- The two clauses `Lend.core` gives the callee's frame `R''`, as a property of `R''` alone. -/
def FrameBack (Own R R'' : SepProp) : Prop :=
  (∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ R'') → m ⊨ X ∗ R) ∧
  (∀ (m : Mem 64) (Q' : SepProp), SepProp.NoRO Q' → (m ⊨ Q' ∗ R'') → m ⊨ (Own ∗ Q') ∗ R)

/-- One frame for every memory: some frame with the two clauses of `Lend.core` (new on x86). -/
def lendFrame (Own R : SepProp) : SepProp :=
  ∃∗ F : {F : SepProp // FrameBack Own R F}, F.val

/-- **The core of lending with one frame** (new on x86): `Lend.core` with the frame `lendFrame Own R`, which
depends on neither the memory nor the split of the caller's heap. A contract (`X86WP.Mech.Contract.Meets`)
fixes the caller's frame before the entry state, so the contract rule uses this form. At a return `Own` comes
back on the same heap as at the call (the proof of `Lend.core`). -/
theorem core_frame {Own Lent Q R : SepProp} (hlend : Lends Own Lent) :
    (∀ m0 : Mem 64, (m0 ⊨ (Own ∗ Q) ∗ R) → m0 ⊨ (Lent ∗ Q) ∗ lendFrame Own R) ∧
    (∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ lendFrame Own R) → m ⊨ X ∗ R) ∧
    (∀ (m : Mem 64) (Q' : SepProp), SepProp.NoRO Q' →
      (m ⊨ Q' ∗ lendFrame Own R) → m ⊨ (Own ∗ Q') ∗ R) := by
  have hopen : ∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ lendFrame Own R) →
      ∃ F : {F : SepProp // FrameBack Own R F}, m ⊨ X ∗ F.val := by
    intro m X hm
    rw [lendFrame, sepConj_sepExists] at hm
    obtain ⟨hh, ⟨F, hF⟩, hk⟩ := hm
    exact ⟨F, hh, hF, hk⟩
  refine ⟨fun m0 h0 => ?_, fun m X hm => ?_, fun m Q' hnoro hm => ?_⟩
  · obtain ⟨R'', hstart, hdrop, hback⟩ := core hlend h0
    exact Satisfies.mono (sepConj_mono_right
      (sepExists_intro (P := fun F : {F : SepProp // FrameBack Own R F} => F.val) ⟨R'', hdrop, hback⟩))
      hstart
  · obtain ⟨F, hF⟩ := hopen m X hm
    exact F.2.1 m X hF
  · obtain ⟨F, hF⟩ := hopen m Q' hm
    exact F.2.2 m Q' hnoro hF

end Lend

/-! ## Showing `Lends`: combinators -/

section LendsCombinators

open Lend

theorem Lend.plain_empty : Plain Heap.empty :=
  ⟨fun _ _ h => by simp at h, rfl⟩

theorem Lend.subPlain_empty (X : Heap) : SubPlain Heap.empty X :=
  ⟨fun _ _ h => by simp at h, rfl⟩

theorem Lend.roImage_empty : roImage Heap.empty = Heap.empty := by
  ext a <;> rfl

theorem Lend.plain_union {h₁ h₂ : Heap} (p₁ : Plain h₁) (p₂ : Plain h₂) : Plain (h₁.union h₂) := by
  refine ⟨fun a c hc => ?_, ?_⟩
  · cases ha : h₁.phys a with
    | none => rw [union_phys_right ha] at hc; exact p₂.cells a c hc
    | some c' => rw [union_phys_left ha] at hc; exact (Option.some.inj hc) ▸ p₁.cells a c' ha
  · funext a
    simp [congrFun p₁.mapped a, congrFun p₂.mapped a]

theorem Lend.roImage_union (h₁ h₂ : Heap) : roImage (h₁.union h₂) = (roImage h₁).union (roImage h₂) := by
  ext a
  · cases ha : h₁.phys a with
    | none => rw [roImage_phys, union_phys_right ha, union_phys_right (roImage_of_none ha), roImage_phys]
    | some c =>
      rw [roImage_phys, union_phys_left ha]
      cases c with
      | rw b => rw [union_phys_left (roImage_of_rw ha)]
      | ro b => rw [union_phys_left (roImage_of_ro ha)]
  · rfl

/-- Read-only images of disjoint heaps are disjoint. -/
theorem Lend.roImage_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    (roImage h₁).Disjoint (roImage h₂) := by
  refine ⟨fun a => ?_, fun a => Or.inl rfl⟩
  cases h1 : h₁.phys a with
  | none => rw [roImage_of_none h1]; exact Heap.CellDisjoint.none_left _
  | some c =>
    cases h2 : h₂.phys a with
    | none => rw [roImage_of_none h2]; exact Heap.CellDisjoint.none_right _
    | some c' =>
      rcases hd.1 a with e | e | ⟨b, e1, e2⟩
      · rw [h1] at e; cases e
      · rw [h2] at e; cases e
      · rw [roImage_of_ro e1, roImage_of_ro e2]
        exact Or.inr (Or.inr ⟨b, rfl, rfl⟩)

/-- Parts of disjoint heaps of read-only cells are disjoint, and their union is a part of the union. -/
theorem Lend.subPlain_union {la lb X Y : Heap} (hX : SubPlain la X) (hY : SubPlain lb Y)
    (hXY : X.Disjoint Y) :
    la.Disjoint lb ∧ SubPlain (la.union lb) (X.union Y) := by
  have hd : la.Disjoint lb := by
    refine ⟨fun a => ?_, fun a => Or.inl (congrFun hX.mapped a)⟩
    cases e1 : la.phys a with
    | none => exact Heap.CellDisjoint.none_left _
    | some c =>
      cases e2 : lb.phys a with
      | none => exact Heap.CellDisjoint.none_right _
      | some c' =>
        have x1 := hX.cells a c e1
        have y1 := hY.cells a c' e2
        rcases hXY.1 a with e | e | ⟨b, e3, e4⟩
        · rw [x1] at e; cases e
        · rw [y1] at e; cases e
        · rw [x1] at e3; rw [y1] at e4; cases e3; cases e4
          exact Or.inr (Or.inr ⟨b, rfl, rfl⟩)
  refine ⟨hd, ⟨fun a c hc => ?_, ?_⟩⟩
  · cases e1 : la.phys a with
    | some c' =>
      rw [union_phys_left e1] at hc
      exact (Option.some.inj hc) ▸ union_phys_left (hX.cells a c' e1)
    | none =>
      rw [union_phys_right e1] at hc
      have y1 := hY.cells a c hc
      cases ex : X.phys a with
      | none => rw [union_phys_right ex]; exact y1
      | some cx =>
        rw [union_phys_left ex]
        rcases hXY.1 a with e | e | ⟨b, e3, e4⟩
        · rw [ex] at e; cases e
        · rw [y1] at e; cases e
        · rw [ex] at e3; rw [y1] at e4; rw [e3, e4]
  · funext a
    simp [congrFun hX.mapped a, congrFun hY.mapped a]

/-- `Own` kept whole by the caller lends nothing. -/
theorem Lends.keep (O : SepProp) : Lends O SepProp.emp := by
  intro h _
  exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, plain_empty,
    Heap.empty, rfl, subPlain_empty _⟩

theorem Lends.pure (φ : Prop) : Lends ⌜φ⌝ ⌜φ⌝ := by
  rintro h ⟨rfl, hφ⟩
  exact ⟨Heap.empty, Heap.empty, Heap.empty_disjoint _, (Heap.empty_union _).symm,
    plain_empty, Heap.empty, ⟨rfl, hφ⟩, subPlain_empty _⟩

theorem Lends.mono {O L L' : SepProp} (h : Lends O L) (hL : L ⊢ L') : Lends O L' := by
  intro hh ho
  obtain ⟨h₁, h₂, hd, he, hp, hl, hLh, hs⟩ := h hh ho
  exact ⟨h₁, h₂, hd, he, hp, hl, hL hl hLh, hs⟩

theorem Lends.of_entails {O O' L : SepProp} (hO : O' ⊢ O) (h : Lends O L) : Lends O' L :=
  fun hh ho => h hh (hO hh ho)

theorem Lends.sepExists {α : Sort _} {O L : α → SepProp} (h : ∀ v, Lends (O v) (L v)) :
    Lends (SepProp.sepExists O) (SepProp.sepExists L) := by
  rintro hh ⟨v, hv⟩
  obtain ⟨h₁, h₂, hd, he, hp, hl, hLh, hs⟩ := h v hh hv
  exact ⟨h₁, h₂, hd, he, hp, hl, ⟨v, hLh⟩, hs⟩

theorem Lends.sepConj {O₁ O₂ L₁ L₂ : SepProp} (h₁ : Lends O₁ L₁) (h₂ : Lends O₂ L₂) :
    Lends (O₁ ∗ O₂) (L₁ ∗ L₂) := by
  rintro h ⟨hA, hB, dAB, rfl, hOA, hOB⟩
  obtain ⟨a₁, a₂, da, rfl, pa, la, hla, sa⟩ := h₁ hA hOA
  obtain ⟨b₁, b₂, db, rfl, pb, lb, hlb, sb⟩ := h₂ hB hOB
  obtain ⟨d1, d2⟩ := (Heap.disjoint_union_left da).mp dAB
  obtain ⟨d11, d12⟩ := (Heap.disjoint_union_right db).mp d1
  obtain ⟨d21, d22⟩ := (Heap.disjoint_union_right db).mp d2
  have dnew : (a₁.union b₁).Disjoint (a₂.union b₂) := by
    refine (Heap.disjoint_union_left d11).mpr ⟨?_, ?_⟩
    · exact (Heap.disjoint_union_right d22).mpr ⟨da, d12⟩
    · exact (Heap.disjoint_union_right d22).mpr ⟨d21.symm, db⟩
  have heq : (a₁.union a₂).union (b₁.union b₂) = (a₁.union b₁).union (a₂.union b₂) := by
    rw [Heap.union_assoc a₁ a₂, ← Heap.union_assoc a₂ b₁ b₂, Heap.union_comm d21,
      Heap.union_assoc b₁ a₂ b₂, ← Heap.union_assoc a₁ b₁]
  obtain ⟨dl, sl⟩ := subPlain_union sa sb (roImage_disjoint d11)
  refine ⟨a₁.union b₁, a₂.union b₂, dnew, heq, plain_union pa pb, la.union lb,
    ⟨la, lb, dl, rfl, hla, hlb⟩, ?_⟩
  rw [roImage_union]; exact sl

/-- The read-only image of read-write bytes is the read-only bytes. -/
theorem Lend.roImage_bytesK_rw (a : BitVec 64) (bs : List (BitVec 8)) :
    roImage (Heap.bytesK .rw a bs) = Heap.bytesK .ro a bs := by
  apply Heap.ext
  · funext x
    rw [roImage_phys]
    by_cases hx : (x - a).toNat < bs.length
    · simp only [Heap.bytesK, hx, ↓reduceDIte]
    · simp only [Heap.bytesK, hx, ↓reduceDIte]
  · rfl

theorem Lends.emp : Lends SepProp.emp SepProp.emp := Lends.keep SepProp.emp

theorem Lends.pointsToBytes (a : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    Lends (a ↦ₛ bs) (a ↦ᵣ bs) := by
  intro h hh
  obtain ⟨_, rfl⟩ := pointsToBytes_holds.mp hh
  refine ⟨Heap.bytesK .rw a bs, Heap.empty, Heap.disjoint_empty _, (Heap.union_empty _).symm,
    Plain.of_mapped rfl, Heap.bytesK .ro a bs, (pointsToBytesRO_holds hlen).mpr rfl, ?_⟩
  rw [roImage_bytesK_rw]
  exact ⟨fun _ _ h => h, rfl⟩

theorem Lends.pointsTo32 (a : BitVec 64) (v : BitVec 32) : Lends (a ↦₃₂ v) (a ↦₃₂ᵣ v) := by
  rw [pointsTo32_eq, pointsTo32RO_eq]; exact Lends.pointsToBytes _ _ (by simp)

theorem Lends.pointsTo64 (a v : BitVec 64) : Lends (a ↦₆₄ v) (a ↦₆₄ᵣ v) := by
  rw [pointsTo64_eq, pointsTo64RO_eq]; exact Lends.pointsToBytes _ _ (by simp)

theorem Lends.pointsToWords64 (a : BitVec 64) (ws : List (BitVec 64)) :
    Lends (a ↦₆₄* ws) (a ↦₆₄ᵣ* ws) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords64_nil, pointsToWords64RO_nil]; exact Lends.emp
  | cons w ws ih =>
    rw [pointsToWords64_cons, pointsToWords64RO_cons]
    exact Lends.sepConj (Lends.pointsTo64 a w) (ih (a + 8#64))

/-! ## Read-only assertions may be held twice (keep a copy of the rodata before a call) -/

/-- Every heap of `P` is made of read-only byte cells only (no mapping token; ARM: also no ghost entry). -/
def ROPlain (P : SepProp) : Prop :=
  ∀ h, P.holds h → (∀ a c, h.phys a = some c → ∃ b, c = .ro b) ∧ h.mapped = (fun _ => false)

theorem ROPlain.emp : ROPlain SepProp.emp := by
  intro h hh
  rw [show h = Heap.empty from hh]
  exact ⟨fun _ _ hc => by simp at hc, rfl⟩

theorem ROPlain.pure (φ : Prop) : ROPlain ⌜φ⌝ := by
  intro h hh
  rw [hh.1]
  exact ⟨fun _ _ hc => by simp at hc, rfl⟩

theorem ROPlain.sepExists {α : Sort _} {P : α → SepProp} (h : ∀ x, ROPlain (P x)) :
    ROPlain (SepProp.sepExists P) := by
  rintro hh ⟨x, hx⟩
  exact h x hh hx

theorem ROPlain.sepConj {P Q : SepProp} (hP : ROPlain P) (hQ : ROPlain Q) : ROPlain (P ∗ Q) := by
  rintro h ⟨h₁, h₂, _, rfl, hp, hq⟩
  obtain ⟨c₁, m₁⟩ := hP h₁ hp
  obtain ⟨c₂, m₂⟩ := hQ h₂ hq
  refine ⟨fun a c hc => ?_, ?_⟩
  · cases e : h₁.phys a with
    | none => rw [union_phys_right e] at hc; exact c₂ a c hc
    | some c' => rw [union_phys_left e] at hc; exact (Option.some.inj hc) ▸ c₁ a c' e
  · funext a
    simp [congrFun m₁ a, congrFun m₂ a]

theorem ROPlain.pointsTo8RO (a : BitVec 64) (v : BitVec 8) : ROPlain (a ↦₈ᵣ v) := by
  intro h hh
  rw [show h = Heap.singletonRO a v from hh]
  refine ⟨fun x c hc => ?_, rfl⟩
  simp only [Heap.singletonRO] at hc
  split at hc
  · cases hc; exact ⟨v, rfl⟩
  · cases hc

theorem ROPlain.pointsToBytesRO (a : BitVec 64) (bs : List (BitVec 8)) : ROPlain (a ↦ᵣ bs) := by
  induction bs generalizing a with
  | nil => rw [pointsToBytesRO_nil]; exact ROPlain.emp
  | cons b bs ih =>
    rw [pointsToBytesRO_cons]; exact (ROPlain.pointsTo8RO a b).sepConj (ih _)

theorem ROPlain.pointsTo32RO (a : BitVec 64) (v : BitVec 32) : ROPlain (a ↦₃₂ᵣ v) := by
  rw [pointsTo32RO_eq]; exact ROPlain.pointsToBytesRO _ _

theorem ROPlain.pointsTo64RO (a v : BitVec 64) : ROPlain (a ↦₆₄ᵣ v) := by
  rw [pointsTo64RO_eq]; exact ROPlain.pointsToBytesRO _ _

theorem ROPlain.pointsToWords64RO (a : BitVec 64) (ws : List (BitVec 64)) : ROPlain (a ↦₆₄ᵣ* ws) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords64RO_nil]; exact ROPlain.emp
  | cons w ws ih => rw [pointsToWords64RO_cons]; exact (ROPlain.pointsTo64RO a w).sepConj (ih _)

/-- **A read-only assertion may be held twice**: duplicate the rodata before a lending call, give one copy
to the callee (dropped from what you keep, `hpost`), keep the other in your own frame. -/
theorem Lend.dup {P : SepProp} (hP : ROPlain P) : P ⊢ P ∗ P := by
  intro h hh
  obtain ⟨hc, hm⟩ := hP h hh
  have hd : h.Disjoint h := by
    refine ⟨fun a => ?_, fun a => Or.inl (congrFun hm a)⟩
    cases e : h.phys a with
    | none => exact Heap.CellDisjoint.none_left _
    | some c => obtain ⟨b, rfl⟩ := hc a c e; exact Or.inr (Or.inr ⟨b, rfl, rfl⟩)
  exact ⟨h, h, hd, (union_self h).symm, hh, hh⟩

end LendsCombinators

/-! ## Helpers for `hpost`: what the caller keeps of the callee's post -/

/-- Keep the left part, drop the right part. -/
theorem Lend.post_keep_left (P J : SepProp) : P ∗ J ⊢ P ∗ anyHeap :=
  sepConj_mono_right (entails_anyHeap J)

/-- Under the callee's existentials (result, metrics, ...): keep the same existentials. -/
theorem Lend.post_sepExists {α : Sort _} {P Q : α → SepProp} (h : ∀ a, P a ⊢ Q a ∗ anyHeap) :
    SepProp.sepExists P ⊢ SepProp.sepExists Q ∗ anyHeap := by
  rintro hh ⟨a, ha⟩
  obtain ⟨h₁, h₂, hd, he, hq, hj⟩ := h a hh ha
  exact ⟨h₁, h₂, hd, he, ⟨a, hq⟩, hj⟩

end X86WP.Heap
