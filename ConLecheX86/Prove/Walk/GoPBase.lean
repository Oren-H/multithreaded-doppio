import ConLecheX86.Prove.Walk.InstRevStable
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Walk.GoP

/-! ## The state between children -/

/-- The binder node of the `lam`/`forallE` arm. -/
def binNode (lam : Bool) (ty b : Nat) : NodeE := if lam then .lam ty b else .forallE ty b

/-! ## The cut table -/

variable [XHost]

/-! ## The contract's fields in rewriting form -/

/-! ## Opening a callee's post under `wpS` (the room in front, the frame behind) -/

omit [XHost] in
theorem sat_open2 {α β : Type} {A F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

omit [XHost] in
theorem sat_open3 {α β γ : Type} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-! ## Ends and returns -/

omit [XHost] in
theorem Kept.trans' {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
/-- The three pushed words of a compound frame and the room below them are the room of the entry. -/
theorem frame_fold {r : BitVec 64} {dd : Nat} (h24 : 24 ≤ dd) (hdd : dd < 2 ^ 64) (a b c : BitVec 64) :
    (r ↦₆₄ c) ∗ memRegion (r - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗ ((r + 8#64) ↦₆₄ b) ∗
      ((r + 16#64) ↦₆₄ a) ⊢ memRegion (r + 24#64 - BitVec.ofNat 64 dd) dd := by
  have e0 : r + 24#64 - BitVec.ofNat 64 dd = r - BitVec.ofNat 64 (dd - 24) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e1 : r - BitVec.ofNat 64 (dd - 24) + BitVec.ofNat 64 (dd - 24) = r := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e0, show dd = (dd - 24) + (8 + (8 + 8)) by omega,
    memRegion_split _ _ _ (by omega), show dd - 24 + (8 + (8 + 8)) - 24 = dd - 24 by omega, e1,
    memRegion_split _ _ _ (by omega), memRegion_split (r + BitVec.ofNat 64 8) _ _ (by omega)]
  have e2 : r + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e2]
  refine entails_trans (Entails.of_eq (Q := memRegion (r - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗ (r ↦₆₄ c) ∗
    ((r + 8#64) ↦₆₄ b) ∗ ((r + 16#64) ↦₆₄ a))) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion r c)
    (sepConj_mono (pointsTo64_memRegion _ b) (pointsTo64_memRegion _ a))))

omit [XHost] in
/-- The pushed word of the bvar arm and the room below it are the room of the entry. -/
theorem re_fold {r : BitVec 64} {dd : Nat} (h8 : 8 ≤ dd) (hdd : dd < 2 ^ 64) (c : BitVec 64) :
    (r ↦₆₄ c) ∗ memRegion (r - BitVec.ofNat 64 (dd - 8)) (dd - 8) ⊢ memRegion (r + 8#64 - BitVec.ofNat 64 dd) dd := by
  have e0 : r + 8#64 - BitVec.ofNat 64 dd = r - BitVec.ofNat 64 (dd - 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e1 : r - BitVec.ofNat 64 (dd - 8) + BitVec.ofNat 64 (dd - 8) = r := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e0, show dd = (dd - 8) + 8 by omega, memRegion_split _ _ _ (by omega), show dd - 8 + 8 - 8 = dd - 8 by omega,
    e1, sepConj_comm (memRegion _ _)]
  exact sepConj_mono_left (pointsTo64_memRegion _ _)

/-! ## The children of a node (handles below it, decodes) -/

theorem app_kids {st : Store} (hwf : st.WF) {h f a : Handle} {E : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some E) :
    f < h ∧ a < h ∧ ∃ ef ea, st.decodeE f = some ef ∧ st.decodeE a = some ea ∧ E = .app ef ea := by
  have h2 := decodeE_of_view hwf hv
  rw [hd] at h2
  obtain ⟨ef, ea, hf, ha, rfl⟩ := opt2_eq_some.mp h2.symm
  obtain ⟨f', a', hv', hf', ha', -, -⟩ := decodeE_app_inv hd
  rw [hv] at hv'; cases hv'
  exact ⟨hf', ha', ef, ea, hf, ha, rfl⟩

theorem lam_kids {st : Store} (hwf : st.WF) {h f a : Handle} {E : Expr}
    (hv : st.viewE? h = some (.lam f a)) (hd : st.decodeE h = some E) :
    f < h ∧ a < h ∧ ∃ ef ea, st.decodeE f = some ef ∧ st.decodeE a = some ea ∧ E = .lam ef ea := by
  have h2 := decodeE_of_view hwf hv
  rw [hd] at h2
  obtain ⟨ef, ea, hf, ha, rfl⟩ := opt2_eq_some.mp h2.symm
  obtain ⟨f', a', hv', hf', ha', -, -⟩ := decodeE_lam_inv hd
  rw [hv] at hv'; cases hv'
  exact ⟨hf', ha', ef, ea, hf, ha, rfl⟩

theorem pi_kids {st : Store} (hwf : st.WF) {h f a : Handle} {E : Expr}
    (hv : st.viewE? h = some (.forallE f a)) (hd : st.decodeE h = some E) :
    f < h ∧ a < h ∧ ∃ ef ea, st.decodeE f = some ef ∧ st.decodeE a = some ea ∧ E = .forallE ef ea := by
  have h2 := decodeE_of_view hwf hv
  rw [hd] at h2
  obtain ⟨ef, ea, hf, ha, rfl⟩ := opt2_eq_some.mp h2.symm
  obtain ⟨f', a', hv', hf', ha', -, -⟩ := decodeE_forallE_inv hd
  rw [hv] at hv'; cases hv'
  exact ⟨hf', ha', ef, ea, hf, ha, rfl⟩

theorem bin_kids {st : Store} (hwf : st.WF) {lam : Bool} {h f a : Handle} {E : Expr}
    (hv : st.viewE? h = some (binNode lam f a)) (hd : st.decodeE h = some E) :
    f < h ∧ a < h ∧ ∃ ef ea, st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  cases lam
  · obtain ⟨h1, h2, ef, ea, h3, h4, -⟩ := pi_kids hwf hv hd; exact ⟨h1, h2, ef, ea, h3, h4⟩
  · obtain ⟨h1, h2, ef, ea, h3, h4, -⟩ := lam_kids hwf hv hd; exact ⟨h1, h2, ef, ea, h3, h4⟩

theorem let_kids {st : Store} (hwf : st.WF) {h ty v b : Handle} {E : Expr}
    (hv : st.viewE? h = some (.letE ty v b)) (hd : st.decodeE h = some E) :
    ty < h ∧ v < h ∧ b < h ∧ ∃ et ev eb, st.decodeE ty = some et ∧ st.decodeE v = some ev ∧
      st.decodeE b = some eb := by
  have h2 := decodeE_of_view hwf hv
  rw [hd] at h2
  obtain ⟨et, ev, eb, ht, hv2, hb, rfl⟩ := opt3_eq_some.mp h2.symm
  obtain ⟨t', v', b', hv', ht', hv'', hb', -, -, -⟩ := decodeE_letE_inv hd
  rw [hv] at hv'; cases hv'
  exact ⟨ht', hv'', hb', et, ev, eb, ht, hv2, hb⟩

theorem proj_kids {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat} {E : Expr}
    (hv : st.viewE? h = some (.proj sn i e)) (hd : st.decodeE h = some E) :
    sn < h ∧ e < h ∧ ∃ nn ee, st.decodeN sn = some nn ∧ st.decodeE e = some ee := by
  have h2 := decodeE_of_view hwf hv
  rw [hd] at h2
  obtain ⟨nn, ee, hn, he, rfl⟩ := opt2_eq_some.mp h2.symm
  obtain ⟨sn', e', hv', hn', he', -, -⟩ := decodeE_proj_inv hd
  rw [hv] at hv'; cases hv'
  exact ⟨hn', he', nn, ee, hn, he⟩

/-! ## The facts of the ghost that the walk does not change; a child's call -/

/-- The reservation of a callee `j` bytes further down. -/
theorem StackAt.down {d j : Nat} {r : BitVec 64} (h : StackAt d r) (hd : d < 2 ^ 64) (hj : j ≤ d) :
    StackAt (d - j) (r - BitVec.ofNat 64 j) := by
  have e : r - BitVec.ofNat 64 j - BitVec.ofNat 64 (d - j) = r - BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : (r - BitVec.ofNat 64 d - (r - BitVec.ofNat 64 d)).toNat = 0 := by simp
  unfold StackAt
  rw [e]
  exact ⟨h.1.within (by rw [e2]; omega), h.2.within (by rw [e2]; omega)⟩

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

theorem view_tag {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    (tagOf (.e v) = 1 → ∃ i, st.viewE? h = some (.bvar i)) ∧
    (tagOf (.e v) = 5 → ∃ f a, st.viewE? h = some (.app f a)) ∧
    (tagOf (.e v) = 6 → ∃ ty b, st.viewE? h = some (binNode true ty b)) ∧
    (tagOf (.e v) = 7 → ∃ ty b, st.viewE? h = some (binNode false ty b)) ∧
    (tagOf (.e v) = 8 → ∃ ty w b, st.viewE? h = some (.letE ty w b)) ∧
    (tagOf (.e v) = 11 → ∃ sn i e, st.viewE? h = some (.proj sn i e)) := by
  cases v <;> simp_all [tagOf, binNode]

omit [XHost] in
theorem frame_fold' {r : BitVec 64} {dd : Nat} (h24 : 24 ≤ dd) (hdd : dd < 2 ^ 64) (a b c : BitVec 64) :
    (r ↦₆₄ c) ∗ memRegion (r - BitVec.ofNat 64 (dd - 8 - 8 - 8)) (dd - 8 - 8 - 8) ∗ ((r + 8#64) ↦₆₄ b) ∗
      ((r + 16#64) ↦₆₄ a) ⊢ memRegion (r + 24#64 - BitVec.ofNat 64 dd) dd := by
  rw [show dd - 8 - 8 - 8 = dd - 24 by omega]
  exact frame_fold h24 hdd a b c

/-- `xdrop h`: from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))` close `m ⊨ anyHeap ∗ R` (every part but the last dropped). -/
macro "xdrop " h:ident : tactic => `(tactic| (
  have h0 := any_frame $h
  repeat (first | exact h0 | replace h0 := any_absorb h0)))

end ConLecheX86.Prove.Walk.GoP
