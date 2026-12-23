import ConLecheX86.Prove.Env.InstallQuot

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Link

namespace ConLecheX86.Prove.Env.InstallQuot

/-! ## Stack slots -/

theorem cells_words : ∀ (k : Nat) (a : BitVec 64),
    cells a k ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws)
  | 0, a => by
    rw [cells_zero]
    exact entails_trans (pure_intro (φ := ([] : List (BitVec 64)).length = 0) rfl)
      (sepExists_intro (P := fun ws : List (BitVec 64) => ⌜ws.length = 0⌝ ∗ (a ↦₆₄* ws)) [])
  | k + 1, a => by
    rw [cells_succ]
    refine sepExists_elim fun v => ?_
    refine entails_trans (sepConj_mono (entails_refl _) (cells_words k (a + 8#64))) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    rw [sepConj_pure_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws : List (BitVec 64) => ⌜ws.length = k + 1⌝ ∗ (a ↦₆₄* ws))
      (v :: ws))
    exact entails_trans (entails_refl _) (pure_intro (by simp [hl]))

theorem words_cells : ∀ (ws : List (BitVec 64)) (a : BitVec 64), (a ↦₆₄* ws) ⊢ cells a ws.length
  | [], a => by rw [List.length_nil, cells_zero]; exact entails_refl _
  | v :: ws, a => by
    rw [List.length_cons, cells_succ]
    exact entails_trans (sepConj_mono (entails_refl _) (words_cells ws (a + 8#64)))
      (sepExists_intro (P := fun v : BitVec 64 => (a ↦₆₄ v) ∗ cells (a + 8#64) ws.length) v)

/-- A region of `8 k` bytes is `k` words (some words). -/
theorem region_words (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  rw [memRegion_cells a k h]; exact cells_words k a

/-- Words are a region. -/
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [memRegion_cells a ws.length h]; exact words_cells ws a

/-- In a satisfied assertion, a region of `8 k` bytes is some `k` words. -/
theorem sat_region_words {m : DataMem} {P Q : SepProp} {a : BitVec 64} {k : Nat} (h : 8 * k ≤ 2 ^ 64)
    (hm : m ⊨ P ∗ memRegion a (8 * k) ∗ Q) :
    ∃ ws : List (BitVec 64), ws.length = k ∧ m ⊨ P ∗ (a ↦₆₄* ws) ∗ Q := by
  have E : P ∗ memRegion a (8 * k) ∗ Q ⊢
      ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (P ∗ (a ↦₆₄* ws) ∗ Q) := by
    refine entails_trans (sepConj_mono_right (sepConj_mono (region_words a k h) (entails_refl Q))) ?_
    rw [sepExists_sepConj, sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws : List (BitVec 64) =>
      ⌜ws.length = k⌝ ∗ (P ∗ (a ↦₆₄* ws) ∗ Q)) ws)
    rw [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _
  obtain ⟨hh, ⟨ws, hq⟩, hk⟩ := Satisfies.mono E hm
  simp only [pure_sepConj] at hq
  exact ⟨ws, hq.1, hh, hq.2, hk⟩

/-! ## Maker steps -/

/-- A successful intern keeps the declaration numbers. -/
theorem intern_decl {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    st'.decl = st.decl := by
  rcases intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · rfl
  · rfl

/-- A successful intern only grows the store. -/
theorem intern_ext {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hi : st.intern v = some (h, st')) :
    st.Ext st' := by
  rcases intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact Store.Ext.refl _
  · exact addNode_ext hwf v

/-- An intern of a node that is not a name makes no name node. -/
theorem intern_names {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st'))
    (hv : ∀ w, v ≠ .n w) {g : Handle} {w : NodeN} (hg : st'.node? g = some (.n w)) :
    st.node? g = some (.n w) := by
  rcases intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hg
  · rw [addNode_node?] at hg
    split at hg
    · cases hg; exact absurd rfl (hv w)
    · exact hg

/-- **A maker step keeps the ENV view**: an intern of a node that is not a name, the image grown. -/
theorem envRep_intern {st st' : Store} {V : EnvV} {img img' : StoreImg} {e : EnvImg} {v : Node} {h : Handle}
    (hok : StoreImgOK st img) (hr : EnvRep st V img e) (hi : st.intern v = some (h, st'))
    (hv : ∀ w, v ≠ .n w) (hg : Grow img img') : EnvRep st' V img' e :=
  EnvRep.of_step hok hr (intern_ext hok.wf hi) (intern_decl hi) hg
    (fun _ _ hg' hn => by rw [intern_names hi hv hg'] at hn; cases hn)

end ConLecheX86.Prove.Env.InstallQuot
