import ConLecheX86.Prove.F11.StreamForm
import X86WP.Heap.Lend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.F11

/-- An assertion that holds of one heap at most. -/
def Exact (P : SepProp) : Prop := ∀ h₁ h₂, P.holds h₁ → P.holds h₂ → h₁ = h₂

theorem Exact.emp : Exact SepProp.emp := by
  intro h₁ h₂ e₁ e₂; exact e₁.trans e₂.symm

theorem Exact.sepConj {P Q : SepProp} (hP : Exact P) (hQ : Exact Q) : Exact (P ∗ Q) := by
  rintro h h' ⟨a, b, -, rfl, ha, hb⟩ ⟨a', b', -, rfl, ha', hb'⟩
  rw [hP a a' ha ha', hQ b b' hb hb']

theorem Exact.pointsTo8RO (a : BitVec 64) (v : BitVec 8) : Exact (a ↦₈ᵣ v) := by
  intro h₁ h₂ e₁ e₂; exact e₁.trans e₂.symm

theorem Exact.pointsTo64RO (a v : BitVec 64) : Exact (a ↦₆₄ᵣ v) := by
  delta X86WP.Heap.pointsTo64RO
  repeat (first | exact Exact.pointsTo8RO _ _ | refine Exact.sepConj (Exact.pointsTo8RO _ _) ?_)

theorem Exact.wordsRO (a : BitVec 64) (ws : List (BitVec 64)) : Exact (a ↦₆₄ᵣ* ws) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords64RO_nil]; exact Exact.emp
  | cons w ws ih => rw [pointsToWords64RO_cons]; exact (Exact.pointsTo64RO a w).sepConj (ih _)

/-- **Two copies of an exact assertion are one.** -/
theorem Exact.merge {P : SepProp} (hP : Exact P) : P ∗ P ⊢ P := by
  rintro h ⟨a, b, -, rfl, ha, hb⟩
  rw [hP b a hb ha, Lend.union_self]; exact ha

theorem wordsRO_merge (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄ᵣ* ws) ∗ (a ↦₆₄ᵣ* ws) ⊢ (a ↦₆₄ᵣ* ws) :=
  (Exact.wordsRO a ws).merge

theorem wordsRO_dup (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄ᵣ* ws) ⊢ (a ↦₆₄ᵣ* ws) ∗ (a ↦₆₄ᵣ* ws) :=
  Lend.dup (ROPlain.pointsToWords64RO a ws)

theorem chunk_run (b : BitVec 64) (ws : List (BitVec 64)) (o L : Nat) (h : o + L ≤ ws.length) :
    (b ↦₆₄ᵣ* ws) = ((b ↦₆₄ᵣ* ws.take o) ∗ ((b + BitVec.ofNat 64 (8 * o)) ↦₆₄ᵣ* (ws.drop o).take L) ∗
      ((b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * L)) ↦₆₄ᵣ* (ws.drop o).drop L)) := by
  rw [wordsRO_split b ws o, wordsRO_split _ (ws.drop o) L]
  simp only [List.length_take, List.length_drop]
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]

/-- **A copy of a run of a chunk**, the chunk staying whole. -/
theorem chunk_take (b : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (rec : List (BitVec 64))
    (h : o + rec.length ≤ ws.length) (hr : rec = (ws.drop o).take rec.length) :
    (b ↦₆₄ᵣ* ws) ⊢ (b ↦₆₄ᵣ* ws) ∗ ((b + BitVec.ofNat 64 (8 * o)) ↦₆₄ᵣ* rec) := by
  rw [chunk_run b ws o rec.length h, ← hr]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (wordsRO_dup _ rec))) ?_
  xent

/-- **A copy of a run of a chunk given back.** -/
theorem chunk_give (b : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (rec : List (BitVec 64))
    (h : o + rec.length ≤ ws.length) (hr : rec = (ws.drop o).take rec.length) :
    (b ↦₆₄ᵣ* ws) ∗ ((b + BitVec.ofNat 64 (8 * o)) ↦₆₄ᵣ* rec) ⊢ (b ↦₆₄ᵣ* ws) := by
  rw [chunk_run b ws o rec.length h, ← hr]
  refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (wordsRO_merge _ rec)))
  xent

/-- **A copy of a record of the chunks**, the chunks staying whole. -/
theorem ro_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    ROCells R ⊢ ROCells R ∗ (a ↦₆₄ᵣ* rec) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    simp only [ROCells]
    rcases List.mem_cons.mp hc' with rfl | hc'
    · refine SepProp.entails_trans (sepConj_mono_left (chunk_take c'.1 c'.2 o rec hl hr)) ?_
      xent
    · refine SepProp.entails_trans (sepConj_mono_right (ih ⟨c', hc', o, rfl, hl, hr⟩)) ?_
      xent

/-- **A copy of a record of the chunks given back.** -/
theorem ro_give {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    ROCells R ∗ (a ↦₆₄ᵣ* rec) ⊢ ROCells R := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    simp only [ROCells]
    rcases List.mem_cons.mp hc' with rfl | hc'
    · refine SepProp.entails_trans ?_ (sepConj_mono_left (chunk_give c'.1 c'.2 o rec hl hr))
      xent
    · refine SepProp.entails_trans ?_ (sepConj_mono_right (ih ⟨c', hc', o, rfl, hl, hr⟩))
      xent

end ConLecheX86.Prove.F11
