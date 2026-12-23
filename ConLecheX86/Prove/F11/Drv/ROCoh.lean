import ConLecheX86.Prove.F11.KCallees

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F11.Drv

open ConLecheX86.Prove.F11

/-- **Coherent chunks**: two runs of the chunks at one address, of one length, are the same words. -/
def ROCoh (R : RO) : Prop :=
  ∀ a x y, InRO R a x → InRO R a y → x.length = y.length → x = y

namespace ROCohProof

/-- Every heap of `P` has the cell `c` at `a`. -/
def CellAt (P : SepProp) (a : BitVec 64) (c : HeapCell) : Prop :=
  ∀ h, P.holds h → h.phys a = some c

theorem CellAt.left {P Q : SepProp} {a : BitVec 64} {c : HeapCell} (hP : CellAt P a c) :
    CellAt (P ∗ Q) a c := by
  rintro h ⟨h₁, h₂, -, rfl, h1, -⟩
  simp only [Heap.union_phys, hP h₁ h1, Option.some_or]

theorem CellAt.right {P Q : SepProp} {a : BitVec 64} {c : HeapCell} (hQ : CellAt Q a c) :
    CellAt (P ∗ Q) a c := by
  rintro h ⟨h₁, h₂, hd, rfl, -, h2⟩
  have e2 := hQ h₂ h2
  simp only [Heap.union_phys, e2]
  rcases hd.1 a with h0 | h0 | ⟨b, hb1, hb2⟩
  · simp [h0]
  · rw [e2] at h0; cases h0
  · rw [hb1]; rw [e2] at hb2; rw [hb2]; rfl

theorem cellAt_ro8 (a : BitVec 64) (b : BitVec 8) : CellAt (a ↦₈ᵣ b) a (.ro b) := by
  intro h hh
  have : h = Heap.singletonRO a b := hh
  subst this
  simp [Heap.singletonRO]

/-- Byte `k` of a read-only word is a read-only cell at `a + k`. -/
theorem cellAt_ro64 (a v : BitVec 64) (k : Nat) (hk : k < 8) :
    CellAt (a ↦₆₄ᵣ v) (a + BitVec.ofNat 64 k) (.ro (v.extractLsb' (8 * k) 8)) := by
  unfold pointsTo64RO
  match k, hk with
  | 0, _ => exact CellAt.left (cellAt_ro8 _ _)
  | 1, _ => exact CellAt.right (CellAt.left (cellAt_ro8 _ _))
  | 2, _ => exact CellAt.right (CellAt.right (CellAt.left (cellAt_ro8 _ _)))
  | 3, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.left (cellAt_ro8 _ _))))
  | 4, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.left (cellAt_ro8 _ _)))))
  | 5, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right
      (CellAt.left (cellAt_ro8 _ _))))))
  | 6, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right
      (CellAt.left (cellAt_ro8 _ _)))))))
  | 7, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right
      (CellAt.right (cellAt_ro8 _ _)))))))
  | k + 8, h => exact absurd h (by omega)

/-- Byte `k` of word `j` of a read-only word list is a read-only cell at `a + 8 j + k`. -/
theorem cellAt_words (ws : List (BitVec 64)) (a : BitVec 64) (j : Nat) (hj : j < ws.length) (k : Nat)
    (hk : k < 8) :
    CellAt (a ↦₆₄ᵣ* ws) (a + BitVec.ofNat 64 (8 * j + k)) (.ro (ws[j].extractLsb' (8 * k) 8)) := by
  induction ws generalizing a j with
  | nil => simp at hj
  | cons w ws ih =>
    unfold pointsToWords64RO
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact CellAt.left (cellAt_ro64 a w k hk)
    | succ j =>
      have e : a + BitVec.ofNat 64 (8 * (j + 1) + k) = (a + 8#64) + BitVec.ofNat 64 (8 * j + k) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        congr 2
        omega
      rw [e]
      exact CellAt.right (ih (a + 8#64) j (by simp at hj; omega))

/-- Every byte of every chunk is a read-only cell of every heap of `ROCells R`. -/
theorem cellAt_cells {R : RO} {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ R) (j : Nat) (hj : j < c.2.length)
    (k : Nat) (hk : k < 8) :
    CellAt (ROCells R) (c.1 + BitVec.ofNat 64 (8 * j + k)) (.ro (c.2[j].extractLsb' (8 * k) 8)) := by
  induction R with
  | nil => cases hc
  | cons d R ih =>
    unfold ROCells
    rcases List.mem_cons.mp hc with rfl | hc
    · exact CellAt.left (cellAt_words _ _ j hj k hk)
    · exact CellAt.right (ih hc)

/-- Byte `k` of word `j` of a run of the chunks is a read-only cell at `a + 8 j + k`. -/
theorem cellAt_run {R : RO} {a : BitVec 64} {x : List (BitVec 64)} (hx : InRO R a x) (j : Nat)
    (hj : j < x.length) (k : Nat) (hk : k < 8) :
    CellAt (ROCells R) (a + BitVec.ofNat 64 (8 * j + k)) (.ro (x[j].extractLsb' (8 * k) 8)) := by
  obtain ⟨c, hc, o, rfl, hl, hr⟩ := hx
  have hxj : x[j] = c.2[o + j]'(by omega) := by
    rw [List.getElem_of_eq hr hj]
    simp only [List.getElem_take, List.getElem_drop]
  have e : c.1 + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * j + k) =
      c.1 + BitVec.ofNat 64 (8 * (o + j) + k) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
    omega
  rw [e, hxj]
  exact cellAt_cells hc (o + j) (by omega) k hk

/-- A word is its 8 little-endian bytes. -/
theorem word_of_bytes {v w : BitVec 64}
    (h : ∀ k, k < 8 → v.extractLsb' (8 * k) 8 = w.extractLsb' (8 * k) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun u => u.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb'] at h1
  have e : 8 * (i / 8) + i % 8 = i := by omega
  rw [e] at h1
  simpa [show i % 8 < 8 by omega] using h1

end ROCohProof

open ROCohProof in
/-- **A heap of `ROCells R` makes the chunks coherent.** -/
theorem ROCoh.of_holds {R : RO} {h : Heap} (hh : (ROCells R).holds h) : ROCoh R := by
  intro a x y hx hy hl
  apply List.ext_getElem hl
  intro j hjx hjy
  apply word_of_bytes
  intro k hk
  have h1 := cellAt_run hx j hjx k hk h hh
  have h2 := cellAt_run hy j hjy k hk h hh
  rw [h1] at h2
  exact HeapCell.ro.inj (Option.some.inj h2)

/-- **A heap of `ROCells R ∗ F` makes the chunks coherent.** -/
theorem ROCoh.of_sep {R : RO} {F : SepProp} {h : Heap} (hh : (ROCells R ∗ F).holds h) : ROCoh R := by
  obtain ⟨h₁, -, -, -, h1, -⟩ := hh
  exact ROCoh.of_holds h1

/-- **Memory that holds `ROCells R ∗ F` makes the chunks coherent** (the form of a `wpS` proof's memory fact). -/
theorem ROCoh.of_sat {R : RO} {F : SepProp} {m : Mem 64} (hm : m ⊨ ROCells R ∗ F) : ROCoh R := by
  obtain ⟨h, hh, -⟩ := hm
  exact ROCoh.of_sep hh

/-- **Memory that holds `P`, `P ⊢ ROCells R ∗ F`, makes the chunks coherent.** -/
theorem ROCoh.of_sat_ent {R : RO} {P F : SepProp} {m : Mem 64} (hm : m ⊨ P) (he : P ⊢ ROCells R ∗ F) :
    ROCoh R :=
  ROCoh.of_sat (SepProp.Satisfies.mono he hm)

end ConLecheX86.Prove.F11.Drv
