import ConLecheX86.Prove.F7.FormerNeverZero

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.FnzFrame (ret_mem40)

namespace ConLecheX86.Prove.F7.FormerNeverZero

section Ret

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Ret

section Areas

/-- A block of words with a first word owns a read-write cell at its base address. -/
theorem head_rw {a w : BitVec 64} {l : List (BitVec 64)} {h : X86WP.Heap.Heap}
    (p : (a ↦₆₄* (w :: l)).holds h) : ∃ b, h.phys a = some (.rw b) := by
  obtain ⟨h1, h2, -, rfl, p1, -⟩ := p
  obtain ⟨g1, g2, -, rfl, q1, -⟩ := p1
  have e1 : g1 = X86WP.Heap.Heap.singleton (a + 0#64) (w.extractLsb' 0 8) := q1
  refine ⟨w.extractLsb' 0 8, ?_⟩
  rw [e1]
  simp [X86WP.Heap.Heap.union, X86WP.Heap.Heap.singleton]

/-- **Two blocks side by side are two blocks**: if a satisfied assertion entails two word blocks, each with at
least one word, standing side by side, their base addresses differ. -/
theorem blocks_ne {a b w1 w2 : BitVec 64} {l1 l2 : List (BitVec 64)} {P : SepProp} {s : MachineData}
    (hm : s.dmem ⊨ P)
    (hP : P ⊢ (a ↦₆₄* (w1 :: l1)) ∗ (b ↦₆₄* (w2 :: l2)) ∗ SepProp.anyHeap) : a ≠ b := by
  obtain ⟨h, hh, -⟩ := SepProp.Satisfies.mono hP hm
  obtain ⟨hA, hB, hdAB, -, pA, pB⟩ := hh
  obtain ⟨hC, hD, -, rfl, pC, -⟩ := pB
  rintro rfl
  obtain ⟨u, hu⟩ := head_rw pA
  obtain ⟨v, hv⟩ := head_rw pC
  have hcd := hdAB.1 a
  rw [hu, show (hC.union hD).phys a = some (.rw v) from by
    simp [X86WP.Heap.Heap.union, hv]] at hcd
  rcases hcd with h0 | h0 | ⟨c, hc1, hc2⟩ <;> simp_all

theorem rb_ne_eb {S : BitVec 64} {e : EnvImg} {P F : SepProp} {s : MachineData}
    (hm : s.dmem ⊨ P) (hP : P ⊢ EnvCells S e ∗ F)
    (hew : 0 < e.ews.length) (hrw : 0 < e.rws.length) : e.rb ≠ e.eb := by
  replace hP : P ⊢ EnvCells S e ∗ SepProp.anyHeap :=
    SepProp.entails_trans hP (SepProp.sepConj_mono_right (SepProp.entails_anyHeap F))
  obtain ⟨w1, l1, hews⟩ : ∃ w l, e.ews = w :: l := by
    cases hc : e.ews with
    | nil => rw [hc] at hew; simp at hew
    | cons w l => exact ⟨w, l, rfl⟩
  obtain ⟨w2, l2, hrws⟩ : ∃ w l, e.rws = w :: l := by
    cases hc : e.rws with
    | nil => rw [hc] at hrw; simp at hrw
    | cons w l => exact ⟨w, l, rfl⟩
  obtain ⟨G, h1⟩ : ∃ G : SepProp, EnvCells S e ∗ SepProp.anyHeap ⊢
      (e.rb ↦₆₄* (w2 :: l2)) ∗ (e.eb ↦₆₄* (w1 :: l1)) ∗ G := by
    refine ⟨?G, ?ent⟩
    case ent =>
      unfold EnvCells
      rw [hews, hrws]
      xent
  exact blocks_ne (w1 := w2) (w2 := w1) (l1 := l2) (l2 := l1) hm
    (SepProp.entails_trans hP (SepProp.entails_trans h1
      (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.entails_anyHeap G)))))

end Areas

end ConLecheX86.Prove.F7.FormerNeverZero
