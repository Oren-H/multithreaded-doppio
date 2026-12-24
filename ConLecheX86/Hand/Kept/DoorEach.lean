import ConLecheX86.Hand.Kept.DoorCells
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Kept.WkTab

def doorR (V : Tables2) : Tables2 where
  Img := V.Img
  cells S vi := doorCells S ∗ V.cells S vi
  ok := V.ok
  acc := V.acc
  noro S vi := .sepConj (doorCells_noro S) (V.noro S vi)

variable [XHost]

theorem meets_of_each {ι α : Type} {C : Contract α} {D : ι → Contract α} {d : Nat} {entry : Int64} (h : ∀ i, (D i).Meets d entry)
    (hp : ∀ x t, C.args x t → C.acc x t → (C.pre x t ⊢ ∃∗ i, (D i).pre x t)) (ha : ∀ x t i, C.args x t → (D i).args x t) (hc : ∀ x t i, C.acc x t → (D i).acc x t)
    (hq : ∀ x t s i, (D i).post x t s ⊢ C.post x t s) (hr : ∀ x t s i, (D i).res x t s → C.res x t s) (he : ∀ x t a s i, (D i).ends x t a s → C.ends x t a s) : C.Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, m1, m2, hs, hj, h1, m3, m4, hs', hj', h3, h4⟩ := hcall
  obtain ⟨i, hi⟩ : ∃ i, m4 ⊨ (D i).pre x t.noMem ∗ R := by
    have h5 := SepProp.Satisfies.mono (sepConj_mono_left (hp x t.noMem hargs hacc)) h4
    rw [sepExists_sepConj] at h5
    obtain ⟨hh, ⟨i, hi⟩, hh2⟩ := h5
    exact ⟨i, hh, hi, hh2⟩
  refine (h i).use (x := x) (R := R) (ra := ra) ⟨hal, hdf, m1, m2, hs, hj, h1, m3, m4, hs', hj', h3, hi⟩ (ha _ _ i hargs) (hc _ _ i hacc) hstk fun st ho => Eventually.done _ ?_
  rcases ho with ⟨hpc, ⟨g1, g2, g3, n1, n2, gs, gj, u1, n3, n4, gs', gj', u3, u4⟩, hk, hr'⟩ | ⟨he', hany⟩
  · exact Or.inl ⟨hpc, ⟨g1, g2, g3, n1, n2, gs, gj, u1, n3, n4, gs', gj', u3, SepProp.Satisfies.mono (sepConj_mono_left (hq _ _ _ i)) u4⟩, hk, hr _ _ _ i hr'⟩
  · exact Or.inr ⟨he _ _ _ _ i he', hany⟩

end ConLecheX86.Hand.Kept.WkTab
