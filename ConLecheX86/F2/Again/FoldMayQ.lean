import ConLecheX86.F2.Again.MayWrite

open Kraken.X64

open X86WP X86WP.Heap
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Again

/-- `x` is a byte that the list `K` names in a node of the store `st`, in the arena at `B`. -/
def MayByte (K : Node → List (Nat × Nat)) (B : BitVec 64) (st : Store) (x : BitVec 64) : Prop :=
  ∃ (h : Nat) (v : Node), st.node? h = some v ∧ ∃ r ∈ K v, ∃ j, j < r.2 ∧ x = B + BitVec.ofNat 64 (4 * h + r.1 + j)

/-- **The list names no key**: byte 1 of an expression's header, or a byte in a unit of `FoldMay`; its blocks lie in the node. -/
structure KindMay (K : Node → List (Nat × Nat)) : Prop where
  what : ∀ v, ∀ r ∈ K v, ∀ j, j < r.2 → ((∃ n : NodeE, v = .e n) ∧ r.1 + j = 1) ∨ ∀ h, FoldMay v h (h + (r.1 + j) / 4)
  within : ∀ v, ∀ r ∈ K v, r.1 + r.2 ≤ 4 * v.units

/-- **Below the reading's end the fold writes byte 1 of an expression's header and `FoldMay`'s units, nothing else**, when every byte that it may write there is one that the list names. -/
theorem mayWrite_of {B : BitVec 64} {st : Store} {W : Nat → Prop} {K : Node → List (Nat × Nat)} (hK : KindMay K) (hwf : st.WF2)
    (hW : ∀ x : BitVec 64, W x.toNat → (x - B).toNat < 4 * st.top → MayByte K B st x) : MayWrite B st W := by
  intro j hj i hi hx
  have ht : st.top ≤ 2 ^ 32 := Nat.le_trans hwf.top_le hwf.cap_le
  have ed : (B + BitVec.ofNat 64 (4 * j + i) - B).toNat = 4 * j + i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨h, v, hv, r, hr, k, hk, e⟩ := hW _ hx (by rw [ed]; omega)
  obtain ⟨ent, he, hn⟩ := node?_eq_some hv
  have h1 := (hwf.span h ent he).2
  have h2 := hK.within v r hr
  rw [hn] at h1
  have e2 : 4 * j + i = 4 * h + r.1 + k := by
    have e3 : (B + BitVec.ofNat 64 (4 * j + i) - B).toNat = (B + BitVec.ofNat 64 (4 * h + r.1 + k) - B).toNat := by rw [e]
    rw [ed, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Handle] at *; omega)] at e3
    exact e3
  rcases hK.what v r hr k hk with ⟨⟨n, rfl⟩, h3⟩ | h3
  · have : j = h := by omega
    subst this
    exact Or.inl ⟨⟨n, hv⟩, by omega⟩
  · refine Or.inr ⟨h, v, hv, ?_⟩
    have := h3 h
    rwa [show h + (r.1 + k) / 4 = j by omega] at this

end ConLecheX86.F2.Again
