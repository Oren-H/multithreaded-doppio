import ConLecheX86.Prove.F11.G4.P1Spec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4.P1

open ConLecheX86.Prove.F11

theorem sat_sepExists {α : Sort _} {P : α → SepProp} {m : Mem 64} : (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x :=
  ⟨fun ⟨h, ⟨x, hx⟩, hk⟩ => ⟨x, h, hx, hk⟩, fun ⟨x, h, hx, hk⟩ => ⟨h, ⟨x, hx⟩, hk⟩⟩

theorem sat_pure_sepConj {φ : Prop} {P : SepProp} {m : Mem 64} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ m ⊨ P := by
  rw [pure_sepConj]
  exact ⟨fun ⟨h, ⟨hφ, hp⟩, hk⟩ => ⟨hφ, h, hp, hk⟩, fun ⟨hφ, h, hp, hk⟩ => ⟨h, ⟨hφ, hp⟩, hk⟩⟩

/-- The u32 list of the handles `hs` (each below `2^32`). -/
abbrev u32l (hs : List Handle) : List (BitVec 32) := hs.map (BitVec.ofNat 32)

theorem map_toNat_eq {vs : List (BitVec 32)} {hs : List Handle} (h : vs.map BitVec.toNat = hs) :
    vs = u32l hs ∧ ∀ x ∈ hs, x < 2 ^ 32 := by
  subst h
  refine ⟨?_, ?_⟩
  · simp only [u32l, List.map_map]
    conv => lhs; rw [← List.map_id vs]
    apply List.map_congr_left
    intro v _; simp
  · intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact v.isLt

theorem u32l_toNat {hs : List Handle} (h : ∀ x ∈ hs, x < 2 ^ 32) : (u32l hs).map BitVec.toNat = hs := by
  simp only [u32l, List.map_map]
  conv => rhs; rw [← List.map_id hs]
  apply List.map_congr_left
  intro x hx
  simp [Nat.mod_eq_of_lt (h x hx)]

/-- **`HsRO` without its existential**: the cells of the handles, each below `2^32`, readable. -/
theorem hsRO_eq [XHost] (L : BitVec 64) (hs : List Handle) :
    HsRO L hs = ⌜(∀ x ∈ hs, x < 2 ^ 32) ∧ RdOK L (4 * hs.length)⌝ ∗ (L ↦₃₂ᵣ* u32l hs) := by
  ext h
  unfold HsRO
  rw [holds_sepExists_iff, pure_sepConj]
  constructor
  · rintro ⟨vs, hv⟩
    rw [pure_sepConj] at hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    obtain ⟨e, hlt⟩ := map_toNat_eq h1
    subst e
    refine ⟨⟨hlt, ?_⟩, h3⟩
    simpa [u32l] using h2
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨u32l hs, ?_⟩
    rw [pure_sepConj]
    exact ⟨⟨u32l_toNat h1, by simpa [u32l] using h2⟩, h3⟩

/-- **`HsOut` without its existential.** -/
theorem hsOut_eq [XHost] (L : BitVec 64) (hs : List Handle) :
    HsOut L hs = ⌜(∀ x ∈ hs, x < 2 ^ 32) ∧ RdOK L (4 * hs.length)⌝ ∗ X86WP.Heap.pointsToWords32 L (u32l hs) := by
  ext h
  unfold HsOut
  rw [holds_sepExists_iff, pure_sepConj]
  constructor
  · rintro ⟨vs, hv⟩
    rw [pure_sepConj] at hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    obtain ⟨e, hlt⟩ := map_toNat_eq h1
    subst e
    refine ⟨⟨hlt, ?_⟩, h3⟩
    simpa [u32l] using h2
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨u32l hs, ?_⟩
    rw [pure_sepConj]
    exact ⟨⟨u32l_toNat h1, by simpa [u32l] using h2⟩, h3⟩

end ConLecheX86.Prove.F11.G4.P1
