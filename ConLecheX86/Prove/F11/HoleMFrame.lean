import ConLecheX86.Prove.F11.HoleMHeap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rfv

/-- `(x &&& -16)` rounds down to a multiple of 16. -/
theorem and_m16 (x c : BitVec 64) (hc : c = BitVec.allOnes 64 <<< 4) : (x &&& c).toNat = x.toNat / 16 * 16 := by
  subst hc
  rw [← BitVec.shiftLeft_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

variable [XHost]

/-- An opened memory: an existential with a pure fact, read off every memory of `P`. -/
theorem wpS_byMem2 {α β : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h1 : ∀ m, m ⊨ P → ∃ a b, φ a b ∧ m ⊨ C a b) (h2 : ∀ a b, φ a b → wpS p Q E s (Satisfies (C a b))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨a, b, hab, hc⟩ := h1 m hm
  exact h2 a b hab m hc

/-- A hole record opened at once: its words, its arguments' cells, one pure fact. -/
theorem holeRO_eq (H : BitVec 64) (hl : NestHole) :
    HoleRO H hl = ∃∗ hw : List (BitVec 64), ∃∗ vs : List (BitVec 32),
      ⌜(hw.length = 4 ∧ (lo32 hw 0).toNat = hl.key.cname ∧ (hi32 hw 0).toNat = hl.key.lvls ∧
          (hw.getD 2 0#64).toNat = hl.key.ds.length ∧ RdOK H 32) ∧
        (vs.map BitVec.toNat = hl.key.ds ∧ RdOK (hw.getD 1 0#64) (4 * vs.length))⌝ ∗
      ((H ↦₆₄ᵣ* hw) ∗ ((hw.getD 1 0#64) ↦₃₂ᵣ* vs)) := by
  ext h
  simp only [HoleRO, HsRO]
  constructor
  · rintro ⟨hw, hh⟩
    have hh' : (⌜_⌝ ∗ ((H ↦₆₄ᵣ* hw) ∗ ∃∗ vs : List (BitVec 32), ⌜_⌝ ∗ ((hw.getD 1 0#64) ↦₃₂ᵣ* vs))).holds h := hh
    rw [pure_sepConj] at hh'
    obtain ⟨hφ, h1, h2, hd, rfl, hp, ⟨vs, hq⟩⟩ := hh'
    have hq' : (⌜_⌝ ∗ ((hw.getD 1 0#64) ↦₃₂ᵣ* vs)).holds h2 := hq
    rw [pure_sepConj] at hq'
    refine ⟨hw, vs, ?_⟩
    show (⌜_⌝ ∗ _).holds _
    rw [pure_sepConj]
    exact ⟨⟨hφ, hq'.1⟩, h1, h2, hd, rfl, hp, hq'.2⟩
  · rintro ⟨hw, vs, hh⟩
    have hh' : (⌜_⌝ ∗ ((H ↦₆₄ᵣ* hw) ∗ ((hw.getD 1 0#64) ↦₃₂ᵣ* vs))).holds h := hh
    rw [pure_sepConj] at hh'
    obtain ⟨⟨hφ1, hφ2⟩, h1, h2, hd, rfl, hp, hq⟩ := hh'
    refine ⟨hw, ?_⟩
    show (⌜_⌝ ∗ _).holds _
    rw [pure_sepConj]
    refine ⟨hφ1, h1, h2, hd, rfl, hp, vs, ?_⟩
    show (⌜_⌝ ∗ _).holds _
    rw [pure_sepConj]
    exact ⟨hφ2, hq⟩

end ConLecheX86.Prove.F11.Rfv.HoleM
