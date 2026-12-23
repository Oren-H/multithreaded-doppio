import ConLecheX86.Prove.F11.G4.P6RO
import ConLecheX86.Prove.F11.G4.Part144.MtCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)

namespace ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.MinorTy

variable [XHost]

/-- **Opening an `∃∗` of the memory assertion of a `wpS` goal**: prove the fragment for every witness. -/
theorem wpS_sepExists {α : Sort _} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {F : α → SepProp}
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (F x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, F x)) :=
  fun _ ⟨hp, ⟨x, hx⟩, hk⟩ => h x _ ⟨hp, hx, hk⟩

/-- **A pure factor of the memory assertion of a `wpS` goal, as a hypothesis.** -/
theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp}
    (h : φ → wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P))) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  refine h ?_ m hm
  obtain ⟨hp, hh, -⟩ := hm
  rw [pure_sepConj] at hh
  exact hh.1

omit [XHost] in
/-- **A read-only 64-bit cell is its two read-only 32-bit halves** (`Words.pointsTo64_halves` is the owned
form; a `movl 4(%r), %eax` on a lent record needs this one). -/
theorem pointsTo64RO_halves (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ v.extractLsb' 32 32)) := by
  rw [pointsTo64RO_eq, pointsTo32RO_eq, pointsTo32RO_eq]
  have e := pointsToBytesRO_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

end ConLecheX86.Prove.F11.G4.Part144
