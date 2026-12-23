import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Prove.F11.G4.Part190.Mt190Exits
import ConLecheX86.Prove.F11.G4.Part190.Mt190Pre
import ConLecheX86.Prove.M4b.TargetPiDomsLength
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-- An existential of the memory assertion, opened (the assertion first brought to `∃∗ x, X x`). -/
theorem wpS_sat_ex_mtE {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

/-- A pure fact of the memory assertion, taken out (the assertion first brought to `⌜φ⌝ ∗ P'`). -/
theorem wpS_sat_pure_mtE {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- **A pure fact READ OFF the assertion, which stays as it is.** `wpS_sat_pure_mtE` replaces the assertion by
the remainder, so a fact under an `if` would split the rest of the region in two; this one keeps the assertion
and lets the `if` be taken apart inside the proof of `he`. -/
theorem wpS_pure_of_mtE {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (he : ∀ m, SepProp.Satisfies P m → φ)
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  exact h (he m hm) m hm

/-- A pure fact out of the memory. -/
theorem sat_pure_mtE {φ : Prop} {P Q : SepProp} {m : Mem 64} (he : P ⊢ ⌜φ⌝ ∗ Q) (hm : m ⊨ P) :
    φ ∧ m ⊨ Q := by
  obtain ⟨h, hP, hk⟩ := Satisfies.mono he hm
  rw [pure_sepConj] at hP
  exact ⟨hP.1, h, hP.2, hk⟩

/-- A give-up's memory: everything but the caller's own frame absorbed. -/
theorem end_any_mtE {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

end ConLecheX86.Prove.F11.G4.Part144.MinorTy
