import ConLecheX86.Prove.F5c.ILPGoFacts
import ConLecheX86.Prove.Store.AccGrow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c.ILPGo.App

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

/-! ## The memory at an arm's cut, in the arm's own registers -/

variable [XHost]

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- Opening an existential of a callee's post. -/
theorem wpS_open {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (SepProp.Satisfies (A ∗ (P a ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ ((∃∗ a, P a) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists A] at hp
  obtain ⟨a, hp⟩ := hp
  exact h a m ⟨hh, hp, hk⟩

/-- Taking the fact of a callee's post. -/
theorem wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A C F : SepProp}
    (h : φ → wpS p Q E s (SepProp.Satisfies (A ∗ (C ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

end ConLecheX86.Prove.F5c.ILPGo.App

namespace ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo.App

variable [XHost]

end ConLecheX86.Prove.F5c.ILPGo
