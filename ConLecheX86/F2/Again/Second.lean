import ConLecheX86.Isa.Loose
import ConLecheX86.F2.Walk.Support

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Isa.Loose ConLecheX86.Isa.OutKeep
open ConLecheX86.F2.Walk.Support (Supp)

namespace ConLecheX86.F2.Again

theorem loose_out_supp {W : Nat → Prop} {P : SepProp} (h : Supp (fun x _ => ¬ W x.toNat) P) : Loose W P ⊢ P :=
  loose_out fun g hg a ha => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ha
    exact (h g hg).1 a c hc

/-- **The start once more.** What stood beside the start is there with other bytes in `W`. -/
theorem sat_again {W : Nat → Prop} {D : BitVec 64 → Prop} {m0 m1 : DataMem} {A0 A1 L0 L1 B Fr G : SepProp} (hk : ConLecheX86.Check.V2.DomKeep.SameKeys m0 m1) (ho : SameOut W m0 m1)
    (h0 : m0 ⊨ (A0 ∗ L0 ∗ B) ∗ Fr) (h1 : m1 ⊨ A1 ∗ G) (hA0 : Owns A0 D) (hA1 : Owns A1 D) (hL : Loose W L0 ⊢ L1) (hB : Supp (fun x _ => ¬ W x.toNat) B) :
    m1 ⊨ (A1 ∗ L1 ∗ B) ∗ Loose W Fr := by
  have h2 : m1 ⊨ Loose W ((A0 ∗ L0 ∗ B) ∗ Fr) := by
    have h3 : m1 ⊨ Loose W ((A0 ∗ L0 ∗ B) ∗ Fr) ∗ emp :=
      sat_loose (hF := Heap.empty) hk ho (fun a c hc => nomatch hc) (show m0 ⊨ ((A0 ∗ L0 ∗ B) ∗ Fr) ∗ emp from by rw [sepConj_emp]; exact h0)
    rwa [sepConj_emp] at h3
  have h3 : m1 ⊨ Loose W A0 ∗ (L1 ∗ B ∗ Loose W Fr) := by
    refine Satisfies.mono ?_ h2
    refine entails_trans loose_sepConj (entails_trans (sepConj_mono_left (entails_trans loose_sepConj (sepConj_mono_right loose_sepConj))) ?_)
    refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono hL (loose_out_supp hB)))) (Entails.of_eq ?_)
    ac_rfl
  have h4 := sat_swap (owns_loose hA0) hA1 h3 h1
  exact Satisfies.mono (Entails.of_eq (by ac_rfl)) h4

end ConLecheX86.F2.Again
