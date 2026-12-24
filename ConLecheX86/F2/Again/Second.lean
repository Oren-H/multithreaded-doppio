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

def Has (g : Heap) (P : SepProp) : Prop := P.holds g

def ByKind (Reg : BitVec 64 → HeapCell → Prop) : Prop :=
  (∀ x b b', Reg x (.rw b) → Reg x (.rw b')) ∧ ∀ x b b', Reg x (.ro b) → Reg x (.ro b')

theorem reg_loose {Reg : BitVec 64 → HeapCell → Prop} (hK : ByKind Reg) {W : Nat → Prop} {g l : Heap} (hc : ∀ a, CellLoose (W a.toNat) (g.phys a) (l.phys a))
    (hr : ∀ x c, g.phys x = some c → Reg x c) : ∀ x c, l.phys x = some c → Reg x c := by
  intro x c hx
  have k := hc x
  rw [hx] at k
  cases hg : g.phys x with
  | none => rw [hg] at k; cases c <;> exact k.elim
  | some d =>
    rw [hg] at k
    have h := hr x d hg
    cases d <;> cases c
    · exact hK.1 _ _ _ h
    · exact k.elim
    · exact k.elim
    · exact hK.2 _ _ _ h

theorem sat_again_in {Reg : BitVec 64 → HeapCell → Prop} (hK : ByKind Reg) {W : Nat → Prop} {D : BitVec 64 → Prop} {m0 m1 : DataMem} {A0 A1 L0 L1 B Fr G : SepProp} {g0 : Heap}
    (hk : ConLecheX86.Check.V2.DomKeep.SameKeys m0 m1) (ho : SameOut W m0 m1) (hg0 : (A0 ∗ L0 ∗ B).holds g0) (hr : ∀ x c, g0.phys x = some c → Reg x c)
    (h0 : m0 ⊨ exactly g0 ∗ Fr) (h1 : m1 ⊨ A1 ∗ G) (hA0 : Owns A0 D) (hA1 : Owns A1 D) (hL : Loose W L0 ⊢ L1) (hB : Supp (fun x _ => ¬ W x.toNat) B) :
    ∃ g1 : Heap, (A1 ∗ L1 ∗ B).holds g1 ∧ (∀ x c, g1.phys x = some c → Reg x c) ∧ m1 ⊨ exactly g1 ∗ Loose W Fr := by
  have h2 : m1 ⊨ Loose W (exactly g0 ∗ Fr) := by
    have h3 : m1 ⊨ Loose W (exactly g0 ∗ Fr) ∗ emp :=
      sat_loose (hF := Heap.empty) hk ho (fun a c hc => nomatch hc) (show m0 ⊨ (exactly g0 ∗ Fr) ∗ emp from by rw [sepConj_emp]; exact h0)
    rwa [sepConj_emp] at h3
  obtain ⟨_, ⟨l, f, hd, rfl, ⟨g, hgg, hlm, hlc⟩, hf⟩, hm⟩ := Satisfies.mono loose_sepConj h2
  obtain rfl : g = g0 := hgg
  have hlr := reg_loose hK hlc hr
  have hl : (Loose W A0 ∗ (L1 ∗ B)).holds l :=
    entails_trans loose_sepConj (sepConj_mono_right (entails_trans loose_sepConj (sepConj_mono hL (loose_out_supp hB)))) _ ⟨g, hg0, hlm, hlc⟩
  obtain ⟨la, lb, hd2, rfl, hla, hlb⟩ := hl
  have h4 : m1 ⊨ Loose W A0 ∗ (exactly lb ∗ exactly f) := by
    rw [← sepConj_assoc]
    exact ⟨_, ⟨la.union lb, f, hd, rfl, ⟨la, lb, hd2, rfl, hla, rfl⟩, rfl⟩, hm⟩
  have h5 := sat_swap (owns_loose hA0) hA1 h4 h1
  rw [← sepConj_assoc] at h5
  obtain ⟨_, ⟨_, f', hd3, rfl, ⟨a', lb', hd4, rfl, ha', hlb'⟩, hf'⟩, hm5⟩ := h5
  obtain rfl : lb' = lb := hlb'
  obtain rfl : f' = f := hf'
  obtain ⟨o1, o2, -⟩ := hA1 a' ha'
  obtain ⟨q1, q2, -⟩ := owns_loose hA0 la hla
  refine ⟨a'.union lb', ⟨a', lb', hd4, rfl, ha', hlb⟩, fun x c hx => ?_, ⟨_, ⟨a'.union lb', f', hd3, rfl, rfl, hf⟩, hm5⟩⟩
  have hx' : (a'.phys x).or (lb'.phys x) = some c := hx
  by_cases hn : a'.phys x = none
  · rw [hn, Option.none_or] at hx'
    have hl0 : la.phys x = none := Decidable.byContradiction fun e => (o1 x).mp ((q1 x).mpr e) hn
    exact hlr x c (by show (la.phys x).or (lb'.phys x) = _; rw [hl0, Option.none_or]; exact hx')
  · obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.mp hn
    rw [hc', Option.some_or] at hx'
    obtain rfl : c' = c := Option.some.inj hx'
    obtain ⟨d, hd'⟩ := Option.ne_none_iff_exists'.mp ((q1 x).mp ((o1 x).mpr hn))
    have hR := hlr x d (by show (la.phys x).or (lb'.phys x) = _; rw [hd', Option.some_or])
    cases c' with
    | ro b => exact absurd hc' (o2 x b)
    | rw b =>
      cases d with
      | ro b' => exact absurd hd' (q2 x b')
      | rw b' => exact hK.1 _ _ _ hR

end ConLecheX86.F2.Again
