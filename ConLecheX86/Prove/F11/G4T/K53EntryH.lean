import ConLecheX86.Prove.F11.G4T.K53

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

set_option linter.unusedSimpArgs false

namespace ConLecheX86.Prove.F11.G4T.K53

section EntryH

variable [XHost]

/-! ## Helpers -/

omit [XHost] in
/-- Live handles survive the trip through u32 cells. -/
theorem e_cells32_map {st : Store} (hwf : st.WF) {hs : List Handle} (h : ∀ a ∈ hs, LiveE st a) :
    (G0.cells32 hs).map BitVec.toNat = hs := by
  simp only [G0.cells32, List.map_map]
  conv => rhs; rw [← List.map_id hs]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt ((h a ha).lt32 hwf)

omit [XHost] in
/-- Two lists of live handles with the same u32 cells are equal. -/
theorem e_cells32_inj {st1 st2 : Store} (h1 : st1.WF) (h2 : st2.WF) {a b : List Handle}
    (ha : ∀ h ∈ a, LiveE st1 h) (hb : ∀ h ∈ b, LiveE st2 h) (h : G0.cells32 a = G0.cells32 b) : a = b := by
  rw [← e_cells32_map h1 ha, ← e_cells32_map h2 hb, h]

theorem e_lps {e : Int64} (h : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 e) :
    (lendC ConLecheX86.Prove.F9.LpsEq.lpsEqC
      (fun (y : ConLecheX86.Prove.F9.LpsEq.Args) _ =>
        X86WP.Heap.pointsToWords32 y.pa y.as ∗ X86WP.Heap.pointsToWords32 y.pb y.bs) (fun _ _ => emp)
      (fun _ _ _ => emp)).Meets 0 e :=
  meets_lend h _ (fun (y : ConLecheX86.Prove.F9.LpsEq.Args) _ =>
      pointsToWords32RO y.pa y.as ∗ pointsToWords32RO y.pb y.bs) _ _
    (fun _ _ => Lends.sepConj (lends_words32 _ _) (lends_words32 _ _))
    (fun _ _ => by rw [sepConj_emp]; exact SepProp.entails_refl _)
    (fun _ _ _ => by rw [emp_sepConj]; exact entails_anyHeap _) (fun _ _ _ => SepProp.NoRO.emp)

/-- A pure fact of the memory assertion, taken out. -/
theorem e_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem e_sat_conv {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) := fun m hm => h m (SepProp.Satisfies.mono he hm)

/-- Three W_IB lists one after the other (each with its pad) are the bytes from the first to the end of the
third. -/
theorem e_join3 {a b c d : BitVec 64} {u v w : List (BitVec 32)} {n1 n2 : Nat} (hv : v.length = n1)
    (hw : w.length = n2) (hb : b.toNat = a.toNat + round8 (4 * u.length))
    (hc : c.toNat = b.toNat + round8 (4 * n1)) (hd : d.toNat = c.toNat + round8 (4 * n2)) :
    (IbList a u ∗ memRegion (a + BitVec.ofNat 64 (4 * u.length)) (round8 (4 * u.length) - 4 * u.length)) ∗
    (IbList b v ∗ memRegion (b + BitVec.ofNat 64 (4 * n1)) (round8 (4 * n1) - 4 * n1)) ∗
    (IbList c w ∗ memRegion (c + BitVec.ofNat 64 (4 * n2)) (round8 (4 * n2) - 4 * n2)) ⊢
      memRegion a (d.toNat - a.toNat) := by
  subst hv hw
  have hdl := d.isLt
  have eb : nx a u.length = b := BitVec.eq_of_toNat_eq (by rw [nx_toNat (by omega)]; omega)
  have ec : nx b v.length = c := BitVec.eq_of_toNat_eq (by rw [nx_toNat (by omega)]; omega)
  have ed : nx c w.length = d := BitVec.eq_of_toNat_eq (by rw [nx_toNat (by omega)]; omega)
  have j1 := lst_join a a u (Nat.le_refl _) (by omega)
  rw [Nat.sub_self, memRegion_zero, emp_sepConj, eb] at j1
  have j2 := lst_join a b v (by omega) (by omega)
  rw [ec] at j2
  have j3 := lst_join a c w (by omega) (by omega)
  rw [ed] at j3
  show Lst a u ∗ Lst b v ∗ Lst c w ⊢ _
  refine SepProp.entails_trans (sepConj_mono_left j1) ?_
  rw [← sepConj_assoc]
  refine SepProp.entails_trans (sepConj_mono_left j2) ?_
  exact j3

end EntryH

end ConLecheX86.Prove.F11.G4T.K53
