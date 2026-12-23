import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Top

open ConLecheX86.Prove.Cap16.Top (mapCv)
open ConLecheX86.F2.Flush.Promote

variable [XHost]

theorem cur_axiom {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k : Nat} {c : CInfoH}
    (hc : x.fe.base.consts[k]? = some c) (ho : x.e.off[k]? = some gh.i)
    (hk : ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 2 ∧ ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 3 ∧
      ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 4 ∧ ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 5 ∧
      ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 6) :
    ∃ v, c = .axiomInfo v := by
  have hV : gh.V.consts[k]? = some (mapCv gh.rho c) := by
    rw [hinv.view_cur k gh.i ho rfl, hc]; rfl
  have ho' : gh.e.off[k]? = some gh.i := by rw [hinv.off]; exact ho
  obtain ⟨-, -, -, -, hK⟩ := hinv.rep.crec k (mapCv gh.rho c) gh.i hV ho'
  obtain ⟨h2, h3, h4, h5, h6⟩ := hk
  unfold ConLecheX86.Prove.Env.kindOf at h2 h3 h4 h5 h6
  cases c with
  | axiomInfo v => exact ⟨v, rfl⟩
  | defnInfo v y hh =>
    simp only [mapCv, ConLecheX86.Prove.Env.KindAt] at hK
    exact absurd hK.1 h2
  | thmInfo v =>
    simp only [mapCv, ConLecheX86.Prove.Env.KindAt] at hK
    exact absurd hK h3
  | indInfo v caps =>
    simp only [mapCv, ConLecheX86.Prove.Env.KindAt] at hK
    exact absurd hK.1 h4
  | ctorInfo v np nf T =>
    simp only [mapCv, ConLecheX86.Prove.Env.KindAt] at hK
    exact absurd hK.1 h5
  | recInfo v mI rP isK rs =>
    simp only [mapCv, ConLecheX86.Prove.Env.KindAt] at hK
    exact absurd hK.1 h6

/-- **An axiom's kind byte in the ENTRY words is 1** (the entry's `EnvRep.crec`). -/
theorem entry_kind {V : Tables2} {x : PromoArgs2 V} (hb : EnvAtBoundary2 x) {k o : Nat} {v : CValH}
    (hc : x.fe.base.consts[k]? = some (.axiomInfo v)) (ho : x.e.off[k]? = some o) :
    ConLecheX86.Prove.Env.kindOf x.e.ews o = 1 := by
  obtain ⟨-, -, -, -, hK⟩ := hb.rep.crec k (.axiomInfo v) o hc ho
  exact hK

theorem axiom_done {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtArm x gh)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    (hk : ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 2 ∧ ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 3 ∧
      ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 4 ∧ ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 5 ∧
      ConLecheX86.Prove.Env.kindOf gh.e.ews gh.i ≠ 6) :
    AtDone x gh :=
  { hinv with
    renamed_cur := fun k c' o hc' ho' he h hh => by
      subst he
      obtain ⟨v, rfl⟩ := cur_axiom hinv hc' ho' hk
      exact hinv.renamed_cur k (.axiomInfo v) gh.i hc' ho' rfl h hh
    view_cur := fun k o ho' he => by
      subst he
      rw [hinv.view_cur k gh.i ho' rfl]
      cases hc' : x.fe.base.consts[k]? with
      | none => rfl
      | some c' =>
        obtain ⟨v, rfl⟩ := cur_axiom hinv hc' ho' hk
        rfl
    tab_cur := fun k c' o hc' ho' he h4 h5 => by
      subst he
      obtain ⟨v, rfl⟩ := cur_axiom hinv hc' ho' hk
      exact absurd ((entry_kind hb hc' ho').symm.trans h4) (by decide)
    tab_ren := fun k c' o hc' ho' hor h4 h5 u hu => by
      rcases hor with hlt | ⟨he, -⟩
      · exact hinv.tab_ren k c' o hc' ho' (Or.inl hlt) h4 h5 u hu
      · subst he
        obtain ⟨v, rfl⟩ := cur_axiom hinv hc' ho' hk
        exact absurd ((entry_kind hb hc' ho').symm.trans h4) (by decide) }

end ConLecheX86.F2.Prove.Cap16.Top
