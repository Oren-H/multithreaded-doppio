import ConLecheX86.FlushCone.Cap16.PromoteRecRho
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false

open ConLecheX86.Model
open ConLecheX86.Cap16 (denoteAgree)

namespace ConLecheX86.F2.Prove.Cap16.RecRho
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecRho

open ConLecheX86.Prove.Cap16
open_if_ns ConLecheX86.F2.Prove.Cap16

/-! ## The renaming after a run -/

/-! ## What a run does to the store -/

section Run

variable [XHost] {sb : Nat} {src : Store}

theorem promotedW_ext {st st1 : Store} {h h' : Handle} (hp : PromotedW src st st1 sb h h') : st.Ext st1 := by
  by_cases hlt : h < sb
  · rw [(hp.1 hlt).2]; exact Store.Ext.refl _
  · exact (hp.2 (Nat.le_of_not_lt hlt)).ext

theorem promotedW_wf {st st1 : Store} {h h' : Handle} (hwf : st.WF2) (hp : PromotedW src st st1 sb h h') :
    st1.WF2 := by
  by_cases hlt : h < sb
  · rw [(hp.1 hlt).2]; exact hwf
  · exact (hp.2 (Nat.le_of_not_lt hlt)).wf

theorem promotedW_keeps {st st1 : Store} {h h' : Handle} (hp : PromotedW src st st1 sb h h') :
    KeepsBelow st st1 sb := by
  by_cases hlt : h < sb
  · rw [(hp.1 hlt).2]; exact fun _ _ _ => rfl
  · exact (hp.2 (Nat.le_of_not_lt hlt)).keeps

/-- **The store only grows** over a run. -/
theorem PromotedList.ext' {st st' : Store} {hs hs' : List Handle} (hl : PromotedList sb src st st' hs hs') :
    st.Ext st' := by
  induction hl with
  | nil => exact Store.Ext.refl _
  | cons hw _ ih => exact (promotedW_ext hw).trans ih

/-- **The store stays well formed** over a run. -/
theorem PromotedList.wf' {st st' : Store} {hs hs' : List Handle} (hl : PromotedList sb src st st' hs hs') :
    st.WF2 → st'.WF2 := by
  induction hl with
  | nil => exact id
  | cons hw _ ih => exact fun hwf => ih (promotedW_wf hwf hw)

/-- **The persistent part is kept** over a run. -/
theorem PromotedList.keeps' {st st' : Store} {hs hs' : List Handle} (hl : PromotedList sb src st st' hs hs') :
    KeepsBelow st st' sb := by
  induction hl with
  | nil => exact fun _ _ _ => rfl
  | cons hw _ ih =>
    intro k hk1 hk2
    rw [ih k hk1 (Nat.lt_of_lt_of_le hk2 (promotedW_ext hw).top), promotedW_keeps hw k hk1 hk2]

theorem PromotedList.pairs (hwf0 : src.WF2) {st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') :
    st.WF2 → (∀ u ∈ hs, sb ≤ u → (src.node? u).isSome) →
      ∀ q ∈ hs.zip hs', (sb ≤ q.1 → q.2 < st'.top ∧ denoteAgree src st' q.1 q.2) ∧ (q.1 < sb → q.2 = q.1) := by
  induction hl with
  | nil => intro _ _ q hq; simp at hq
  | @cons st st1 st2 h h' hs hs' hw hr ih =>
    intro hwf hlive q hq
    have hwf1 := promotedW_wf hwf hw
    rcases List.mem_cons.mp hq with e | hq'
    · subst e
      refine ⟨fun hge => ?_, fun hlt => (hw.1 hlt).1⟩
      have hp := hw.2 hge
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlive h List.mem_cons_self hge)
      have hx := PromotedList.ext' hr
      exact ⟨Nat.lt_of_lt_of_le hp.live hx.top, TopValue.agree_ext hwf0.toWF hv hp.wf.toWF hx hp.agree⟩
    · exact ih hwf1 (fun u hu => hlive u (List.mem_cons_of_mem _ hu)) q hq'

/-- **The words the callee wrote are the renaming of the words it read.** A word that occurs twice was
promoted twice, and the two results are one handle (`agree_canon`). -/
theorem PromotedList.map_rhoList (hwf0 : src.WF2) {st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') (hwf : st.WF2)
    (hlive : ∀ u ∈ hs, sb ≤ u → (src.node? u).isSome) (rho : Handle → Handle) :
    hs.map (rhoList rho hs hs') = hs' := by
  have hlen := hl.length_eq
  have hp := PromotedList.pairs hwf0 hl hwf hlive
  have hwf' := PromotedList.wf' hl hwf
  have key : ∀ q ∈ hs.zip hs', rhoList rho hs hs' q.1 = q.2 := by
    intro q hq
    have hq1 : q.1 ∈ hs := (List.of_mem_zip (a := q.1) (b := q.2) hq).1
    have hm := rhoList_mem rho hs hs' q.1 hlen hq1
    obtain ⟨a1, a2⟩ := hp _ hm
    obtain ⟨b1, b2⟩ := hp q hq
    by_cases hlt : q.1 < sb
    · exact (a2 hlt).trans (b2 hlt).symm
    · have hge := Nat.le_of_not_lt hlt
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlive q.1 hq1 hge)
      exact TopCanon74.agree_canon hwf0.toWF hv hwf'.toWF (Store.Ext.refl _) (a1 hge).2 (b1 hge).2
  have e1 : (hs.zip hs').map Prod.fst = hs := List.map_fst_zip (by omega)
  have e2 : (hs.zip hs').map Prod.snd = hs' := List.map_snd_zip (by omega)
  calc hs.map (rhoList rho hs hs') = ((hs.zip hs').map Prod.fst).map (rhoList rho hs hs') := by rw [e1]
    _ = (hs.zip hs').map Prod.snd := by
        rw [List.map_map]; exact List.map_congr_left (fun q hq => key q hq)
    _ = hs' := e2

/-- **A handle the old renaming already spoke of keeps its image** (canonicity, as `TopValue.rho_keep` for
one word). -/
theorem PromotedList.rho_keep (hwf0 : src.WF2) {st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') (hwf : st.WF2)
    (hlive : ∀ u ∈ hs, sb ≤ u → (src.node? u).isSome) {rho : Handle → Handle} {u : Handle}
    (hu1 : sb ≤ u → denoteAgree src st u (rho u)) (hu2 : u < sb → rho u = u) :
    rhoList rho hs hs' u = rho u := by
  by_cases hm : u ∈ hs
  · have hp := PromotedList.pairs hwf0 hl hwf hlive _ (rhoList_mem rho hs hs' u hl.length_eq hm)
    by_cases hlt : u < sb
    · exact (hp.2 hlt).trans (hu2 hlt).symm
    · have hge := Nat.le_of_not_lt hlt
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlive u hm hge)
      exact (TopCanon74.agree_canon hwf0.toWF hv (PromotedList.wf' hl hwf).toWF (PromotedList.ext' hl) (hu1 hge) (hp.1 hge).2).symm
  · exact rhoList_not_mem rho hs hs' u hm

theorem PromotedList.ren_new (hwf0 : src.WF2) {st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') (hwf : st.WF2)
    (hlive : ∀ u ∈ hs, sb ≤ u → (src.node? u).isSome) (rho : Handle → Handle) {u : Handle} (hm : u ∈ hs) :
    (sb ≤ u → rhoList rho hs hs' u < st'.top ∧ denoteAgree src st' u (rhoList rho hs hs' u)) ∧
      (u < sb → rhoList rho hs hs' u = u) :=
  PromotedList.pairs hwf0 hl hwf hlive _ (rhoList_mem rho hs hs' u hl.length_eq hm)

end Run

/-! ## A run that is two runs -/

end ConLecheX86.F2.Prove.Cap16.RecRho
