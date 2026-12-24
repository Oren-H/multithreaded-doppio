import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

variable {st : Store}

theorem addNode2_resBit (st : Store) (v : Node) (g : Handle) :
    (ConLecheX86.Link.addNode2 st v).resBit g = if g = placeU st.top v then st.resOf v else st.resBit g := by
  unfold Store.resBit
  by_cases hg : g = placeU st.top v
  · subst hg
    cases hr : st.resOf v <;>
      simp [ConLecheX86.Link.addNode2, hr, Std.HashSet.contains_insert, Std.HashSet.contains_erase]
  · cases hr : st.resOf v <;>
      simp [ConLecheX86.Link.addNode2, hr, hg, Std.HashSet.contains_insert, Std.HashSet.contains_erase,
        Ne.symm hg]

/-- The arena units after a miss of `v`: the old units below `top` kept, `v`'s header unit and fields at
`placeU st.top v`. -/
theorem ArenaOK2.addNode {us us' : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {v : Node}
    (hlen : us'.length = us.length) (hold : ∀ m, m < st.top → us'.getD m 0 = us.getD m 0)
    (hw : HdrOK (hdrAt us' (placeU st.top v)) v (hdrOf st v) (st.resOf v))
    (hfvr : FvrW (hdrAt us' (placeU st.top v)) us v) (hk : st.KidsOK v)
    (hf : FieldsOK2 us' (placeU st.top v) v) :
    ArenaOK2 (ConLecheX86.Link.addNode2 st v) us' := by
  have h2 := hwf.top_two
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen, har.len]; rfl
  · rw [hold 0 (by omega)]; exact har.unit0
  · rw [hold 1 (by omega)]; exact har.unit1
  · intro h ent hent
    rw [ConLecheX86.Link.addNode2_nodes] at hent
    by_cases hh : placeU st.top v = h
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      refine ⟨?_, hf⟩
      rw [addNode2_resBit, if_pos rfl]
      exact hw
    · simp only [hh, ite_false] at hent
      have hsp := hwf.span h ent hent
      have hwd := Node.units_pos ent.node
      simp only [Handle] at hsp
      obtain ⟨hH, hF⟩ := har.node h ent hent
      refine ⟨?_, ?_⟩
      · unfold hdrAt at hH ⊢
        rw [hold h (by omega), addNode2_resBit, if_neg (Ne.symm hh)]
        exact hH
      · exact fieldsOK2_of_eq (fun m hm => hold m (by omega)) hF
  · intro h ent hent
    rw [ConLecheX86.Link.addNode2_nodes] at hent
    by_cases hh : placeU st.top v = h
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      exact FvrW.of_kidsOK hwf.toWF hk hold rfl hfvr
    · simp only [hh, ite_false] at hent
      exact har.fvr_old hwf.toWF hold hent

/-- The whole image after a miss of a node that no hot table of `StoreImg2` holds. -/
theorem StoreImgOK2.addNode_other {img img' : StoreImg2} (hok : StoreImgOK2 st img) {v : Node}
    (hk : st.KidsOK v) (hidx : st.index[v]? = none) (hfits : v.fits = true)
    (hroom : placeU st.top v + v.units ≤ st.cap)
    (harena : ArenaOK2 (ConLecheX86.Link.addNode2 st v) img'.us)
    (htop : img'.top = placeU st.top v + v.units)
    (hlim : img'.limit = img.limit)
    (happ : keyApp v = none) (hlam : keyLam v = none) (hpi : keyPi v = none)
    (htapp : img'.tapp = img.tapp) (htlam : img'.tlam = img.tlam) (htpi : img'.tpi = img.tpi)
    (hlen : img'.us.length = img.us.length) (hag : ∀ j, j < st.top → img'.us.getD j 0 = img.us.getD j 0)
    (hpad : st.top < placeU st.top v → img'.us.getD st.top 0 = 0)
    (hkeep : img'.fl = img.fl ∧ img'.old = img.old := by exact ⟨rfl, rfl⟩) :
    StoreImgOK2 (ConLecheX86.Link.addNode2 st v) img' := by
  have hwf := hok.wf
  have hX := ConLecheX86.Link.addNode2_ext hwf v
  have hold : ∀ h w, st.node? h = some w → (ConLecheX86.Link.addNode2 st v).node? h = some w :=
    fun _ _ hw => hX.node? hw
  have hnew : ∀ (kf : Node → Option (BitVec 64)), kf v = none →
      ∀ h w, (ConLecheX86.Link.addNode2 st v).node? h = some w → st.node? h = some w ∨ kf w = none := by
    intro kf hkf h w hw
    rw [ConLecheX86.Link.addNode2_node?] at hw
    split at hw
    · obtain rfl := Option.some.inj hw
      exact Or.inr hkf
    · exact Or.inl hw
  refine ⟨ConLecheX86.Link.addNode2_WF2 hok.wf2 hk hidx hfits hroom, harena, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htop]; rfl
  · rw [hlim]; exact hok.limit
  · rw [htapp]; exact hok.tapp.add_other hold (hnew _ happ)
  · rw [htlam]; exact hok.tlam.add_other hold (hnew keyLam hlam)
  · rw [htpi]; exact hok.tpi.add_other hold (hnew keyPi hpi)
  · exact BehindOK.add hok.wf2 hok.behind (fun g => by
      rw [ConLecheX86.Link.addNode2_node?]
      by_cases h : placeU st.top v = g
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]) rfl
      (by rw [hok.arena.len]; exact hroom) hlen hag hpad
  · rw [hkeep.1, htop, ← hok.top]; exact Nat.le_trans hok.floor (Nat.le_trans (top_le_place _ _) (Nat.le_add_right _ _))
  · rw [hkeep.1, hkeep.2]
    exact hok.tie_made (p := placeU st.top v) (w := v) (fun g => by
      rw [ConLecheX86.Link.addNode2_node?]
      by_cases h : placeU st.top v = g
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]) (by rw [hok.top]; exact top_le_place _ _)

/-- `Grow2` for a miss that writes units at `top` and above only. -/
theorem Grow2.of_above {img img' : StoreImg2} (hlen : img'.us.length = img.us.length)
    (hold : ∀ j, j < img.top → img'.us.getD j 0 = img.us.getD j 0) (htop : img.top ≤ img'.top)
    (htabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
      img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg :=
      by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (hkeep : img'.fl = img.fl ∧ img'.old = img.old := by exact ⟨rfl, rfl⟩) :
    Grow2 img img' := ⟨hlen, hold, htop, htabs, hkeep⟩

end ConLecheX86.Prove.Store
