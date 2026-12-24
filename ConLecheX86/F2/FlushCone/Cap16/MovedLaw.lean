import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.FlushCone.Cap16.PromoteRename

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Cap16 (NodesAgree)

namespace ConLecheX86.F2.Prove.Cap16.Moved

open ConLecheX86.F2.Prove.Cap16

def movedTag : Nat := 30

def IsMoved (w : BitVec 32) : Prop := w.toNat % 256 = movedTag

instance (w : BitVec 32) : Decidable (IsMoved w) := inferInstanceAs (Decidable (_ = _))

theorem tagOf_ne_moved (v : Node) : tagOf v ≠ movedTag := by
  unfold tagOf movedTag
  split <;> decide

def MovedEnt (src st : Store) (h r : Handle) : Prop := r < st.top ∧ ConLecheX86.Cap16.denoteAgree src st h r

theorem MovedEnt.of_promoted {src st st' : Store} {sb h r : Handle} (hp : Promoted src st st' sb h r) : MovedEnt src st' h r := ⟨hp.live, hp.agree⟩

theorem MovedEnt.promoted {src st : Store} {sb h r : Handle} (hwf : st.WF2) (he : MovedEnt src st h r) : Promoted src st st sb h r :=
  { wf := hwf, ext := ConLecheX86.Model.Store.Ext.refl _, keeps := fun _ _ _ => rfl, packed := PackedKeep.refl _,
    grows := ConLecheX86.Link.Kept.Grows.refl _, live := he.1, agree := he.2 }

theorem MovedEnt.ext_low {src st st' : Store} (hwf : st.WF) (hn : NodesAgree st st' st.top) (ht : st.top ≤ st'.top) {h r : Handle} (he : MovedEnt src st h r) :
    MovedEnt src st' h r := by
  obtain ⟨e2, l2, ls2, n2, s2, b2⟩ := ConLecheX86.Model.Cap16.denoteAgree_low hwf hn he.1
  obtain ⟨e1, l1, ls1, n1, s1, b1⟩ := he.2
  exact ⟨Nat.lt_of_lt_of_le he.1 ht, ⟨by rw [e2, e1], by rw [l2, l1], by rw [ls2, ls1], by rw [n2, n1], by rw [s2, s1], by rw [b2, b1]⟩⟩

def suAt (lim : Nat) (su : List (BitVec 32)) (j : Nat) : BitVec 32 := su.getD (j - lim) 0

theorem suAt_join {us su : List (BitVec 32)} {lim j : Nat} (hl : us.length = lim) (hj : lim ≤ j) : (us ++ su).getD j 0 = suAt lim su j := by
  rw [Scratch.getD_append_ge (by rw [hl]; exact hj), hl]
  rfl

def KeepFrom (lim n : Nat) (cur cur' : List (BitVec 32)) : Prop := ∀ j, lim ≤ j → n ≤ j → suAt lim cur' j = suAt lim cur j

theorem KeepFrom.refl (lim n : Nat) (cur : List (BitVec 32)) : KeepFrom lim n cur cur := fun _ _ _ => rfl

theorem KeepFrom.trans {lim n : Nat} {a b c : List (BitVec 32)} (h1 : KeepFrom lim n a b) (h2 : KeepFrom lim n b c) : KeepFrom lim n a c :=
  fun j hl hj => (h2 j hl hj).trans (h1 j hl hj)

theorem KeepFrom.mono {lim n m : Nat} {a b : List (BitVec 32)} (h : KeepFrom lim n a b) (hm : n ≤ m) : KeepFrom lim m a b :=
  fun j hl hj => h j hl (Nat.le_trans hm hj)

theorem three_le_units (v : Node) : 3 ≤ v.units := by
  unfold Node.units
  split
  · exact Nat.le_refl _
  · rename_i hs
    have h2 : 2 ≤ v.words := by
      unfold Node.words
      split <;> (try split) <;> lia
    lia

theorem KeepFrom.above {src : Store} (hwf : src.WF2) {lim : Nat} {a b : List (BitVec 32)} {c h : Handle} {w : Node} (hc : src.node? c = some w)
    (hh : (src.node? h).isSome) (hlt : c < h) (hk : KeepFrom lim (c + 2) a b) : KeepFrom lim h a b := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
  unfold Store.node? at hc hv
  obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨e2, h2, -⟩ := Option.map_eq_some_iff.mp hv
  have ha := hwf.apart c e1 h e2 h1 h2 hlt
  have h3 := three_le_units e1.node
  refine hk.mono ?_
  simp only [Handle] at *
  lia

/-! ## The law -/

def Whole (lim : Nat) (old cur : List (BitVec 32)) (h : Handle) (v : Node) : Prop := ∀ j, h ≤ j → j < h + v.units → suAt lim cur j = suAt lim old j

def Marked (src st : Store) (lim : Nat) (cur : List (BitVec 32)) (h : Handle) : Prop :=
  IsMoved (suAt lim cur h) ∧ MovedEnt src st h (suAt lim cur (h + 1)).toNat

structure Marks (src st : Store) (lim sb : Nat) (old cur : List (BitVec 32)) : Prop where
  len : cur.length = old.length
  node : ∀ (h : Handle) (v : Node), src.node? h = some v → sb ≤ h → Whole lim old cur h v ∨ Marked src st lim cur h

theorem Marks.start (src st : Store) (lim sb : Nat) (old : List (BitVec 32)) : Marks src st lim sb old old :=
  ⟨rfl, fun _ _ _ _ => Or.inl fun _ _ _ => rfl⟩

theorem Marks.ext_low {src st st' : Store} {lim sb : Nat} {old cur : List (BitVec 32)} (hwf : st.WF) (hn : NodesAgree st st' st.top) (ht : st.top ≤ st'.top)
    (hm : Marks src st lim sb old cur) : Marks src st' lim sb old cur :=
  ⟨hm.len, fun h v hv hs => (hm.node h v hv hs).imp_right fun k => ⟨k.1, k.2.ext_low hwf hn ht⟩⟩

theorem Marks.internC2 {src st st' : Store} {lim sb : Nat} {old cur : List (BitVec 32)} {v : Node} {g : Handle} (hwf : st.WF)
    (hi : st.internC2 v = some (g, st')) (hm : Marks src st lim sb old cur) : Marks src st' lim sb old cur := by
  have h : NodesAgree st st' st.top ∧ st.top ≤ st'.top := by
    rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
    · exact ⟨⟨fun _ _ => rfl, rfl⟩, Nat.le_refl _⟩
    · exact ⟨⟨fun _ _ => rfl, rfl⟩, (ConLecheX86.Model.Store.hitSt_ext st v).top⟩
    · have hp := ConLecheX86.Model.top_le_place st.top v
      refine ⟨⟨fun k hk => ?_, rfl⟩, ?_⟩
      · rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right]
        intro he
        rw [he] at hp
        exact absurd hk (Nat.not_lt.mpr hp)
      · show st.top ≤ ConLecheX86.Model.placeU st.top v + v.units
        lia
  exact hm.ext_low hwf h.1 h.2

theorem Whole.not_moved {src : Store} {us old cur : List (BitVec 32)} {lim : Nat} (hl : us.length = lim) (hs : ScratchOK src us old) {h : Handle} {v : Node}
    (hv : src.node? h = some v) (hh : lim ≤ h) (hw : Whole lim old cur h v) : ¬ IsMoved (suAt lim cur h) := by
  unfold Store.node? at hv
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hv
  have ht := hs.2.1.tag_byte he
  have hu := three_le_units ent.node
  rw [hw h (Nat.le_refl _) (by lia), ← suAt_join hl hh]
  unfold IsMoved
  rw [ht]
  exact tagOf_ne_moved _

theorem Marks.hit {src st : Store} {us old cur : List (BitVec 32)} {lim sb : Nat} (hm : Marks src st lim sb old cur) (hl : us.length = lim)
    (hs : ScratchOK src us old) (hsb : lim ≤ sb) {h : Handle} (hh : sb ≤ h) (hn : (src.node? h).isSome) (hq : IsMoved (suAt lim cur h)) :
    MovedEnt src st h (suAt lim cur (h + 1)).toNat := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
  rcases hm.node h v hv hh with hw | hk
  · exact absurd hq (hw.not_moved hl hs hv (Nat.le_trans hsb hh))
  · exact hk.2

theorem Marks.whole {src st : Store} {old cur : List (BitVec 32)} {lim sb : Nat} (hm : Marks src st lim sb old cur) {h : Handle} {v : Node}
    (hv : src.node? h = some v) (hh : sb ≤ h) (hq : ¬ IsMoved (suAt lim cur h)) : Whole lim old cur h v :=
  (hm.node h v hv hh).resolve_right fun hk => hq hk.1

theorem Whole.kid {lim : Nat} {old cur cur' : List (BitVec 32)} {h : Handle} {v : Node} (hw : Whole lim old cur h v) (hh : lim ≤ h) (hk : KeepFrom lim h cur cur') :
    Whole lim old cur' h v := fun j h1 h2 => (hk j (Nat.le_trans hh h1) h1).trans (hw j h1 h2)

theorem Whole.join {us old cur : List (BitVec 32)} {lim : Nat} (hl : us.length = lim) {h : Handle} {v : Node} (hh : lim ≤ h) (hw : Whole lim old cur h v)
    (j : Nat) (h1 : h ≤ j) (h2 : j < h + v.units) : (us ++ cur).getD j 0 = (us ++ old).getD j 0 := by
  rw [suAt_join hl (Nat.le_trans hh h1), suAt_join hl (Nat.le_trans hh h1)]
  exact hw j h1 h2

theorem Whole.fields {src : Store} {us old cur : List (BitVec 32)} {lim : Nat} (hl : us.length = lim) (hs : ScratchOK src us old) {h : Handle} {v : Node}
    (hv : src.node? h = some v) (hh : lim ≤ h) (hw : Whole lim old cur h v) :
    ((us ++ cur).getD h 0).toNat % 256 = tagOf v ∧ FieldsOK2 (us ++ cur) h v := by
  unfold Store.node? at hv
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hv
  have hu := three_le_units ent.node
  refine ⟨?_, ?_⟩
  · rw [hw.join hl hh h (Nat.le_refl _) (by lia)]
    exact hs.2.1.tag_byte he
  · exact ConLecheX86.F2.Prove.Env.fieldsOK_inside (fun m h1 h2 => hw.join hl hh m (Nat.le_of_lt h1) h2) (hs.2.1.node h ent he).2

theorem Whole.u64 {us old cur : List (BitVec 32)} {lim : Nat} (hl : us.length = lim) {h : Handle} {v : Node} (hh : lim ≤ h) (hw : Whole lim old cur h v)
    {j : Nat} (h1 : h ≤ j) (h2 : j + 2 ≤ h + v.units) : u64At (us ++ cur) j = u64At (us ++ old) j := by
  unfold u64At
  rw [hw.join hl hh j h1 (by lia), hw.join hl hh (j + 1) (by lia) (by lia)]

def markAt (lim : Nat) (cur : List (BitVec 32)) (h : Handle) (w r : BitVec 32) : List (BitVec 32) := (cur.set (h - lim) w).set (h + 1 - lim) r

theorem length_markAt (lim : Nat) (cur : List (BitVec 32)) (h : Handle) (w r : BitVec 32) : (markAt lim cur h w r).length = cur.length := by
  simp only [markAt, List.length_set]

theorem suAt_markAt {lim : Nat} {cur : List (BitVec 32)} {h : Handle} {w r : BitVec 32} (hh : lim ≤ h) (hin : h + 1 < lim + cur.length) {j : Nat} (hj : lim ≤ j) :
    suAt lim (markAt lim cur h w r) j = if j = h then w else if j = h + 1 then r else suAt lim cur j := by
  unfold suAt markAt
  simp only [Handle] at *
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : j = h
  · subst h1
    rw [ite_eq_right (by lia), ite_eq_left rfl, ite_eq_left (by lia), ite_eq_left rfl]
    rfl
  · by_cases h2 : j = h + 1
    · subst h2
      rw [ite_eq_left rfl, ite_eq_left (by lia), ite_eq_right h1, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right h1, ite_eq_right h2]

theorem KeepFrom.mark {lim : Nat} {cur : List (BitVec 32)} {h : Handle} {w r : BitVec 32} (hh : lim ≤ h) (hin : h + 1 < lim + cur.length) :
    KeepFrom lim (h + 2) cur (markAt lim cur h w r) := by
  intro j hl hj
  simp only [Handle] at *
  rw [suAt_markAt hh hin hl, ite_eq_right (by lia), ite_eq_right (by lia)]

theorem Marks.mark {src st : Store} {lim sb : Nat} {old cur : List (BitVec 32)} (hm : Marks src st lim sb old cur) (hwf : src.WF2) (hsb : lim ≤ sb) {h : Handle}
    (hh : sb ≤ h) (hn : (src.node? h).isSome) (hin : h + 1 < lim + cur.length) {w r : BitVec 32} (hw : IsMoved w) (he : MovedEnt src st h r.toNat) :
    Marks src st lim sb old (markAt lim cur h w r) := by
  have hlh : lim ≤ h := Nat.le_trans hsb hh
  refine ⟨(length_markAt ..).trans hm.len, fun g v hv hg => ?_⟩
  have hlg : lim ≤ g := Nat.le_trans hsb hg
  by_cases hgh : g = h
  · subst hgh
    refine Or.inr ⟨?_, ?_⟩
    · rw [suAt_markAt hlh hin hlg, ite_eq_left rfl]; exact hw
    · rw [suAt_markAt hlh hin (Nat.le_succ_of_le hlg), ite_eq_right (Nat.succ_ne_self _), ite_eq_left rfl]; exact he
  ·
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hn
    have hv' := hv
    unfold Store.node? at hx hv'
    obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨e2, h2, rfl⟩ := Option.map_eq_some_iff.mp hv'
    have u1 := three_le_units e1.node
    have u2 := three_le_units e2.node
    have hap : g + e2.node.units ≤ h ∨ h + 3 ≤ g := by
      rcases Nat.lt_or_gt_of_ne hgh with hlt | hgt
      · exact Or.inl (hwf.apart g e2 h e1 h2 h1 hlt)
      · exact Or.inr (Nat.le_trans (Nat.add_le_add_left u1 h) (hwf.apart h e1 g e2 h1 h2 hgt))
    have hsame : ∀ j, g ≤ j → j < g + e2.node.units → suAt lim (markAt lim cur h w r) j = suAt lim cur j := by
      intro j hj1 hj2
      simp only [Handle] at *
      rw [suAt_markAt hlh hin (by lia), ite_eq_right (by lia), ite_eq_right (by lia)]
    rcases hm.node g e2.node hv hg with hwh | hmk
    · exact Or.inl fun j hj1 hj2 => (hsame j hj1 hj2).trans (hwh j hj1 hj2)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hsame g (Nat.le_refl _) (by lia)]; exact hmk.1
      · rw [hsame (g + 1) (Nat.le_succ _) (by lia)]; exact hmk.2


end ConLecheX86.F2.Prove.Cap16.Moved
