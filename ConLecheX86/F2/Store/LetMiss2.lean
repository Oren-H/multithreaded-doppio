import ConLecheX86.F2.Store.GenBehind
import ConLecheX86.F2.Store.FixLemmas2

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

variable {st : Store}

/-- **A new fixed node**, T_GEN apart. -/
theorem StoreImgOK2.miss_fix_img {img : StoreImg2} (hok : StoreImgOK2 st img)
    (hp : PayloadOK2 st img.us) {v : Node} (hfx : genFixed v = true) (hkids : st.KidsOK v) (hfit : v.fits = true)
    (habs : ∀ h, st.node? h ≠ some v) (hroom : placeU st.top v + v.units ≤ st.cap)
    {w : BitVec 64} (hw : HdrOK w v (hdrOf st v) (st.resOf v)) (hfvr : FvrW w img.us v) (hnb : NatBitOK w v) :
    ∃ st', st.intern2 v = some (placeU st.top v, st') ∧ StoreImgOK2 st' (fixImg2 img v w) ∧
      PayloadOK2 st' (fixImg2 img v w).us ∧
      (∀ g, st'.node? g = if g = placeU st.top v then some v else st.node? g) := by
  have hwf := hok.wf
  have hwf2 := hok.wf2
  have htopimg := hok.top
  have hcap := hwf.cap_le
  have hup := Node.units_pos v
  have hidx : st.index[v]? = none := by
    cases hi : st.index[v]? with
    | none => rfl
    | some h => exact absurd ((hwf.index _ _).mp hi) (habs h)
  obtain ⟨⟨h0, st'⟩, hi⟩ : ∃ p, st.intern2 v = some p := by
    cases hc : st.intern2 v with
    | none =>
      obtain ⟨-, h2⟩ := ConLecheX86.Link.intern2_none hc
      rw [hfit] at h2
      simp only [Bool.true_eq_false, false_or] at h2
      omega
    | some p => exact ⟨p, rfl⟩
  obtain ⟨hwf', hX, -, -⟩ := ConLecheX86.Link.intern2_spec_WF2 hwf2 hkids hi
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx', -⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hidx] at hidx'; cases hidx'
  have hnodes : (ConLecheX86.Link.addNode2 st v).nodes =
      st.nodes.insert (placeU st.top v) ⟨v, hdrOf st v⟩ := rfl
  have hnode' : ∀ g, (ConLecheX86.Link.addNode2 st v).node? g =
      if g = placeU st.top v then some v else st.node? g := by
    intro g
    rw [ConLecheX86.Link.addNode2_node?]
    by_cases hg : g = placeU st.top v
    · rw [ite_eq_left hg.symm, ite_eq_left hg]
    · rw [ite_eq_right (Ne.symm hg), ite_eq_right hg]
  have hres : ∀ g, (ConLecheX86.Link.addNode2 st v).resBit g =
      (if g = placeU st.top v then st.resOf v else st.resBit g) := by
    rcases ConLecheX86.Link.intern2_res hwf hi with he | ⟨-, hr⟩
    · exfalso
      have e := congrArg Store.top he
      simp only [ConLecheX86.Link.addNode2] at e
      have := top_le_place st.top v
      omega
    · exact hr
  have hold : ∀ h v', st.node? h = some v' → (ConLecheX86.Link.addNode2 st v).node? h = some v' :=
    fun _ _ hv => hX.node? hv
  have hnew : ∀ (kf : Node → Option (BitVec 64)), kf v = none →
      ∀ h v', (ConLecheX86.Link.addNode2 st v).node? h = some v' → st.node? h = some v' ∨ kf v' = none := by
    intro kf hkf h v' hv'
    rw [hnode'] at hv'
    split at hv'
    · obtain rfl := Option.some.inj hv'
      exact Or.inr hkf
    · exact Or.inl hv'
  obtain ⟨kA, kL, kP⟩ := keys_none_of_fixed hfx
  refine ⟨_, hi, ?_, ?_, hnode'⟩
  · refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_trans hok.floor (Nat.le_trans (top_le_place _ _) (Nat.le_add_right _ _)), hok.tie_made hnode' (by rw [htopimg]; exact top_le_place _ _)⟩
    · show ArenaOK2 _ (fixWs2 img.us img.top v w)
      rw [htopimg]
      exact ArenaOK2.insert_fix hwf2 hok.arena hfx hnodes rfl hroom hres hw hfvr hkids
    · show placeU img.top v + v.units = placeU st.top v + v.units
      rw [htopimg]
    · show img.limit = st.cap
      exact hok.limit
    · exact hok.tapp.add_other hold (hnew _ kA)
    · exact hok.tlam.add_other hold (hnew keyLam kL)
    · exact hok.tpi.add_other hold (hnew keyPi kP)
    · refine BehindOK.add hwf2 hok.behind hnode' rfl (by rw [hok.arena.len]; exact hroom) (fixWs2_length _ _ _ _)
        (fun m hm => ?_) (fun hp => ?_)
      · exact fixWs2_old (by rw [htopimg]; exact hm)
      · show (fixWs2 img.us img.top v w).getD st.top 0 = 0
        rw [htopimg, fixWs2_pad hp (by have := hok.arena.len; have := hwf2.top_le; omega)]
  · show PayloadOK2 _ (fixWs2 img.us img.top v w)
    rw [htopimg]
    exact PayloadOK2.insert_fix hwf2 hp hfx hnode' (by rw [hok.arena.len]; exact hroom) hnb

/-- **A new let that takes the empty slot its probe met.** -/
theorem StoreImgOK2.miss_let {img : StoreImg2} {t : GenImg} (hok : StoreImgOK2 st img) (hg : GenOKx st t)
    (hp : PayloadOK2 st img.us) {a b c : Handle} (hkids : st.KidsOK (.e (.letE a b c)))
    (habs : ∀ h, st.node? h ≠ some (.e (.letE a b c))) (hroom : placeU st.top (.e (.letE a b c)) + 8 ≤ st.cap)
    {d : Nat} (hz : t.slot (t.way (.e (.letE a b c)) d) = 0#64)
    (hnz : ∀ e, e < d → t.slot (t.way (.e (.letE a b c)) e) ≠ 0#64) (hlim : t.count < t.limit)
    {w : BitVec 64} (hw : HdrOK w (.e (.letE a b c)) (hdrOf st (.e (.letE a b c))) (st.resOf (.e (.letE a b c))))
    (hfvr : FvrW w img.us (.e (.letE a b c))) :
    ∃ st', st.intern2 (.e (.letE a b c)) = some (placeU st.top (.e (.letE a b c)), st') ∧
      StoreImgOK2 st' (fixImg2 img (.e (.letE a b c)) w) ∧
      GenOKx st' (t.put (t.way (.e (.letE a b c)) d)
        (slotWord (.e (.letE a b c)) (placeU st.top (.e (.letE a b c))))) ∧
      PayloadOK2 st' (fixImg2 img (.e (.letE a b c)) w).us := by
  obtain ⟨st', hi, hok', hp', hnode'⟩ := hok.miss_fix_img hp rfl hkids rfl habs hroom hw hfvr trivial
  refine ⟨st', hi, hok', ?_, hp'⟩
  have hwf := hok.wf
  have hcap := hwf.cap_le
  have hg' : GenOKx (st.padTop2 (.e (.letE a b c))) t := hg.congr (fun _ => rfl)
  exact GenOKx.put_fix hg' (hwf.padTop2 _ (by omega)) rfl hnode'
    (by show placeU st.top (.e (.letE a b c)) < 2 ^ 32; omega) hz hnz hlim

/-- **A new let right behind its youngest child**: it takes no slot. -/
theorem StoreImgOK2.new_let {img : StoreImg2} {t : GenImg} (hok : StoreImgOK2 st img) (hg : GenOKx st t)
    (hp : PayloadOK2 st img.us) {a b c : Handle} (hkids : st.KidsOK (.e (.letE a b c)))
    (habs : ∀ h, st.node? h ≠ some (.e (.letE a b c))) (hroom : placeU st.top (.e (.letE a b c)) + 8 ≤ st.cap)
    {n : Node} (hy : st.node? (max (max a b) c) = some n) (hk : n.small = true ∨ n.isLet = true)
    (hplace : max (max a b) c + n.units + (max (max a b) c + n.units) % 2 = placeU st.top (.e (.letE a b c)))
    {w : BitVec 64} (hw : HdrOK w (.e (.letE a b c)) (hdrOf st (.e (.letE a b c))) (st.resOf (.e (.letE a b c))))
    (hfvr : FvrW w img.us (.e (.letE a b c))) :
    ∃ st', st.intern2 (.e (.letE a b c)) = some (placeU st.top (.e (.letE a b c)), st') ∧
      StoreImgOK2 st' (fixImg2 img (.e (.letE a b c)) w) ∧ GenOKx st' t ∧
      PayloadOK2 st' (fixImg2 img (.e (.letE a b c)) w).us := by
  obtain ⟨st', hi, hok', hp', hnode'⟩ := hok.miss_fix_img hp rfl hkids rfl habs hroom hw hfvr trivial
  refine ⟨st', hi, hok', ?_, hp'⟩
  have hold : ∀ h v, st.node? h = some v → st'.node? h = some v := by
    intro h v hv
    obtain ⟨ent, he, -⟩ := node?_eq_some hv
    have h1 := lt_top_of_nodes hok.wf he
    have h2 := top_le_place st.top (.e (.letE a b c))
    rw [hnode', ite_eq_right (by simp only [Handle] at *; omega)]
    exact hv
  refine hg.add_other hold (fun h v hv => ?_)
  rw [hnode'] at hv
  split at hv
  · rename_i hh
    obtain rfl := Option.some.inj hv
    exact Or.inr (Or.inr ⟨a, b, c, n, rfl, hold _ _ hy, hk, hh.trans hplace.symm⟩)
  · exact Or.inl hv

end ConLecheX86.Prove.Store
