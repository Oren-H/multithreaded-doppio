import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.M1.LinkIntern
import ConLecheX86.Hand.Prove.Store.HomeRange
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Hand.Prove.Store.HomeRange
open ConLecheX86.Hand.Prove.Store.HotNear (HotOKx BehindEx)

namespace ConLecheX86.Prove.Store

variable {st : Store} {t : HotImg} {us : List (BitVec 32)}

/-- `BitVec.ofNat 32` is injective below `2^32`. -/
theorem ofNat32_inj {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) :
    x = y := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e
  exact e

/-- A hit: an occupied slot whose node's units 1 and 2 are `f` and `a` names the app node `app f a`. -/
theorem HotOKx.hit_app2 (hwf : st.WF) (har : ArenaOK2 st us) (ht : HotOKx (keyAppL t) (BehindEx placeApp) st t) {i : Nat} (hi : i < t.n)
    (hs : t.slot i ≠ 0) {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32)
    (hk1 : us.getD (t.slot i + 1) 0 = BitVec.ofNat 32 f) (hk2 : us.getD (t.slot i + 2) 0 = BitVec.ofNat 32 a) :
    st.node? (t.slot i) = some (.e (.app f a)) := by
  obtain ⟨v, hv, hk'⟩ := ht.sound i hi hs
  obtain ⟨f', a', rfl⟩ := keyApp_isSome (keyApp_isSome_of_L hk')
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have hF := (har.node _ ent hent).2
  rw [hnode] at hF
  simp only [FieldsOK2] at hF
  rw [hk1, hk2] at hF
  obtain ⟨-, hf2, -, ha2⟩ := app_kids_lt hwf hv
  obtain rfl := ofNat32_inj hf hf2 hF.1
  obtain rfl := ofNat32_inj ha ha2 hF.2
  exact hv

/-- A miss: the node behind the younger child is not `app f a`, and the probe from the key's home met only occupied slots
whose node's units 1, 2 are not `(f, a)`, then an empty slot. Then no live node is `app f a`. -/
theorem HotOKx.miss_app2 (hwf : st.WF) (har : ArenaOK2 st us) (ht : HotOKx (keyAppL t) (BehindEx placeApp) st t) {f a : Nat}
    (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) (hbehind : st.node? (max f a + 3) ≠ some (.e (.app f a)))
    {d0 : Nat} (hd0 : d0 < t.n) (hz : t.slot (t.walk (t.home (rangeKey t (pack f a))) d0) = 0)
    (hne : ∀ e, e < d0 → ¬ (us.getD (t.slot (t.walk (t.home (rangeKey t (pack f a))) e) + 1) 0 = BitVec.ofNat 32 f ∧
      us.getD (t.slot (t.walk (t.home (rangeKey t (pack f a))) e) + 2) 0 = BitVec.ofNat 32 a)) :
    ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a) := by
  intro h v hv hk
  rcases ht.complete h v _ hv (keyAppL_eq hk) with hx | ⟨d, _, hsl, hpre⟩
  · obtain ⟨f', a', rfl, hk'⟩ := keyApp_eq_some hk
    obtain ⟨-, hf', -, ha'⟩ := app_kids_lt hwf hv
    obtain ⟨rfl, rfl⟩ := pack_inj hf' ha' hf ha hk'
    have hx' : h = max f' a' + 3 := hx
    rw [hx'] at hv
    exact hbehind hv
  obtain ⟨f', a', rfl, hk'⟩ := keyApp_eq_some hk
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have hF := (har.node _ ent hent).2
  rw [hnode] at hF
  simp only [FieldsOK2] at hF
  have hb := handle_bounds hwf hv
  simp only [Handle] at hb hsl
  rcases Nat.lt_trichotomy d d0 with hlt | heq | hgt
  · apply hne d hlt
    obtain ⟨-, hf', -, ha'⟩ := app_kids_lt hwf hv
    obtain ⟨rfl, rfl⟩ := pack_inj hf' ha' hf ha hk'
    rw [hsl]; exact hF
  · subst heq
    rw [hsl] at hz
    omega
  · exact hpre d0 hgt hz

/-! ## The whole image, both outcomes -/

/-- The miss path's image: three arena units written at the old top (the header unit `w`, then `f`, `a`, in the
machine's order), the top word advanced by 3, one T_APP slot. -/
def missImg2 (img : StoreImg2) (f a j : Nat) (w : BitVec 32) : StoreImg2 :=
  { img with
    us := ((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2) (BitVec.ofNat 32 a)
    top := img.top + 3
    tapp := img.tapp.put j img.top }

theorem Grow2.refl (img : StoreImg2) : Grow2 img img := by
  exact ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Grow2` composes. -/
theorem Grow2.trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c where
  len := h2.len.trans h1.len
  old j hj := (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj)
  top := Nat.le_trans h1.top h2.top
  tabs := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

theorem Grow2.miss (img : StoreImg2) (f a j : Nat) (w : BitVec 32) : Grow2 img (missImg2 img f a j w) := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [missImg2, List.length_set]
  · intro m hm
    show (((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2)
      (BitVec.ofNat 32 a)).getD m 0 = img.us.getD m 0
    rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega)]
  · show img.top ≤ img.top + 3
    omega

/-- The image after the miss path stands for the store `mkApp2` returns. -/
theorem StoreImgOK2.miss_app {img : StoreImg2} (hok : StoreImgOK2 st img) {f a : Nat}
    (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome)
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a))
    (hroom : st.top + 3 ≤ st.cap)
    {d0 : Nat} (hd0 : d0 < img.tapp.n) (hz : img.tapp.slot (img.tapp.walk (img.tapp.home (rangeKey img.tapp (pack f a))) d0) = 0)
    (hnz : ∀ e, e < d0 → img.tapp.slot (img.tapp.walk (img.tapp.home (rangeKey img.tapp (pack f a))) e) ≠ 0)
    (hlim : img.tapp.count < img.tapp.limit)
    {w : BitVec 32}
    (hw : HdrOK (w.setWidth 64) (.e (.app f a)) (hdrOf st (.e (.app f a))) (st.resOf (.e (.app f a))))
    (hfvr : FvrW (w.setWidth 64) img.us (.e (.app f a))) :
    ∃ st', st.mkApp2 f a = some (st.top, st') ∧
      StoreImgOK2 st' (missImg2 img f a (img.tapp.walk (img.tapp.home (rangeKey img.tapp (pack f a))) d0) w) := by
  have hwf := hok.wf
  obtain ⟨st', hst, hnodes, htop', hcap', hres⟩ := mkApp2_miss_of_res hwf hmiss hroom
  obtain ⟨hwf', hX, -, -⟩ := ConLecheX86.Link.intern2_spec_WF2 (v := .e (.app f a)) hok.wf2 ⟨hf, ha⟩ hst
  refine ⟨st', hst, ?_⟩
  have htopimg := hok.top
  have hcap := hwf.cap_le
  have hold : ∀ h v, st.node? h = some v → st'.node? h = some v := fun _ _ hv => hX.node? hv
  have hnode' : ∀ h, st'.node? h = if h = st.top then some (.e (.app f a)) else st.node? h := by
    intro h
    unfold Store.node?
    rw [nodes_insert hnodes]
    split <;> rfl
  have hnew : ∀ (kf : Node → Option (BitVec 64)), kf (.e (.app f a)) = none →
      ∀ h v, st'.node? h = some v → st.node? h = some v ∨ kf v = none := by
    intro kf hkf h v hv
    rw [hnode'] at hv
    split at hv
    · obtain rfl := Option.some.inj hv
      exact Or.inr hkf
    · exact Or.inl hv
  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ArenaOK2 _ (((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2)
      (BitVec.ofNat 32 a))
    rw [htopimg]
    exact ArenaOK2.insert_app hok.wf2 hok.arena hnodes hcap' hroom hres hw hfvr ⟨hf, ha⟩
  · show img.top + 3 = st'.top
    rw [htopimg, htop']
  · show img.limit = st'.cap
    rw [hcap']
    exact hok.limit
  · show HotOKx (keyAppL img.tapp) (BehindEx placeApp) _ (img.tapp.put _ img.top)
    rw [htopimg]
    exact HotOKx.put hwf hok.tapp (v := .e (.app f a)) (k := rangeKey img.tapp (pack f a)) rfl hnode' (by omega)
      (HotImg.walk_lt _ _ _) hz hlim (Or.inr ⟨d0, hd0, rfl, hnz⟩) (fun _ _ _ hx => hx)
  · exact hok.tlam.add_other hold (hnew keyLam rfl)
  · exact hok.tpi.add_other hold (hnew keyPi rfl)
  · have hpl : placeU st.top (.e (.app f a)) = st.top := rfl
    refine BehindOK.add hok.wf2 hok.behind (v0 := .e (.app f a)) (by rw [hpl]; exact hnode') (by rw [hpl]; exact htop')
      (by rw [hpl, hok.arena.len]; exact hroom) (Grow2.miss img f a _ w).len ?_ (by rw [hpl]; omega)
    intro m hm
    exact (Grow2.miss img f a _ w).old m (by rw [htopimg]; exact hm)

/-! ## A new application behind its younger child, not entered -/

/-- The image after `st_mk_app_new`: the miss path's three arena units and top, T_APP as it is. -/
def newImg2 (img : StoreImg2) (f a : Nat) (w : BitVec 32) : StoreImg2 :=
  { img with
    us := ((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2) (BitVec.ofNat 32 a)
    top := img.top + 3 }

theorem Grow2.new (img : StoreImg2) (f a : Nat) (w : BitVec 32) : Grow2 img (newImg2 img f a w) := by
  have h := Grow2.miss img f a 0 w
  exact ⟨h.len, h.old, h.top, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The younger child of an application is the last node below the top: then the application is no node yet. -/
theorem app_none_of_top (hwf : st.WF2) {f a : Nat} (htop : max f a + 3 = st.top) :
    ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a) := by
  intro h v hv hk
  obtain ⟨f', a', rfl, hk'⟩ := keyApp_eq_some hk
  obtain ⟨-, hf', -, ha'⟩ := app_kids_lt hwf.toWF hv
  have hcap := hwf.cap_le
  have htl := hwf.top_le
  obtain ⟨rfl, rfl⟩ := pack_inj hf' ha' (by omega) (by omega) hk'
  obtain ⟨ent, he, hen⟩ := node?_eq_some hv
  have hs := hwf.span h ent he
  have hu : ent.node.units = 3 := by rw [hen]; rfl
  have hd := hwf.decodes h ent he
  rw [hen] at hd
  have hview : st.viewE? h = some (.app f' a') := viewE?_some.mpr hv
  simp only [Store.Decodes] at hd
  rw [Store.decodeE, hview] at hd
  simp only at hd
  by_cases hfh : f' < h
  · by_cases hah : a' < h
    · rw [dite_eq_left hfh, dite_eq_left hah] at hd
      obtain ⟨hfs, has⟩ := isSome_opt2 hd
      obtain ⟨vf, hvf⟩ := live_of_decodeE hfs
      obtain ⟨va, hva⟩ := live_of_decodeE has
      obtain ⟨ef, hef, -⟩ := node?_eq_some hvf
      obtain ⟨ea, hea, -⟩ := node?_eq_some hva
      have h1 := hwf.apart f' ef h ent hef he hfh
      have h2 := hwf.apart a' ea h ent hea he hah
      have h3 := Store.two_le_units ef.node
      have h4 := Store.two_le_units ea.node
      simp only [Handle] at *
      omega
    · rw [dite_eq_left hfh, dite_eq_right hah] at hd; simp at hd
  · rw [dite_eq_right hfh] at hd; simp at hd

/-- **The image after `st_mk_app_new` stands for the store `mkApp2` returns**: the younger child is the last node below the
top, so the application is new, and it is made right behind it; T_APP is not touched. -/
theorem StoreImgOK2.new_app {img : StoreImg2} (hok : StoreImgOK2 st img) {f a : Nat}
    (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome) (htop : max f a + 3 = img.top)
    (hroom : st.top + 3 ≤ st.cap) {w : BitVec 32}
    (hw : HdrOK (w.setWidth 64) (.e (.app f a)) (hdrOf st (.e (.app f a))) (st.resOf (.e (.app f a))))
    (hfvr : FvrW (w.setWidth 64) img.us (.e (.app f a))) :
    ∃ st', st.mkApp2 f a = some (st.top, st') ∧ StoreImgOK2 st' (newImg2 img f a w) := by
  have hwf := hok.wf
  have htopimg := hok.top
  have hmiss := app_none_of_top hok.wf2 (f := f) (a := a) (htop.trans htopimg)
  obtain ⟨st', hst, hnodes, htop', hcap', hres⟩ := mkApp2_miss_of_res hwf hmiss hroom
  obtain ⟨hwf', hX, -, -⟩ := ConLecheX86.Link.intern2_spec_WF2 (v := .e (.app f a)) hok.wf2 ⟨hf, ha⟩ hst
  refine ⟨st', hst, ?_⟩
  have hold : ∀ h v, st.node? h = some v → st'.node? h = some v := fun _ _ hv => hX.node? hv
  have hnode' : ∀ h, st'.node? h = if h = st.top then some (.e (.app f a)) else st.node? h := by
    intro h
    unfold Store.node?
    rw [nodes_insert hnodes]
    split <;> rfl
  have hnew : ∀ (kf : Node → Option (BitVec 64)), kf (.e (.app f a)) = none →
      ∀ h v, st'.node? h = some v → st.node? h = some v ∨ kf v = none := by
    intro kf hkf h v hv
    rw [hnode'] at hv
    split at hv
    · obtain rfl := Option.some.inj hv
      exact Or.inr hkf
    · exact Or.inl hv
  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ArenaOK2 _ (((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2)
      (BitVec.ofNat 32 a))
    rw [htopimg]
    exact ArenaOK2.insert_app hok.wf2 hok.arena hnodes hcap' hroom hres hw hfvr ⟨hf, ha⟩
  · show img.top + 3 = st'.top
    rw [htopimg, htop']
  · show img.limit = st'.cap
    rw [hcap']
    exact hok.limit
  · exact HotOKx.add_place hwf hok.tapp hnode' (by show st.top = max f a + 3; rw [htop, htopimg])
  · exact hok.tlam.add_other hold (hnew keyLam rfl)
  · exact hok.tpi.add_other hold (hnew keyPi rfl)
  · have hpl : placeU st.top (.e (.app f a)) = st.top := rfl
    refine BehindOK.add hok.wf2 hok.behind (v0 := .e (.app f a)) (by rw [hpl]; exact hnode') (by rw [hpl]; exact htop')
      (by rw [hpl, hok.arena.len]; exact hroom) (Grow2.new img f a w).len ?_ (by rw [hpl]; omega)
    intro m hm
    exact (Grow2.new img f a w).old m (by rw [htopimg]; exact hm)

end ConLecheX86.Prove.Store
