import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.M1.LinkIntern
import ConLecheX86.Hand.Prove.Store.HotLemmasL

open ConLecheX86.Model ConLecheX86.Hand.Prove.Store.HomeRange ConLecheX86.Hand.Prove.Store.HotLemmasL

namespace ConLecheX86.Prove.Store

variable {st : Store} {t : HotImg} {us : List (BitVec 32)}

/-- `BitVec.ofNat 32` is injective below `2^32`. -/
theorem ofNat32_inj {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) :
    x = y := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e
  exact e

/-- A hit: an occupied slot whose node's units 1 and 2 are `f` and `a` names the app node `app f a`. -/
theorem HotOK.hit_app2 (hwf : st.WF) (har : ArenaOK2 st us) (ht : HotOK (keyAppL t) st t) {i : Nat} (hi : i < t.n)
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

/-- A miss: the probe from the key's home met only occupied slots whose node's units 1, 2 are not `(f, a)`, then
an empty slot. Then no live node is `app f a`. -/
theorem HotOK.miss_app2 (hwf : st.WF) (har : ArenaOK2 st us) (ht : HotOK (keyAppL t) st t) {f a : Nat}
    (hf : f < 2 ^ 32) (ha : a < 2 ^ 32)
    {d0 : Nat} (hd0 : d0 < t.n) (hz : t.slot (t.walk (t.home (rangeKey t (pack f a))) d0) = 0)
    (hne : ∀ e, e < d0 → ¬ (us.getD (t.slot (t.walk (t.home (rangeKey t (pack f a))) e) + 1) 0 = BitVec.ofNat 32 f ∧
      us.getD (t.slot (t.walk (t.home (rangeKey t (pack f a))) e) + 2) 0 = BitVec.ofNat 32 a)) :
    ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a) := by
  intro h v hv hk
  obtain ⟨d, _, hsl, hpre⟩ := ht.complete h v _ hv (keyAppL_eq hk)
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
  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ArenaOK2 _ (((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2)
      (BitVec.ofNat 32 a))
    rw [htopimg]
    exact ArenaOK2.insert_app hok.wf2 hok.arena hnodes hcap' hroom hres hw hfvr ⟨hf, ha⟩
  · show img.top + 3 = st'.top
    rw [htopimg, htop']
  · show img.limit = st'.cap
    rw [hcap']
    exact hok.limit
  · show HotOK (keyAppL img.tapp) _ (img.tapp.put _ img.top)
    rw [htopimg]
    exact HotOK.put_appL hwf hok.tapp hmiss hnodes (by omega) hd0 hz hnz hlim
  · exact HotOK.add_other hok.tlam hold (hnew keyLam rfl)
  · exact HotOK.add_other hok.tpi hold (hnew keyPi rfl)

end ConLecheX86.Prove.Store
