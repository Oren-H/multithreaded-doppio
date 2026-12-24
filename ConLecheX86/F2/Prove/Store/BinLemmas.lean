import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.Link2

open Kraken.X64

open ConLecheX86.Model

open ConLecheX86.Hand.Prove.Store.HotNear (BehindEx)
open ConLecheX86.Hand.Prove.Store.HotWay (HotOKw Way)

namespace ConLecheX86.Prove.Store

namespace Bin

theorem fields2 (bk : Bin) (us : List (BitVec 32)) (h x y : Nat) :
    FieldsOK2 us h (.e (bk.node x y)) =
      (us.getD (h + 1) 0 = BitVec.ofNat 32 x ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 y) := by
  cases bk <;> rfl

theorem units (bk : Bin) (x y : Nat) : (Node.e (bk.node x y)).units = 3 := by cases bk <;> rfl

theorem small (bk : Bin) (x y : Nat) : (Node.e (bk.node x y)).small = true := by cases bk <;> rfl

theorem place (bk : Bin) (top x y : Nat) : placeU top (Node.e (bk.node x y)) = top := by
  unfold placeU; rw [bk.small]; rfl

theorem tbl2_setTbl2 (bk : Bin) (i : StoreImg2) (t : HotImg) : bk.tbl2 (bk.setTbl2 i t) = t := by cases bk <;> rfl

theorem tbl2_setTbl2_ne {bk bk' : Bin} (h : bk' ≠ bk) (i : StoreImg2) (t : HotImg) :
    bk'.tbl2 (bk.setTbl2 i t) = bk'.tbl2 i := by
  cases bk <;> cases bk' <;> first | rfl | exact absurd rfl h

theorem setTbl2_limit (bk : Bin) (i : StoreImg2) (t : HotImg) : (bk.setTbl2 i t).limit = i.limit := by
  cases bk <;> rfl

def keyHome : Bin → HotImg → Node → Option (BitVec 64)
  | .app, _ => keyApp
  | .lam, _ => keyLam
  | .pi, _ => keyPi

theorem keyHome_isSome (bk : Bin) (t : HotImg) (v : Node) : (bk.keyHome t v).isSome = (bk.key v).isSome := by
  cases bk
  · rfl
  · rfl
  · rfl

/-- Every occupied slot of the kind's table names a live node of the kind. -/
theorem tblSound2 (bk : Bin) {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) :
    ∀ i, i < (bk.tbl2 img).n → (bk.tbl2 img).slot i ≠ 0 →
      ∃ v, st.node? ((bk.tbl2 img).slot i) = some v ∧ (bk.keyHome (bk.tbl2 img) v).isSome := by
  cases bk
  · exact hok.tapp.sound
  · exact hok.tlam.sound
  · exact hok.tpi.sound

theorem tbl2_missImgBin2 (bk bk' : Bin) (img : StoreImg2) (x y j : Nat) (w : BitVec 32) :
    bk'.tbl2 (missImgBin2 bk img x y j w) = bk'.tbl2 (bk.setTbl2 img ((bk.tbl2 img).put j img.top)) := by
  cases bk' <;> rfl

end Bin

variable {st : Store}

/-! ## The model's intern of a binary node -/

theorem bin_miss_eq2 (bk : Bin) (hwf : st.WF) {x y : Nat}
    (hmiss : ∀ h v, st.node? h = some v → bk.key v ≠ some (pack x y))
    (hroom : st.top + 3 ≤ st.cap) :
    st.intern2 (.e (bk.node x y)) = some (st.top,
      { nodes := st.nodes.insert st.top ⟨.e (bk.node x y), hdrOf st (.e (bk.node x y))⟩,
        index := st.index.insert (.e (bk.node x y)) st.top,
        top := st.top + 3, cap := st.cap,
        res := if st.resOf (.e (bk.node x y)) then st.res.insert st.top else st.res.erase st.top,
        decl := st.decl, natRes := st.natRes, strRes := st.strRes, ctx := st.ctx }) := by
  have hi := bin_index_none bk hwf hmiss
  unfold Store.intern2
  rw [hi]
  simp only [bk.units, bk.place, bk.fits, Bool.true_and, decide_eq_true_eq, hroom, ite_true]

theorem bin_miss_of_res2 (bk : Bin) (hwf : st.WF) {x y : Nat}
    (hmiss : ∀ h v, st.node? h = some v → bk.key v ≠ some (pack x y))
    (hroom : st.top + 3 ≤ st.cap) :
    ∃ st', st.intern2 (.e (bk.node x y)) = some (st.top, st') ∧
      st'.nodes = st.nodes.insert st.top ⟨.e (bk.node x y), hdrOf st (.e (bk.node x y))⟩ ∧
      st'.top = st.top + 3 ∧ st'.cap = st.cap ∧
      (∀ h, st'.resBit h = (if h = st.top then st.resOf (.e (bk.node x y)) else st.resBit h)) := by
  refine ⟨_, bin_miss_eq2 bk hwf hmiss hroom, rfl, rfl, rfl, ?_⟩
  intro h
  unfold Store.resBit
  by_cases hh : h = st.top
  · subst hh
    by_cases hr : st.resOf (.e (bk.node x y)) = true
    · simp [hr]
    · simp [hr]
  · have hb : (st.top == h) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hh e.symm
    simp only [hh, ite_false]
    split
    · simp only [Std.HashSet.contains_insert, hb, Bool.false_or]
    · simp only [Std.HashSet.contains_erase, hb, Bool.not_false, Bool.true_and]

/-! ## The arena after the miss path -/

/-- The arena after the miss path writes the node's header unit, then its children `x`, `y` (units 1, 2). -/
theorem ArenaOK2.insert_bin (bk : Bin) {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {x y : Nat}
    {st' : Store}
    (hst' : st'.nodes = st.nodes.insert st.top ⟨.e (bk.node x y), hdrOf st (.e (bk.node x y))⟩)
    (hcap : st'.cap = st.cap) (hroom : st.top + 3 ≤ st.cap)
    (hres : ∀ h, st'.resBit h = (if h = st.top then st.resOf (.e (bk.node x y)) else st.resBit h))
    {w : BitVec 32}
    (hw : HdrOK (w.setWidth 64) (.e (bk.node x y)) (hdrOf st (.e (bk.node x y))) (st.resOf (.e (bk.node x y))))
    (hfvr : FvrW (w.setWidth 64) us (.e (bk.node x y))) (hk : st.KidsOK (.e (bk.node x y))) :
    ArenaOK2 st' (((us.set st.top w).set (st.top + 1) (BitVec.ofNat 32 x)).set (st.top + 2) (BitVec.ofNat 32 y)) := by
  have hlen := har.len
  have h2 := hwf.top_two
  have hold : ∀ m, m < st.top →
      (((us.set st.top w).set (st.top + 1) (BitVec.ofNat 32 x)).set (st.top + 2) (BitVec.ofNat 32 y)).getD m 0 =
        us.getD m 0 := by
    intro m hm
    rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_set, hlen, hcap]
  · rw [hold 0 (by omega)]; exact har.unit0
  · rw [hold 1 (by omega)]; exact har.unit1
  · intro h ent hent
    rw [nodes_insert hst'] at hent
    by_cases hh : h = st.top
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      refine ⟨?_, ?_⟩
      · unfold hdrAt
        rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_self2 (by omega), hres]
        simpa using hw
      · show FieldsOK2 _ st.top (.e (bk.node x y))
        rw [bk.fields2]
        refine ⟨?_, ?_⟩
        · rw [getD_set_ne2 (by omega), getD_set_self2 (by simp only [List.length_set]; omega)]
        · rw [getD_set_self2 (by simp only [List.length_set]; omega)]
    · simp only [hh, ite_false] at hent
      have hsp := hwf.span h ent hent
      have hwd := Node.units_pos ent.node
      simp only [Handle] at hsp
      obtain ⟨hH, hF⟩ := har.node h ent hent
      refine ⟨?_, ?_⟩
      · unfold hdrAt at hH ⊢
        rw [hold h (by omega), hres h]
        simpa [hh] using hH
      · exact fieldsOK2_of_eq (fun m hm => hold m (by omega)) hF
  · intro h ent hent
    rw [nodes_insert hst'] at hent
    by_cases hh : h = st.top
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      refine FvrW.of_kidsOK hwf.toWF hk hold ?_ hfvr
      unfold hdrAt
      rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_self2 (by omega)]
    · simp only [hh, ite_false] at hent
      exact har.fvr_old hwf.toWF hold hent

/-! ## One hot table: hit, miss -/

variable {t : HotImg} {us : List (BitVec 32)}

/-- A HIT: an occupied slot whose node's units 1 and 2 are `x` and `y` names
the node `bk.node x y` (`st_mk_lam.s:43-46`). -/
theorem HotOKw.hit_bin2 (bk : Bin) (hwf : st.WF) (har : ArenaOK2 st us) (ht : HotOKw .bin bk.key (BehindEx placeApp) st t) {i : Nat}
    (hi : i < t.n) (hs : t.slot i ≠ 0) {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (hk1 : us.getD (t.slot i + 1) 0 = BitVec.ofNat 32 x) (hk2 : us.getD (t.slot i + 2) 0 = BitVec.ofNat 32 y) :
    st.node? (t.slot i) = some (.e (bk.node x y)) := by
  obtain ⟨v, hv, hk'⟩ := ht.sound i hi hs
  obtain ⟨x', y', rfl⟩ := bk.key_isSome hk'
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have hF := (har.node _ ent hent).2
  rw [hnode, bk.fields2] at hF
  rw [hk1, hk2] at hF
  obtain ⟨-, hx2, -, hy2⟩ := bin_kids_lt bk hwf hv
  obtain rfl := ofNat32_inj hx hx2 hF.1
  obtain rfl := ofNat32_inj hy hy2 hF.2
  exact hv

/-- The place behind the younger child of a node of three units. -/
theorem Bin.place_eq (bk : Bin) (x y : Nat) : placeApp (.e (bk.node x y)) = max x y + 3 := by cases bk <;> rfl

/-- A MISS: the node behind the younger child is not the one asked for, and the
search along the key's path met only occupied slots whose node's units 1, 2 are not `(x, y)`, then an empty slot. Then no
live node has the key `pack x y`. -/
theorem HotOKw.miss_bin2 (bk : Bin) (hwf : st.WF) (har : ArenaOK2 st us) (ht : HotOKw .bin bk.key (BehindEx placeApp) st t) {x y : Nat}
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hbehind : st.node? (max x y + 3) ≠ some (.e (bk.node x y)))
    {d0 : Nat} (hz : t.slot (Way.bin.seq t (pack x y) d0) = 0)
    (hne : ∀ e, e < d0 → ¬ (us.getD (t.slot (Way.bin.seq t (pack x y) e) + 1) 0 = BitVec.ofNat 32 x ∧
      us.getD (t.slot (Way.bin.seq t (pack x y) e) + 2) 0 = BitVec.ofNat 32 y)) :
    ∀ h v, st.node? h = some v → bk.key v ≠ some (pack x y) := by
  intro h v hv hk
  rcases ht.complete h v _ hv hk with hx' | ⟨d, hsl, hpre⟩
  · obtain ⟨x', y', rfl, hk'⟩ := bk.key_eq_some hk
    obtain ⟨-, hxl, -, hyl⟩ := bin_kids_lt bk hwf hv
    obtain ⟨rfl, rfl⟩ := pack_inj hxl hyl hx hy hk'
    have he : h = max x' y' + 3 := Eq.trans hx' (bk.place_eq x' y')
    rw [he] at hv
    exact hbehind hv
  obtain ⟨x', y', rfl, hk'⟩ := bk.key_eq_some hk
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have hF := (har.node _ ent hent).2
  rw [hnode, bk.fields2] at hF
  have hb := handle_bounds hwf hv
  simp only [Handle] at hb hsl
  rcases Nat.lt_trichotomy d d0 with hlt | heq | hgt
  · apply hne d hlt
    obtain ⟨-, hx', -, hy'⟩ := bin_kids_lt bk hwf hv
    obtain ⟨rfl, rfl⟩ := pack_inj hx' hy' hx hy hk'
    rw [hsl]; exact hF
  · subst heq
    rw [hsl] at hz
    omega
  · exact hpre d0 hgt hz

/-! ## The whole image after the miss path -/

theorem Grow2.missBin (bk : Bin) (img : StoreImg2) (x y j : Nat) (w : BitVec 32) :
    Grow2 img (missImgBin2 bk img x y j w) := by
  refine ⟨?_, ?_, ?_, ?_, by cases bk <;> exact ⟨rfl, rfl⟩⟩
  · exact missImgBin2_length bk img x y j w
  · intro m hm
    show (((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 x)).set (img.top + 2)
      (BitVec.ofNat 32 y)).getD m 0 = img.us.getD m 0
    rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega)]
  · show img.top ≤ img.top + 3
    omega
  · cases bk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The image after the miss path stands for the store `intern2` returns. -/
theorem StoreImgOK2.miss_bin (bk : Bin) (hbk : bk ≠ .app) {img : StoreImg2} (hok : StoreImgOK2 st img)
    {x y : Nat}
    (hx : (st.decodeE x).isSome) (hy : (st.decodeE y).isSome)
    (hmiss : ∀ h v, st.node? h = some v → bk.key v ≠ some (pack x y))
    (hroom : st.top + 3 ≤ st.cap)
    {d0 : Nat} (hz : (bk.tbl2 img).slot (Way.bin.seq (bk.tbl2 img) (pack x y) d0) = 0)
    (hnz : ∀ e, e < d0 → (bk.tbl2 img).slot (Way.bin.seq (bk.tbl2 img) (pack x y) e) ≠ 0)
    (hlim : (bk.tbl2 img).count < (bk.tbl2 img).limit)
    {w : BitVec 32}
    (hw : HdrOK (w.setWidth 64) (.e (bk.node x y)) (hdrOf st (.e (bk.node x y))) (st.resOf (.e (bk.node x y))))
    (hfvr : FvrW (w.setWidth 64) img.us (.e (bk.node x y))) :
    ∃ st', st.intern2 (.e (bk.node x y)) = some (st.top, st') ∧
      StoreImgOK2 st' (missImgBin2 bk img x y (Way.bin.seq (bk.tbl2 img) (pack x y) d0) w) := by
  have hwf := hok.wf
  obtain ⟨st', hst, hnodes, htop', hcap', hres⟩ := bin_miss_of_res2 bk hwf hmiss hroom
  obtain ⟨hwf', hX, -, -⟩ := ConLecheX86.Link.intern2_spec_WF2 hok.wf2 (bk.kidsOK hx hy) hst
  refine ⟨st', hst, ?_⟩
  have htopimg := hok.top
  have hcap := hwf.cap_le
  have hold : ∀ h v, st.node? h = some v → st'.node? h = some v := fun _ _ hv => hX.node? hv
  have hnode' : ∀ h, st'.node? h = if h = st.top then some (.e (bk.node x y)) else st.node? h := by
    intro h
    unfold Store.node?
    rw [nodes_insert hnodes]
    split <;> rfl
  have htbl : ∀ bk' : Bin, HotOKw .bin bk'.key (BehindEx placeApp) st (bk'.tbl2 img) →
      HotOKw .bin bk'.key (BehindEx placeApp) st'
        (bk'.tbl2 (missImgBin2 bk img x y (Way.bin.seq (bk.tbl2 img) (pack x y) d0) w)) := by
    intro bk' h'
    rw [Bin.tbl2_missImgBin2]
    by_cases hb : bk' = bk
    · subst hb
      rw [Bin.tbl2_setTbl2, htopimg]
      exact HotOKw.put hwf h' (v := .e (bk'.node x y)) (k := pack x y) (by cases bk' <;> rfl) hnode' (by omega)
        (Way.seq_lt _ _ _ _) hz hlim (Or.inr ⟨d0, rfl, hnz⟩) (fun _ _ _ hx => hx)
    · rw [Bin.tbl2_setTbl2_ne hb]
      refine h'.add_other hold ?_
      intro h v hv
      rw [hnode'] at hv
      split at hv
      · obtain rfl := Option.some.inj hv
        exact Or.inr (Bin.key_other hb x y)
      · exact Or.inl hv
  refine ⟨hwf', ?_, ?_, ?_, ?_, htbl .lam hok.tlam, htbl .pi hok.tpi, ?_, ?_, ?_⟩
  · show ArenaOK2 _ (((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 x)).set (img.top + 2)
      (BitVec.ofNat 32 y))
    rw [htopimg]
    exact ArenaOK2.insert_bin bk hok.wf2 hok.arena hnodes hcap' hroom hres hw hfvr (bk.kidsOK hx hy)
  · show img.top + 3 = st'.top
    rw [htopimg, htop']
  · show (bk.setTbl2 img _).limit = st'.cap
    rw [Bin.setTbl2_limit, hcap']
    exact hok.limit
  · have hb : Bin.app ≠ bk := fun h => hbk h.symm
    have e : (missImgBin2 bk img x y (Way.bin.seq (bk.tbl2 img) (pack x y) d0) w).tapp =
        img.tapp := by
      have := Bin.tbl2_missImgBin2 bk .app img x y (Way.bin.seq (bk.tbl2 img) (pack x y) d0) w
      rw [Bin.tbl2_setTbl2_ne hb] at this
      exact this
    rw [e]
    refine hok.tapp.add_other hold ?_
    intro h v hv
    rw [hnode'] at hv
    split at hv
    · obtain rfl := Option.some.inj hv
      refine Or.inr ?_
      cases bk
      · exact absurd rfl hbk
      · rfl
      · rfl
    · exact Or.inl hv
  · have hpl : placeU st.top (.e (bk.node x y)) = st.top := by cases bk <;> rfl
    have hu3 : (Node.e (bk.node x y)).units = 3 := by cases bk <;> rfl
    have hus : ∀ j, (missImgBin2 bk img x y j w).us = ((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 x)).set
        (img.top + 2) (BitVec.ofNat 32 y) := fun j => rfl
    refine BehindOK.add hok.wf2 hok.behind (v0 := .e (bk.node x y)) (by rw [hpl]; exact hnode')
      (by rw [hpl, hu3]; exact htop') (by rw [hpl, hu3, hok.arena.len]; exact hroom)
      (by rw [hus]; simp only [List.length_set]) ?_ (by rw [hpl]; omega)
    intro m hm
    rw [hus, getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega)]
  · cases bk <;> exact Nat.le_trans hok.floor (Nat.le_add_right _ _)
  · cases bk <;> exact hok.tie_made hnode' (Nat.le_of_eq htopimg)

/-! ## A new node behind its younger child, not entered -/

def newImgBin2 (bk : Bin) (img : StoreImg2) (x y : Nat) (w : BitVec 32) : StoreImg2 :=
  { bk.setTbl2 img (bk.tbl2 img) with
    us := ((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 x)).set (img.top + 2) (BitVec.ofNat 32 y)
    top := img.top + 3 }

theorem Bin.tbl2_newImgBin2 (bk bk' : Bin) (img : StoreImg2) (x y : Nat) (w : BitVec 32) :
    bk'.tbl2 (newImgBin2 bk img x y w) =
      bk'.tbl2 (bk.setTbl2 img (bk.tbl2 img)) := by
  cases bk' <;> rfl

theorem Grow2.newBin (bk : Bin) (img : StoreImg2) (x y : Nat) (w : BitVec 32) :
    Grow2 img (newImgBin2 bk img x y w) := by
  have h := Grow2.missBin bk img x y 0 w
  exact ⟨h.len, h.old, h.top, by cases bk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by cases bk <;> exact ⟨rfl, rfl⟩⟩

/-- The younger child is the last node below the top: then the node is not there yet. -/
theorem bin_none_of_top (bk : Bin) (hwf : st.WF2) {x y : Nat} (htop : max x y + 3 = st.top) :
    ∀ h v, st.node? h = some v → bk.key v ≠ some (pack x y) := by
  intro h v hv hk
  obtain ⟨x', y', rfl, hk'⟩ := bk.key_eq_some hk
  obtain ⟨-, hx', -, hy'⟩ := bin_kids_lt bk hwf.toWF hv
  have hcap := hwf.cap_le
  have htl := hwf.top_le
  obtain ⟨rfl, rfl⟩ := pack_inj hx' hy' (by omega) (by omega) hk'
  obtain ⟨ent, he, hen⟩ := node?_eq_some hv
  have hs := hwf.span h ent he
  have hu : ent.node.units = 3 := by rw [hen]; exact bk.units x' y'
  have hd := hwf.decodes h ent he
  rw [hen] at hd
  obtain ⟨⟨vx, hvx, hxh⟩, ⟨vy, hvy, hyh⟩⟩ : (∃ vx, st.node? x' = some vx ∧ x' < h) ∧ (∃ vy, st.node? y' = some vy ∧ y' < h) := by
    have hview : st.viewE? h = some (bk.node x' y') := viewE?_some.mpr hv
    cases bk <;>
    · simp only [Store.Decodes, Bin.node] at hd hview
      rw [Store.decodeE, hview] at hd
      simp only at hd
      by_cases hxh : x' < h
      · by_cases hyh : y' < h
        · rw [dite_eq_left hxh, dite_eq_left hyh] at hd
          obtain ⟨hxs, hys⟩ := isSome_opt2 hd
          obtain ⟨vx, hvx⟩ := live_of_decodeE hxs
          obtain ⟨vy, hvy⟩ := live_of_decodeE hys
          exact ⟨⟨_, hvx, hxh⟩, ⟨_, hvy, hyh⟩⟩
        · rw [dite_eq_left hxh, dite_eq_right hyh] at hd; simp at hd
      · rw [dite_eq_right hxh] at hd; simp at hd
  obtain ⟨ex, hex, -⟩ := node?_eq_some hvx
  obtain ⟨ey, hey, -⟩ := node?_eq_some hvy
  have h1 := hwf.apart x' ex h ent hex he hxh
  have h2 := hwf.apart y' ey h ent hey he hyh
  have h3 := Store.two_le_units ex.node
  have h4 := Store.two_le_units ey.node
  simp only [Handle] at *
  omega

theorem StoreImgOK2.new_bin (bk : Bin) (hbk : bk ≠ .app) {img : StoreImg2} (hok : StoreImgOK2 st img) {x y : Nat}
    (hx : (st.decodeE x).isSome) (hy : (st.decodeE y).isSome) (htop : max x y + 3 = img.top)
    (hroom : st.top + 3 ≤ st.cap) {w : BitVec 32}
    (hw : HdrOK (w.setWidth 64) (.e (bk.node x y)) (hdrOf st (.e (bk.node x y))) (st.resOf (.e (bk.node x y))))
    (hfvr : FvrW (w.setWidth 64) img.us (.e (bk.node x y))) :
    ∃ st', st.intern2 (.e (bk.node x y)) = some (st.top, st') ∧ StoreImgOK2 st' (newImgBin2 bk img x y w) := by
  have hwf := hok.wf
  have htopimg := hok.top
  have hmiss := bin_none_of_top bk hok.wf2 (htop.trans htopimg)
  obtain ⟨st', hst, hnodes, htop', hcap', hres⟩ := bin_miss_of_res2 bk hwf hmiss hroom
  obtain ⟨hwf', hX, -, -⟩ := ConLecheX86.Link.intern2_spec_WF2 hok.wf2 (bk.kidsOK hx hy) hst
  refine ⟨st', hst, ?_⟩
  have hold : ∀ h v, st.node? h = some v → st'.node? h = some v := fun _ _ hv => hX.node? hv
  have hnode' : ∀ h, st'.node? h = if h = st.top then some (.e (bk.node x y)) else st.node? h := by
    intro h
    unfold Store.node?
    rw [nodes_insert hnodes]
    split <;> rfl
  have htbl : ∀ bk' : Bin, HotOKw .bin bk'.key (BehindEx placeApp) st (bk'.tbl2 img) →
      HotOKw .bin bk'.key (BehindEx placeApp) st' (bk'.tbl2 (newImgBin2 bk img x y w)) := by
    intro bk' h'
    rw [Bin.tbl2_newImgBin2]
    by_cases hb : bk' = bk
    · subst hb
      rw [Bin.tbl2_setTbl2]
      exact HotOKw.add_place hwf h' hnode' (by show st.top = placeApp _; rw [bk'.place_eq, htop, htopimg])
    · rw [Bin.tbl2_setTbl2_ne hb]
      refine h'.add_other hold ?_
      intro h v hv
      rw [hnode'] at hv
      split at hv
      · obtain rfl := Option.some.inj hv
        exact Or.inr (Bin.key_other hb x y)
      · exact Or.inl hv
  refine ⟨hwf', ?_, ?_, ?_, ?_, htbl .lam hok.tlam, htbl .pi hok.tpi, ?_, ?_, ?_⟩
  · show ArenaOK2 _ (((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 x)).set (img.top + 2)
      (BitVec.ofNat 32 y))
    rw [htopimg]
    exact ArenaOK2.insert_bin bk hok.wf2 hok.arena hnodes hcap' hroom hres hw hfvr (bk.kidsOK hx hy)
  · show img.top + 3 = st'.top
    rw [htopimg, htop']
  · show (bk.setTbl2 img _).limit = st'.cap
    rw [Bin.setTbl2_limit, hcap']
    exact hok.limit
  · have e : (newImgBin2 bk img x y w).tapp = img.tapp := by
      cases bk
      · exact absurd rfl hbk
      · rfl
      · rfl
    rw [e]
    refine hok.tapp.add_other hold ?_
    intro h v hv
    rw [hnode'] at hv
    split at hv
    · obtain rfl := Option.some.inj hv
      refine Or.inr ?_
      cases bk
      · exact absurd rfl hbk
      · rfl
      · rfl
    · exact Or.inl hv
  · have hpl : placeU st.top (.e (bk.node x y)) = st.top := by cases bk <;> rfl
    have hu3 : (Node.e (bk.node x y)).units = 3 := by cases bk <;> rfl
    refine BehindOK.add hok.wf2 hok.behind (v0 := .e (bk.node x y)) (by rw [hpl]; exact hnode')
      (by rw [hpl, hu3]; exact htop') (by rw [hpl, hu3, hok.arena.len]; exact hroom) (Grow2.newBin bk img x y w).len ?_
      (by rw [hpl]; omega)
    intro m hm
    exact (Grow2.newBin bk img x y w).old m (by rw [htopimg]; exact hm)
  · cases bk <;> exact Nat.le_trans hok.floor (Nat.le_add_right _ _)
  · cases bk <;> exact hok.tie_made hnode' (Nat.le_of_eq htopimg)

/-! ## The header unit of a new binder node (lam, forallE) -/

end ConLecheX86.Prove.Store
