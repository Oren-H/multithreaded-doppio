import ConLecheX86.F2.Prove.Kept.PairTwoC
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.NresBit
import ConLecheX86.F2.Roots.R5T12
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.ModelX
import ConLecheX86.F2.Prove.Kept.ModelPair
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.Prove.Kept.ModelLink

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords FreshW)

namespace ConLecheX86.F2.Prove.Kept

open ConLecheX86.Prove.Kept

/-! ## The R bit and the refresh -/

/-- An expression node takes at least three words. -/
theorem e_words (n : NodeE) : 3 ≤ (Node.e n).words := by
  cases n
  all_goals first
    | exact Nat.le_refl 3
    | exact Nat.le_succ 3
    | (rename_i v; show 3 ≤ (if v < 2 ^ 64 then 3 else _); split <;> omega)

theorem no_node_at45 {st : Store} (hwf : st.WF2) {h : Nat} (hE : IsE st h) (hs : st.smallAt h = false) {j : Nat}
    (hj1 : h < j) (hj2 : j ≤ h + 5) : st.node? j = none := by
  obtain ⟨n, hn⟩ := (IsE_def st h).mp hE
  have hsm := ConLecheX86.F2.Roots.t12_smallAt_of hn
  change st.nodes[h]?.map Entry.node = some (.e n) at hn
  cases he : st.nodes[h]? with
  | none => rw [he] at hn; cases hn
  | some ent =>
    rw [he] at hn
    have hent : ent.node = .e n := Option.some.inj hn
    change st.nodes[j]?.map Entry.node = none
    cases he2 : st.nodes[j]? with
    | none => rfl
    | some ent2 =>
      have h4 := hwf.apart h ent j ent2 he he2 hj1
      have h3 := e_words n
      rw [hent] at h4
      rw [hs] at hsm
      have h5 : (Node.e n).units = 2 * (Node.e n).words := by
        unfold Node.units; rw [← hsm]; rfl
      have h6 : (h : Nat) + (Node.e n).units ≤ j := h4
      omega

/-- A side table's view reads the store's nodes only. -/
theorem SideView.of_nodes {st st' : Store} {m : Handle → Option Handle} {t : SideImg} (hv : SideView st m t)
    (hn : ∀ k, st'.node? k = st.node? k) : SideView st' m t :=
  ⟨hv.ok, fun i hi hs => by rw [hn]; exact hv.small i hi hs,
    fun h v hv' hs => hv.get h v (by rw [← hn]; exact hv') hs, hv.uniq⟩

theorem T12Rel.fresh {L2 : Lim2} {s : RState} {us : List (BitVec 32)} {t1m t2m : SideImg}
    (hr : T12Rel L2 s us t1m t2m) (hwf : s.store.WF2) {st' : Store} (hst : st' = { s.store with res := st'.res })
    {us' : List (BitVec 32)} (hw : FreshW s.store us us') : T12Rel L2 { s with store := st' } us' t1m t2m := by
  have hE : ∀ h', IsE st' h' ↔ IsE s.store h' := by
    intro h'; rw [hst]; exact IsE_res _ h'
  have hsm : ∀ h', st'.smallAt h' = s.store.smallAt h' := by
    intro h'; rw [hst]; rfl
  have hunit : ∀ h', IsE s.store h' → s.store.smallAt h' = false → ∀ j, h' < j → j ≤ h' + 5 →
      us'.getD j 0#32 = us.getD j 0#32 := by
    intro h' hE' hs' j hj1 hj2
    rcases hw.2 j with heq | ⟨hn, -⟩
    · exact heq
    · rw [no_node_at45 hwf hE' hs' hj1 hj2] at hn; cases hn
  have e1 : ({ s with store := st' } : RState).cnt1 = s.cnt1 := by
    unfold RState.cnt1 Memo.smallCount; rw [hst]; rfl
  have e2 : ({ s with store := st' } : RState).cnt2 = s.cnt2 := by
    unfold RState.cnt2 Memo.smallCount; rw [hst]; rfl
  refine
    { t1 := ?_, t2 := ?_, side1 := ?_, side2 := ?_, cnt1 := ?_, cnt2 := ?_, lim1 := hr.lim1,
      lim2 := hr.lim2, t1dom := ?_, t2dom := ?_, t1ok := hr.t1ok, sh2 := hr.sh2
      pl := pl_congr hr.pl rfl fun v hv => ⟨(isFv_congr (by rw [hst]; rfl)).trans hv,
        hunit v (isE_of_isFv hv).1 (isE_of_isFv hv).2 (v + 5) (by omega) (by omega)⟩ }
  · intro h' hE' hs'
    have hE'' := (hE h').mp hE'
    have hs'' : s.store.smallAt h' = false := by rw [← hsm]; exact hs'
    show s.t1.get? h' = _
    rw [hunit h' hE'' hs'' (h' + 4) (by omega) (by omega)]; exact hr.t1 h' hE'' hs''
  · intro h' hE' hs'
    have hE'' := (hE h').mp hE'
    have hs'' : s.store.smallAt h' = false := by rw [← hsm]; exact hs'
    show s.t2.get? h' = dec32 (w2hi st' us' h').toNat
    rw [w2hi_congr (st := s.store) (us := us) (by rw [hst]; rfl) (fun _ => hunit h' hE'' hs'' (h' + 5) (by omega) (by omega))]
    exact hr.t2 h' hE'' hs''
  · exact SideView.of_nodes hr.side1 (fun k => by rw [hst]; rfl)
  · exact SideView.of_nodes hr.side2 (fun k => by rw [hst]; rfl)
  · rw [e1]; exact hr.cnt1
  · rw [e2]; exact hr.cnt2
  · intro h' hs; exact (hE h').mpr (hr.t1dom h' hs)
  · intro h' hs; exact (hE h').mpr (hr.t2dom h' hs)

/-- **The tables stay equal through `kr_fresh`**. -/
theorem KRel.fresh {L2 : Lim2} {s : RState} {us us' : List (BitVec 32)} {t1m t2m : SideImg} {t : XImg}
    {p : PairImg} {q : PairHome.HImg} (hr : KRel L2 s us t1m t2m t p q) (hwf : s.store.WF2) {V : EnvV} {h : Handle} {st' : Store}
    (hs : freshStore s.store V h = some st') (hw : FreshW s.store us us') :
    KRel L2 { s with store := st' } us' t1m t2m t p q :=
  ⟨hr.t12.fresh hwf (Fresh.freshStore_res hs) hw, hr.x.store st', hr.pair.store st'⟩

/-! ## The X-map: `kr_x_put` -/

/-- A write of an answer leaves the names given. -/
theorem RState.putURaw2_opened (L2 : Lim2) (s : RState) (e : Bool) (sl : Slot) (h v : Handle) :
    (s.putURaw2 L2 e sl h v).opened = s.opened := by
  have hx : ∀ (k : Handle) (f : XRec → XRec), (s.xPut k f).opened = s.opened := by
    intro k f
    unfold RState.xPut
    repeat' split
    all_goals rfl
  cases e <;> cases sl <;> first | rfl | exact hx _ _

theorem T12Rel.putX {L2 : Lim2} {s : RState} {us : List (BitVec 32)} {t1m t2m : SideImg}
    (hr : T12Rel L2 s us t1m t2m) {e : Bool} {f k : Nat} (hk : XImg.xslot e f = some k) (h v : Handle) :
    T12Rel L2 (s.putURaw2 L2 e (slotOfF f) h v) us t1m t2m := by
  have hn : ¬(e = false ∧ (slotOfF f = .infer ∨ slotOfF f = .whnfCore)) := by
    rcases xslot_kept hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hf := RState.putURaw2_other_fields L2 s hn h v
  exact ConLecheX86.F2.Roots.Prove.Kept.T12Rel.congr hr hf.1 hf.2.1 hf.2.2 (RState.putURaw2_opened L2 s e (slotOfF f) h v)

/-- A T15 write (`putLRaw`, the phase memo) leaves the kept tables. -/
theorem KRel.putLRaw {L2 : Lim2} {s : RState} {us : List (BitVec 32)} {t1m t2m : SideImg} {t : XImg} {p : PairImg} {q : PairHome.HImg}
    (hr : KRel L2 s us t1m t2m t p q) (sid : Nat) (k v : Handle) : KRel L2 (s.putLRaw sid k v) us t1m t2m t p q :=
  ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.congr hr.t12 rfl rfl rfl, hr.x.putLRaw sid k v, hr.pair.putLRaw sid k v⟩

/-- **The model's put at a kept slot, by the machine's two guards**. -/
theorem putU_eq_sl {L : Lim2} {s : RState} {fe : EnvV} {e : Bool} {sl : Slot} (hkept : sl.kept e = true)
    {ovl : BitVec 64} (hov : ovl = 0#64 ↔ fe.ovl = []) (h v : Handle) (b : Bool) (hb : s.store.resBit h = !b) :
    s.putUF2 L fe e sl h v =
      if b then (if ovl ≠ 0#64 then s.putLRaw (sl.sid e) h v else s) else s.putURaw2 L e sl h v := by
  rw [M.putU_def, hb, hkept, Bool.and_true]
  cases b
  · rfl
  · show (if (!fe.ovl.isEmpty) = true then s.putLRaw (sl.sid e) h v else s) =
      (if ovl ≠ 0#64 then s.putLRaw (sl.sid e) h v else s)
    by_cases ho : ovl = 0#64
    · have he : fe.ovl.isEmpty = true := List.isEmpty_iff.mpr (hov.mp ho)
      rw [he, ite_eq_right (show ¬ ((!true) = true) from by decide),
        ite_eq_right (show ¬ (ovl ≠ 0#64) from fun h' => h' ho)]
    · have he : fe.ovl.isEmpty = false := by
        cases hE : fe.ovl.isEmpty
        · rfl
        · exact absurd (hov.mpr (List.isEmpty_iff.mp hE)) ho
      rw [he, ite_eq_left (show (!false) = true from rfl), ite_eq_left (show ovl ≠ 0#64 from ho)]

/-- **The model's put at a kept pair of the X-map, by the machine's two guards**. -/
theorem putU_eq_of {L : Lim2} {s : RState} {fe : EnvV} {e : Bool} {f k : Nat} (hk : XImg.xslot e f = some k)
    {ovl : BitVec 64} (hov : ovl = 0#64 ↔ fe.ovl = []) (h v : Handle) (b : Bool) (hb : s.store.resBit h = !b) :
    s.putUF2 L fe e (slotOfF f) h v =
      if b then (if ovl ≠ 0#64 then s.putLRaw k h v else s) else s.putURaw2 L e (slotOfF f) h v := by
  rw [putU_eq_sl (xslot_slot_kept hk) hov h v b hb, xslot_sid hk]

/-- A unary write keeps the store. -/
theorem M.putURaw2_store (L : Lim2) (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw2 L e sl k v).store = s.store := by
  cases e <;> cases sl
  all_goals first | rfl | exact (M.xPut_parts _ _ _).2.2.1

/-- A live expression node starts at unit 2 at the earliest. -/
theorem two_le_of_isE {st : Store} (hwf : st.WF2) {h : Nat} (hE : IsE st h) : 2 ≤ h := by
  obtain ⟨n, hn⟩ := (IsE_def st h).mp hE
  change st.nodes[h]?.map Entry.node = some (.e n) at hn
  cases he : st.nodes[h]? with
  | none => rw [he] at hn; cases hn
  | some ent => exact (hwf.span h ent he).1

theorem link_x_put {L2 : Lim2} {x : XPut.Args} {s : RState} {t1m t2m : SideImg} {p : PairImg} {q : PairHome.HImg} {st' : Store}
    {img' : StoreImg2} {k : Nat}
    (hr : KRel L2 s x.fx.img.us t1m t2m x.t p q) (hst : s.store = x.fx.st) (hok : TypePut.FreshOK x.fx)
    (hh : x.fx.h = x.h) (hk : XImg.xslot x.e x.f = some k) (hh32 : x.h < 2 ^ 32) (hv0 : x.v ≠ 0)
    (hv : x.v < 2 ^ 32) (hpost : XPut.Post x st' img') :
    ∃ s1, s.freshFor x.fx.V x.h = some s1 ∧ (s1.putUF2 L2 x.fx.V x.e (slotOfF x.f) x.h x.v).store = st' ∧
      KRel L2 (s1.putUF2 L2 x.fx.V x.e (slotOfF x.f) x.h x.v) img'.us t1m t2m (XPut.xAfter x img') p q ∧
      s1.putUF2 L2 x.fx.V x.e (slotOfF x.f) x.h x.v =
        if nres img'.us x.h then (if x.fx.ovl ≠ 0#64 then s1.putLRaw k x.h x.v else s1)
        else s1.putURaw2 L2 x.e (slotOfF x.f) x.h x.v := by
  obtain ⟨hsi, hd, hov, -⟩ := hok
  rw [hh] at hd
  have h0 : x.h ≠ 0 := by have := two_le_of_isE hsi.wf2 (isE_of_decode hd); omega
  have hres := nres_eq_res hsi hd
  have hxa : XPut.xAfter x img' = if nres img'.us x.h then x.t else x.t.putK k x.h x.v := by
    unfold XPut.xAfter; rw [hk]
  unfold XPut.Post at hpost
  rw [hk] at hpost
  dsimp only at hpost
  rw [hxa]
  cases hn : nres x.fx.img.us x.h
  · rw [hn] at hpost
    simp only [Bool.false_eq_true, ↓reduceIte] at hpost
    obtain ⟨rfl, rfl⟩ := hpost
    have hb : s.store.resBit x.h = true := by rw [hst]; rw [hn] at hres; simpa using hres.symm
    have hU := putU_eq_of (L := L2) (s := s) (fe := x.fx.V) hk hov x.h x.v false (by rw [hb]; rfl)
    refine ⟨s, freshFor_set hb, ?_, ?_, ?_⟩
    · rw [hU]
      show (s.putURaw2 _ _ _ _ _).store = _
      rw [M.putURaw2_store]; exact hst
    · rw [hU, hn]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hr.t12.putX hk _ _, XRel.putK L2 hr.x hh32 h0 hk hv0 hv, PairRel.putURaw L2 hr.pair _ _ _ _⟩
    · rw [hU, hn]
  · rw [hn] at hpost
    simp only [↓reduceIte] at hpost
    obtain ⟨hfs, hok1, hfw⟩ := hpost
    have hb : s.store.resBit x.h = false := by rw [hst]; rw [hn] at hres; simpa using hres.symm
    have hfs' : freshStore s.store x.fx.V x.h = some st' := by rw [hst, ← hh]; exact hfs
    have hr1 : KRel L2 { s with store := st' } img'.us t1m t2m x.t p q :=
      hr.fresh (by rw [hst]; exact hsi.wf2) hfs' (by rw [hst]; exact hfw.2)
    have hd1 : (st'.decodeE x.h).isSome := by rw [decode_fresh hfs]; exact hd
    have hres1 := nres_eq_res hok1 hd1
    have hU := putU_eq_of (L := L2) (s := { s with store := st' }) (fe := x.fx.V) hk hov x.h x.v
      (nres img'.us x.h) (by rw [hres1, Bool.not_not])
    refine ⟨{ s with store := st' }, freshFor_clear hb hfs', ?_, ?_, hU⟩
    · rw [hU]
      split
      · split <;> rfl
      · rw [M.putURaw2_store]
    · rw [hU]
      cases hb1 : nres img'.us x.h
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hr1.t12.putX hk _ _, XRel.putK L2 hr1.x hh32 h0 hk hv0 hv, PairRel.putURaw L2 hr1.pair _ _ _ _⟩
      · simp only [↓reduceIte]
        split
        · exact hr1.putLRaw _ _ _
        · exact hr1

/-! ## Facts of the image at a key -/

theorem len5_of_isE {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hE : IsE st h)
    (hs : st.smallAt h = false) : h + 5 < img.us.length := by
  obtain ⟨n, hn⟩ := (IsE_def st h).mp hE
  have hsm := ConLecheX86.F2.Roots.t12_smallAt_of hn
  change st.nodes[h]?.map Entry.node = some (.e n) at hn
  cases he : st.nodes[h]? with
  | none => rw [he] at hn; cases hn
  | some ent =>
    rw [he] at hn
    have hent : ent.node = .e n := Option.some.inj hn
    have h1 := (hok.wf2.span h ent he).2
    have h2 := hok.wf2.top_le
    have h3 := hok.arena.len
    have h4 := e_words n
    rw [hent] at h1
    rw [hs] at hsm
    have h5 : (Node.e n).units = 2 * (Node.e n).words := by
      unfold Node.units; rw [← hsm]; rfl
    have h6 : (h : Nat) + (Node.e n).units ≤ st.top := h1
    have h7 : st.top ≤ st.cap := h2
    have h8 : img.us.length = st.cap := h3
    omega

/-- **The text's 12-byte test is the model's** at a live expression node. -/
theorem smallU_eq {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hE : IsE st h) :
    smallU img.us h = st.smallAt h := by
  obtain ⟨n, hn⟩ := (IsE_def st h).mp hE
  have hv : st.viewE? h = some n := by unfold Store.viewE?; rw [hn]
  rw [WcorePut.smallU_of_view hok hv, ConLecheX86.F2.Roots.t12_smallAt_of hn]

/-! ## The PAIR: `pm_put` -/

/-- The last step of `pm_put`: a lasting entry when both keys' bits are set, else a phase entry while an overlay is in
use. -/
theorem link_pm_fin {L2 : Lim2} {x : PairTwo.PutArgs} {s2 : RState} {t1m t2m : SideImg} {t : XImg} {st' : Store}
    {img' : StoreImg2} {x' : PairTwo.Two}
    (hr : KRel L2 s2 img'.us t1m t2m t x.x.p x.x.h) (hm : x.x.m = s2.second) (hst : s2.store = st') (hok : StoreImgOK2 st' img')
    (hda : (st'.decodeE x.a).isSome) (hdb : (st'.decodeE x.b).isSome) (hov : x.fx.ovl = 0#64 ↔ x.fx.V.ovl = [])
    (ha1 : 1 ≤ x.a) (ha32 : x.a < 2 ^ 32 - 1) (hb32 : x.b < 2 ^ 32) (haft : x.After img' x') :
    (s2.putB x.fx.V x.e x.a x.b x.r).store = st' ∧
      KRel L2 (s2.putB x.fx.V x.e x.a x.b x.r) img'.us t1m t2m t x'.p x'.h ∧ x'.m = (s2.putB x.fx.V x.e x.a x.b x.r).second := by
  have hresa : nres img'.us x.a = !s2.store.resBit x.a := by rw [hst]; exact nres_eq_res hok hda
  have hresb : nres img'.us x.b = !s2.store.resBit x.b := by rw [hst]; exact nres_eq_res hok hdb
  have hx : x.x = ⟨x.x.p, x.x.h, s2.second⟩ := by rw [← hm]
  unfold PairTwo.PutArgs.After at haft
  rw [hresa, hresb] at haft
  rw [M.putB_def]
  cases hbb : s2.store.resBit x.a && s2.store.resBit x.b
  · have h1 : ((!s2.store.resBit x.a) || !s2.store.resBit x.b) = true := by rw [← Bool.not_and, hbb]; rfl
    rw [ite_eq_left h1] at haft
    rw [ite_eq_right (by decide)]
    by_cases h0 : x.fx.ovl = 0#64
    · rw [ite_eq_left h0] at haft
      rw [haft, hov.mp h0, ite_eq_right (by decide)]
      exact ⟨hst, hr, hm⟩
    · have hne : (!x.fx.V.ovl.isEmpty) = true := by
        cases hl : x.fx.V.ovl with
        | nil => exact absurd (hov.mpr hl) h0
        | cons _ _ => rfl
      rw [ite_eq_right h0] at haft
      rw [ite_eq_left hne]
      rw [hx] at haft
      obtain ⟨h2, h3⟩ := hr.pair.put ha1 ha32 hb32 x.e true x.r (by unfold pairTag; simp only [ite_true]; omega) haft
      exact ⟨by rw [M.putPRaw_eq]; exact hst, ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.putPRaw hr.t12 _ _ _, hr.x.putPRaw _ _ _, h2⟩, h3⟩
  · have h1 : ((!s2.store.resBit x.a) || !s2.store.resBit x.b) = false := by rw [← Bool.not_and, hbb]; rfl
    rw [h1, ite_eq_right (by decide)] at haft
    rw [ite_eq_left rfl]
    rw [hx] at haft
    obtain ⟨h2, h3⟩ := hr.pair.put ha1 ha32 hb32 x.e false x.r (by unfold pairTag; simp) haft
    exact ⟨by rw [M.putBRaw_eq]; exact hst, ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.putBRaw hr.t12 _ _ _, hr.x.putBRaw _ _ _, h2⟩, h3⟩

/-- **`pm_put` is the model's PAIR put**: the refresh at
`a`; if `a`'s bit is then set, the refresh at `b`; then the put (both bits re-tested, a phase entry where one is
clear). -/
theorem link_pm_put {L2 : Lim2} {x : PairTwo.PutArgs} {s : RState} {t1m t2m : SideImg} {t : XImg} {st' : Store}
    {img' : StoreImg2} {x' : PairTwo.Two}
    (hr : KRel L2 s x.fx.img.us t1m t2m t x.x.p x.x.h) (hm : x.x.m = s.second) (hst : s.store = x.fx.st) (hok : TypePut.FreshOK x.fx)
    (ha : x.fx.h = x.a) (hdb : (x.fx.st.decodeE x.b).isSome) (ha1 : 1 ≤ x.a) (ha32 : x.a < 2 ^ 32 - 1)
    (hb32 : x.b < 2 ^ 32) (hpost : x.Post st' img') (haft : x.After img' x') :
    ∃ s1 s', s.freshFor x.fx.V x.a = some s1 ∧
      (if s1.store.resBit x.a = true then ∃ s2, s1.freshFor x.fx.V x.b = some s2 ∧ s' = s2.putB x.fx.V x.e x.a x.b x.r
       else s' = s1.putB x.fx.V x.e x.a x.b x.r) ∧ s'.store = st' ∧ KRel L2 s' img'.us t1m t2m t x'.p x'.h ∧ x'.m = s'.second := by
  obtain ⟨hsi, hda, hov, -⟩ := hok
  rw [ha] at hda
  have hresa := nres_eq_res hsi hda
  have hresb := nres_eq_res hsi hdb
  have hwf : s.store.WF2 := by rw [hst]; exact hsi.wf2
  unfold PairTwo.PutArgs.Post PmPut.Post at hpost
  dsimp only at hpost
  cases hna : nres x.fx.img.us x.a
  ·
    rw [hna] at hpost hresa
    simp only [Bool.false_eq_true, ↓reduceIte] at hpost
    have hba : s.store.resBit x.a = true := by rw [hst]; simpa using hresa.symm
    cases hnb : nres x.fx.img.us x.b
    · rw [hnb] at hpost hresb
      simp only [Bool.false_eq_true, ↓reduceIte] at hpost
      obtain ⟨rfl, rfl⟩ := hpost
      have hbb : s.store.resBit x.b = true := by rw [hst]; simpa using hresb.symm
      obtain ⟨h1, h2⟩ := link_pm_fin (x := x) hr hm hst hsi hda hdb hov ha1 ha32 hb32 haft
      exact ⟨s, s.putB x.fx.V x.e x.a x.b x.r, freshFor_set hba,
        by rw [if_pos hba]; exact ⟨s, freshFor_set hbb, rfl⟩, h1, h2⟩
    · rw [hnb] at hpost hresb
      simp only [↓reduceIte] at hpost
      obtain ⟨hfs, hok1, hfw⟩ := hpost
      have hbb : s.store.resBit x.b = false := by rw [hst]; simpa using hresb.symm
      have hfs' : freshStore s.store x.fx.V x.b = some st' := by rw [hst]; exact hfs
      have hr1 : KRel L2 { s with store := st' } img'.us t1m t2m t x.x.p x.x.h := hr.fresh hwf hfs' (by rw [hst]; exact hfw.2)
      have hna1 : nres img'.us x.a = false := FreshUse.nres_mono hfw hna
      obtain ⟨h1, h2⟩ := link_pm_fin (x := x) (s2 := { s with store := st' }) hr1 hm rfl hok1
        (by rw [decode_fresh hfs]; exact hda) (by rw [decode_fresh hfs]; exact hdb) hov ha1 ha32 hb32 haft
      exact ⟨s, _, freshFor_set hba,
        by rw [if_pos hba]; exact ⟨_, freshFor_clear hbb hfs', rfl⟩, h1, h2⟩
  ·
    rw [hna] at hpost hresa
    simp only [↓reduceIte] at hpost
    obtain ⟨st1, img1, ⟨hfs, hok1, hfw⟩, hrest⟩ := hpost
    have hba : s.store.resBit x.a = false := by rw [hst]; simpa using hresa.symm
    have hfs' : freshStore s.store x.fx.V x.a = some st1 := by rw [hst]; exact hfs
    have hr1 : KRel L2 { s with store := st1 } img1.us t1m t2m t x.x.p x.x.h := hr.fresh hwf hfs' (by rw [hst]; exact hfw.2)
    have hda1 : (st1.decodeE x.a).isSome := by rw [decode_fresh hfs]; exact hda
    have hdb1 : (st1.decodeE x.b).isSome := by rw [decode_fresh hfs]; exact hdb
    have hresa1 := nres_eq_res hok1 hda1
    have hresb1 := nres_eq_res hok1 hdb1
    have hs1 : s.freshFor x.fx.V x.a = some { s with store := st1 } := freshFor_clear hba hfs'
    cases hna1 : nres img1.us x.a
    ·
      rw [hna1] at hrest hresa1
      simp only [Bool.false_eq_true, ↓reduceIte] at hrest
      have hba1 : st1.resBit x.a = true := by simpa using hresa1.symm
      have hif : ({ s with store := st1 } : RState).store.resBit x.a = true := hba1
      cases hnb1 : nres img1.us x.b
      · rw [hnb1] at hrest hresb1
        simp only [Bool.false_eq_true, ↓reduceIte] at hrest
        obtain ⟨hs', hi'⟩ := hrest
        rw [hs', hi']
        rw [hi'] at haft
        have hbb1 : ({ s with store := st1 } : RState).store.resBit x.b = true := by simpa using hresb1.symm
        obtain ⟨h1, h2⟩ := link_pm_fin (x := x) (s2 := { s with store := st1 }) hr1 hm rfl hok1 hda1 hdb1 hov ha1 ha32 hb32 haft
        exact ⟨_, _, hs1, by rw [if_pos hif]; exact ⟨_, freshFor_set hbb1, rfl⟩, h1, h2⟩
      · rw [hnb1] at hrest hresb1
        simp only [↓reduceIte] at hrest
        obtain ⟨hfs2, hok2, hfw2⟩ := hrest
        have hbb1 : ({ s with store := st1 } : RState).store.resBit x.b = false := by simpa using hresb1.symm
        have hr2 : KRel L2 { s with store := st' } img'.us t1m t2m t x.x.p x.x.h :=
          hr1.fresh (s := { s with store := st1 }) hok1.wf2 hfs2 hfw2.2
        have hna2 : nres img'.us x.a = false := FreshUse.nres_mono hfw2 hna1
        obtain ⟨h1, h2⟩ := link_pm_fin (x := x) (s2 := { s with store := st' }) hr2 hm rfl hok2
          (by rw [decode_fresh hfs2]; exact hda1) (by rw [decode_fresh hfs2]; exact hdb1) hov ha1 ha32 hb32 haft
        exact ⟨_, _, hs1, by rw [if_pos hif]; exact ⟨_, freshFor_clear hbb1 hfs2, rfl⟩, h1, h2⟩
    ·
      rw [hna1] at hrest hresa1
      simp only [↓reduceIte] at hrest
      obtain ⟨hs', hi'⟩ := hrest
      rw [hs', hi']
      rw [hi'] at haft
      have hba1 : ({ s with store := st1 } : RState).store.resBit x.a = false := by simpa using hresa1.symm
      obtain ⟨h1, h2⟩ := link_pm_fin (x := x) (s2 := { s with store := st1 }) hr1 hm rfl hok1 hda1 hdb1 hov ha1 ha32 hb32 haft
      exact ⟨_, _, hs1, by rw [if_neg (by rw [hba1]; decide)], h1, h2⟩

/-! ## The gets -/

theorem link_wcore_get {L2 : Lim2} {s : RState} {t1m : SideImg} {x : WcoreGet.Args}
    (hrt : T12Rel L2 s x.us t1m x.t2) (hrx : XRel s x.xt) (hE : IsE s.store x.h) (hfv : isFv s.store x.h = false)
    (hsm : smallU x.us x.h = s.store.smallAt x.h) (hh : x.h < 2 ^ 32) {fe : EnvV}
    (hn : x.n = 0 ↔ fe.ovl.isEmpty = true)
    (hl : x.l.get (Slot.whnfCore.sid x.e) x.h = (s.getL (Slot.whnfCore.sid x.e) x.h).getD 0)
    (h6 : s.getL (Slot.whnfCore.sid x.e) x.h ≠ some 0) :
    dec32 (WcoreGet.res x) =
      (s.getU x.e .whnfCore x.h).or (if !fe.ovl.isEmpty then s.getL (Slot.whnfCore.sid x.e) x.h else none) := by
  unfold WcoreGet.res
  cases he : x.e
  · rw [he] at hl h6
    rw [ite_eq_right (by decide)]
    have hp : dec32 (WcoreGet.plain x) = s.getU false .whnfCore x.h := by
      unfold WcoreGet.plain
      cases hs : s.store.smallAt x.h
      · rw [if_neg (by rw [hsm, hs]; decide)]
        exact ConLecheX86.F2.Roots.Prove.Kept.T12Rel.wcore_getU hrt hE hs hfv
      · rw [if_pos (by rw [hsm, hs])]
        exact ConLecheX86.F2.Roots.Prove.Kept.T12Rel.wcore_getM hrt hs
    rw [← hp]
    exact phase_tie (a := WcoreGet.plain x) (c := if x.n = 0 then 0 else x.l.get 7 x.h)
      (b := fe.ovl.isEmpty) (L := s.getL 7 x.h) (fun hb => ite_eq_left (hn.mpr hb))
      (fun hb => by
        rw [ite_eq_right (show ¬ x.n = 0 from fun h0 => by rw [hn.mp h0] at hb; cases hb)]
        exact hl) h6
  · rw [he] at hl h6
    rw [ite_eq_left rfl]
    exact hrx.ans (fe := fe) (f := 2) (k := 2) hh rfl hn hl h6

/-- **T1's plain read is the model's lasting kept type** at the plain tower. -/
theorem plain_getU {L2 : Lim2} {s : RState} {t2m : SideImg} {x : TypeGet.Args}
    (hrt : T12Rel L2 s x.us x.t1 t2m) (hE : IsE s.store x.h) (hsm : smallU x.us x.h = s.store.smallAt x.h) :
    dec32 (TypeGet.plain x) = s.getU false .infer x.h := by
  unfold TypeGet.plain
  cases hs : s.store.smallAt x.h
  · rw [if_neg (by rw [hsm, hs]; decide)]
    exact ConLecheX86.F2.Roots.Prove.Kept.T12Rel.type_getU hrt hE hs
  · rw [if_pos (by rw [hsm, hs])]
    exact ConLecheX86.F2.Roots.Prove.Kept.T12Rel.type_getM hrt hs

theorem link_type_get {L2 : Lim2} {s : RState} {t2m : SideImg} {x : TypeGet.Args}
    (hrt : T12Rel L2 s x.us x.t1 t2m) (hrx : XRel s x.xt) (hE : IsE s.store x.h)
    (hsm : smallU x.us x.h = s.store.smallAt x.h) (hh : x.h < 2 ^ 32) {fe : EnvV}
    (hn : x.n = 0 ↔ fe.ovl.isEmpty = true)
    (hl : x.l.get (Slot.infer.sid x.e) x.h = (s.getL (Slot.infer.sid x.e) x.h).getD 0)
    (h6 : s.getL (Slot.infer.sid x.e) x.h ≠ some 0) :
    dec32 (TypeGet.res x) =
      (s.getU x.e .infer x.h).or (if !fe.ovl.isEmpty then s.getL (Slot.infer.sid x.e) x.h else none) := by
  unfold TypeGet.res
  cases he : x.e
  · rw [he] at hl h6
    rw [ite_eq_right (by decide)]
    have hp : dec32 (TypeGet.plain x) = s.getU false .infer x.h := by
      unfold TypeGet.plain
      cases hs : s.store.smallAt x.h
      · rw [if_neg (by rw [hsm, hs]; decide)]
        exact ConLecheX86.F2.Roots.Prove.Kept.T12Rel.type_getU hrt hE hs
      · rw [if_pos (by rw [hsm, hs])]
        exact ConLecheX86.F2.Roots.Prove.Kept.T12Rel.type_getM hrt hs
    rw [← hp]
    exact phase_tie (a := TypeGet.plain x) (c := if x.n = 0 then 0 else x.l.get 6 x.h)
      (b := fe.ovl.isEmpty) (L := s.getL 6 x.h) (fun hb => ite_eq_left (hn.mpr hb))
      (fun hb => by
        rw [ite_eq_right (show ¬ x.n = 0 from fun h0 => by rw [hn.mp h0] at hb; cases hb)]
        exact hl) h6
  · rw [he] at hl h6
    rw [ite_eq_left rfl]
    exact hrx.ans (fe := fe) (f := 3) (k := 4) hh rfl hn hl h6

end ConLecheX86.F2.Prove.Kept
