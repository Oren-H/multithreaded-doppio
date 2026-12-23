import ConLecheX86.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.M3k.Fresh
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Compose.LinkF8.Ct

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept (ctyRead cvalRead)
open ConLecheX86.Prove.Kept (dec32 dec32_some IsE IsE_def)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords FreshW)
open ConLecheX86.Prove.Kept.Fresh (freshStore)

namespace ConLecheX86.F2.Compose.LinkF8.Ct

/-! ## Const nodes -/

def IsC (st : Store) (h : Nat) : Prop := ∃ n us, st.node? h = some (.e (.const n us))

/-- The R set of the store does not change which handles are const nodes. -/
theorem IsC_res {st : Store} (r : HSet) (h : Nat) : IsC { st with res := r } h ↔ IsC st h := Iff.rfl

private theorem entry_of {st : Store} {h : Nat} {v : Node} (hv : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  change st.nodes[h]?.map Entry.node = some v at hv
  cases he : st.nodes[h]? with
  | none => rw [he] at hv; cases hv
  | some ent => rw [he] at hv; exact ⟨ent, rfl, Option.some.inj hv⟩

theorem units_const (n us : Handle) : (Node.e (.const n us)).units = 8 := rfl

/-- **Two const nodes of a `WF2` store are 8 units apart.** -/
theorem const_apart {st : Store} (hwf : st.WF2) {h h' : Nat} (hC : IsC st h) (hC' : IsC st h') (hne : h ≠ h') :
    h + 8 ≤ h' ∨ h' + 8 ≤ h := by
  obtain ⟨n, us, hn⟩ := hC
  obtain ⟨n', us', hn'⟩ := hC'
  obtain ⟨e, he, hen⟩ := entry_of hn
  obtain ⟨e', he', hen'⟩ := entry_of hn'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · left
    have h4 := hwf.apart h e h' e' he he' hlt
    rw [hen, units_const] at h4
    exact h4
  · right
    have h4 := hwf.apart h' e' h e he' he hlt
    rw [hen', units_const] at h4
    exact h4

/-- No node starts inside a const node of a `WF2` store (units `h + 1` .. `h + 7`). -/
theorem no_node_in {st : Store} (hwf : st.WF2) {h : Nat} (hC : IsC st h) {i : Nat} (hi1 : 1 ≤ i) (hi : i < 8) :
    st.node? (h + i) = none := by
  obtain ⟨n, us, hn⟩ := hC
  obtain ⟨e, he, hen⟩ := entry_of hn
  change st.nodes[h + i]?.map Entry.node = none
  cases he3 : st.nodes[h + i]? with
  | none => rfl
  | some ent3 =>
    have hlt : (h : Nat) < h + i := by omega
    have h4 := hwf.apart h e (h + i) ent3 he he3 hlt
    rw [hen, units_const] at h4
    have h5 : (h : Nat) + 8 ≤ h + i := h4
    omega

theorem no_node_at3 {st : Store} (hwf : st.WF2) {h : Nat} (hC : IsC st h) :
    st.node? (h + 6) = none ∧ st.node? (h + 7) = none :=
  ⟨no_node_in hwf hC (by decide) (by decide), no_node_in hwf hC (by decide) (by decide)⟩

/-! ## The units of T8 / T9 -/

private theorem getD_set_other {l : List (BitVec 32)} {i j : Nat} (v : BitVec 32) (h : i ≠ j) :
    (l.set i v).getD j 0#32 = l.getD j 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

private theorem getD_set_self {l : List (BitVec 32)} {i : Nat} (v : BitVec 32) (h : i < l.length) :
    (l.set i v).getD i 0#32 = v := by
  simp [List.getD_eq_getElem?_getD, h]

theorem ctyRead_fld (us : List (BitVec 32)) (k : Nat) : ctyRead us k = (us.getD (k + 6) 0#32).toNat := rfl

theorem cvalRead_fld (us : List (BitVec 32)) (k : Nat) : cvalRead us k = (us.getD (k + 7) 0#32).toNat := rfl

theorem ctyRead_put3_0 {us : List (BitVec 32)} {h : Nat} (v : Nat) (hl : h + 7 < us.length) :
    ctyRead (ConLecheX86.F2.Prove.Kept.CtPut.put3 0 us h v) h = v % 2 ^ 32 := by
  rw [ctyRead_fld, ConLecheX86.F2.Prove.Kept.CtPut.put3_def, show h + 6 + 0 / 4 = h + 6 by omega,
    getD_set_self _ (by omega), BitVec.toNat_ofNat]

theorem cvalRead_put3_0 {us : List (BitVec 32)} {h : Nat} (v : Nat) (_hl : h + 7 < us.length) :
    cvalRead (ConLecheX86.F2.Prove.Kept.CtPut.put3 0 us h v) h = cvalRead us h := by
  rw [cvalRead_fld, cvalRead_fld, ConLecheX86.F2.Prove.Kept.CtPut.put3_def, getD_set_other _ (by omega)]

theorem ctyRead_put3_4 {us : List (BitVec 32)} {h : Nat} (v : Nat) (_hl : h + 7 < us.length) :
    ctyRead (ConLecheX86.F2.Prove.Kept.CtPut.put3 4 us h v) h = ctyRead us h := by
  rw [ctyRead_fld, ctyRead_fld, ConLecheX86.F2.Prove.Kept.CtPut.put3_def, getD_set_other _ (by omega)]

theorem cvalRead_put3_4 {us : List (BitVec 32)} {h : Nat} (v : Nat) (hl : h + 7 < us.length) :
    cvalRead (ConLecheX86.F2.Prove.Kept.CtPut.put3 4 us h v) h = v % 2 ^ 32 := by
  rw [cvalRead_fld, ConLecheX86.F2.Prove.Kept.CtPut.put3_def, show h + 6 + 4 / 4 = h + 7 by omega,
    getD_set_self _ hl, BitVec.toNat_ofNat]

/-- **The write `put3 o` leaves every other unit**. -/
theorem put3_other {o : Nat} {us : List (BitVec 32)} {h j : Nat} (v : Nat) (hj : j ≠ h + 6 + o / 4) :
    (ConLecheX86.F2.Prove.Kept.CtPut.put3 o us h v).getD j 0#32 = us.getD j 0#32 := by
  rw [ConLecheX86.F2.Prove.Kept.CtPut.put3_def]; exact getD_set_other _ (Ne.symm hj)

theorem ctyRead_put3_other {o : Nat} {us : List (BitVec 32)} {h h' : Nat} (v : Nat) (hh : h' + 6 ≠ h + 6 + o / 4) :
    ctyRead (ConLecheX86.F2.Prove.Kept.CtPut.put3 o us h v) h' = ctyRead us h' := by
  rw [ctyRead_fld, ctyRead_fld, put3_other v hh]

/-- T9 at `h'` after a write elsewhere (the unit inequality, as `ctyRead_put3_other`). -/
theorem cvalRead_put3_other {o : Nat} {us : List (BitVec 32)} {h h' : Nat} (v : Nat) (hh : h' + 7 ≠ h + 6 + o / 4) :
    cvalRead (ConLecheX86.F2.Prove.Kept.CtPut.put3 o us h v) h' = cvalRead us h' := by
  rw [cvalRead_fld, cvalRead_fld, put3_other v hh]

/-! ## The relation -/

structure CtRel (s : RState) (us : List (BitVec 32)) : Prop where
  ty : ∀ h, IsC s.store h → s.constTy.get? h = dec32 (ctyRead us h)
  val : ∀ h, IsC s.store h → s.constVal.get? h = dec32 (cvalRead us h)
  tydom : ∀ h, (s.constTy.get? h).isSome → IsC s.store h
  valdom : ∀ h, (s.constVal.get? h).isSome → IsC s.store h

/-! ## The model's puts as pure steps -/

/-- `putConstTy`'s step: the write only on a set R bit. -/
def ctPutS (s : RState) (k v : Handle) : RState :=
  if s.store.resBit k then { s with constTy := s.constTy.put k v } else s

/-- `putConstVal`'s step. -/
def cvPutS (s : RState) (k v : Handle) : RState :=
  if s.store.resBit k then { s with constVal := s.constVal.put k v } else s

/-! ## The relation through the writes and the refresh -/

theorem CtRel.putTy {s : RState} {us : List (BitVec 32)} (hr : CtRel s us) {h : Handle} (hC : IsC s.store h)
    (hl : h + 7 < us.length) {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 32) (hwf : s.store.WF2) :
    CtRel { s with constTy := s.constTy.put h v } (ConLecheX86.F2.Prove.Kept.CtPut.put3 0 us h v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h' hC'
    show (s.constTy.put h v).get? h' = _
    rw [ConLecheX86.Prove.Kept.M.get?_put]
    by_cases hh : h = h'
    · subst hh; rw [ite_eq_left rfl, ctyRead_put3_0 v hl, dec32_some hv0 hv]
    · have hh' : @Ne Nat h h' := hh
      rw [ite_eq_right hh, ctyRead_put3_other (o := 0) (h := h) (h' := h') v (by omega)]; exact hr.ty h' hC'
  · intro h' hC'
    show s.constVal.get? h' = _
    by_cases hh : h = h'
    · subst hh; rw [cvalRead_put3_0 v hl]; exact hr.val h hC'
    · have ha := const_apart hwf hC hC' hh
      rw [cvalRead_put3_other (o := 0) (h := h) (h' := h') v (by omega)]; exact hr.val h' hC'
  · intro h' hs
    change ((s.constTy.put h v).get? h').isSome = true at hs
    rw [ConLecheX86.Prove.Kept.M.get?_put] at hs
    by_cases hh : h = h'
    · subst hh; exact hC
    · rw [ite_eq_right hh] at hs; exact hr.tydom h' hs
  · exact hr.valdom

/-- **T9 after `kr_ctval_put`'s write is the model's `constVal` put.** `hwf` as in `CtRel.putTy` (the write at
unit `h + 7` is T8's unit of `h + 1`). -/
theorem CtRel.putVal {s : RState} {us : List (BitVec 32)} (hr : CtRel s us) {h : Handle} (hC : IsC s.store h)
    (hl : h + 7 < us.length) {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 32) (hwf : s.store.WF2) :
    CtRel { s with constVal := s.constVal.put h v } (ConLecheX86.F2.Prove.Kept.CtPut.put3 4 us h v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h' hC'
    show s.constTy.get? h' = _
    by_cases hh : h = h'
    · subst hh; rw [ctyRead_put3_4 v hl]; exact hr.ty h hC'
    · have ha := const_apart hwf hC hC' hh
      rw [ctyRead_put3_other (o := 4) (h := h) (h' := h') v (by omega)]; exact hr.ty h' hC'
  · intro h' hC'
    show (s.constVal.put h v).get? h' = _
    rw [ConLecheX86.Prove.Kept.M.get?_put]
    by_cases hh : h = h'
    · subst hh; rw [ite_eq_left rfl, cvalRead_put3_4 v hl, dec32_some hv0 hv]
    · have hh' : @Ne Nat h h' := hh
      rw [ite_eq_right hh, cvalRead_put3_other (o := 4) (h := h) (h' := h') v (by omega)]; exact hr.val h' hC'
  · exact hr.tydom
  · intro h' hs
    change ((s.constVal.put h v).get? h').isSome = true at hs
    rw [ConLecheX86.Prove.Kept.M.get?_put] at hs
    by_cases hh : h = h'
    · subst hh; exact hC
    · rw [ite_eq_right hh] at hs; exact hr.valdom h' hs

theorem CtRel.fresh {s : RState} {us : List (BitVec 32)} (hr : CtRel s us) (hwf : s.store.WF2) {st' : Store}
    (hst : st' = { s.store with res := st'.res }) {us' : List (BitVec 32)} (hw : FreshW s.store us us') :
    CtRel { s with store := st' } us' := by
  have hC : ∀ h', IsC st' h' ↔ IsC s.store h' := by
    intro h'; rw [hst]; exact IsC_res _ h'
  have hword6 : ∀ h', IsC s.store h' → us'.getD (h' + 6) 0#32 = us.getD (h' + 6) 0#32 := by
    intro h' hC'
    rcases hw.2 (h' + 6) with heq | ⟨hn, -⟩
    · exact heq
    · rw [(no_node_at3 hwf hC').1] at hn; cases hn
  have hword7 : ∀ h', IsC s.store h' → us'.getD (h' + 7) 0#32 = us.getD (h' + 7) 0#32 := by
    intro h' hC'
    rcases hw.2 (h' + 7) with heq | ⟨hn, -⟩
    · exact heq
    · rw [(no_node_at3 hwf hC').2] at hn; cases hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h' hC'
    have hC'' := (hC h').mp hC'
    show s.constTy.get? h' = _
    rw [ctyRead_fld, hword6 h' hC'']; exact hr.ty h' hC''
  · intro h' hC'
    have hC'' := (hC h').mp hC'
    show s.constVal.get? h' = _
    rw [cvalRead_fld, hword7 h' hC'']; exact hr.val h' hC''
  · intro h' hs; exact (hC h').mpr (hr.tydom h' hs)
  · intro h' hs; exact (hC h').mpr (hr.valdom h' hs)

/-! ## The R bit -/

/-- **The machine's F_NRES bit is the model's R bit negated**. -/
theorem nres_eq_res {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeE h).isSome) : ConLecheX86.F2.Prove.Kept.CtPut.nresW img.us h = !st.resBit h := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hd
  obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Kept.Fresh.nodes_of_viewE hv
  have hn := (hok.arena.node h ent hent).1.nres
  have hf : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 10 1 = (img.us.getD h 0#32).toNat / 1024 % 2 := by
    have e : (hdrAt img.us h).toNat = (img.us.getD h 0#32).toNat := by
      show ((img.us.getD h 0#32).setWidth 64).toNat = _
      have hlt := (img.us.getD h 0#32).isLt
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    show (hdrAt img.us h).toNat / 2 ^ 10 % 2 ^ 1 = _
    rw [e]
  rw [hf] at hn
  show ((img.us.getD h 0#32).toNat / 1024 % 2 == 1) = _
  have h2 := Nat.mod_lt ((img.us.getD h 0#32).toNat / 1024) (show 0 < 2 by decide)
  cases hr : st.resBit h
  · rw [hr] at hn
    have h1 : (img.us.getD h 0#32).toNat / 1024 % 2 = 1 := by simpa using hn
    rw [h1]; rfl
  · rw [hr] at hn
    have h1 : ¬ (img.us.getD h 0#32).toNat / 1024 % 2 = 1 := by simpa using hn
    have h0 : (img.us.getD h 0#32).toNat / 1024 % 2 = 0 := by omega
    rw [h0]; rfl

/-! ## The puts: `kr_ctty_put` / `kr_ctval_put` are the model's `putConstTyF` / `putConstValF` -/

theorem link_ctty_put {x : ConLecheX86.F2.Prove.Kept.CtPut.Args} {s : RState} {st' : Store} {img' : StoreImg2}
    (hr : CtRel s x.fx.img.us) (hst : s.store = x.fx.st) (hok : ConLecheX86.F2.Prove.Kept.CtPut.FreshOK x.fx)
    (hh : x.fx.h = x.h) (hC : IsC s.store x.h) (hl : x.h + 7 < x.fx.img.us.length) (hv0 : x.v ≠ 0)
    (hv : x.v < 2 ^ 32) (hpost : ConLecheX86.F2.Prove.Kept.CtPut.Post 0 x st' img') :
    ∃ s1, s.freshFor x.fx.V x.h = some s1 ∧ (ctPutS s1 x.h x.v).store = st' ∧
      CtRel (ctPutS s1 x.h x.v) img'.us := by
  obtain ⟨hsi, hd, -⟩ := hok
  rw [hh] at hd
  have hres := nres_eq_res hsi hd
  unfold ConLecheX86.F2.Prove.Kept.CtPut.Post at hpost
  cases hn : ConLecheX86.F2.Prove.Kept.CtPut.nresW x.fx.img.us x.h
  ·
    rw [hn] at hpost
    simp only [Bool.false_eq_true, ↓reduceIte] at hpost
    obtain ⟨rfl, rfl⟩ := hpost
    have hb : s.store.resBit x.h = true := by rw [hst]; rw [hn] at hres; simpa using hres.symm
    refine ⟨s, ConLecheX86.Prove.Kept.freshFor_set hb, ?_, ?_⟩
    · unfold ctPutS; rw [if_pos hb]; exact hst
    · unfold ctPutS; rw [if_pos hb]; exact hr.putTy hC hl hv0 hv (by rw [hst]; exact hsi.wf2)
  ·
    rw [hn] at hpost
    simp only [↓reduceIte] at hpost
    obtain ⟨img1, hfs, hok1, hfw, himg⟩ := hpost
    have hb : s.store.resBit x.h = false := by rw [hst]; rw [hn] at hres; simpa using hres.symm
    have hfs' : freshStore s.store x.fx.V x.h = some st' := by rw [hst, ← hh]; exact hfs
    refine ⟨{ s with store := st' }, ConLecheX86.Prove.Kept.freshFor_clear hb hfs', ?_, ?_⟩
    · unfold ctPutS; split <;> rfl
    · have hr1 : CtRel { s with store := st' } img1.us :=
        hr.fresh (by rw [hst]; exact hsi.wf2) (ConLecheX86.Prove.Kept.Fresh.freshStore_res hfs')
          (by rw [hst]; exact hfw.2)
      have hd1 : (st'.decodeE x.h).isSome := by rw [ConLecheX86.Prove.Kept.decode_fresh hfs]; exact hd
      have hres1 := nres_eq_res hok1 hd1
      have hC1 : IsC st' x.h := by rw [ConLecheX86.Prove.Kept.Fresh.freshStore_res hfs']; exact hC
      unfold ctPutS
      show CtRel (if st'.resBit x.h = true then _ else _) img'.us
      cases hb1 : st'.resBit x.h
      · rw [hb1] at hres1
        have hn1 : ConLecheX86.F2.Prove.Kept.CtPut.nresW img1.us x.h = true := by rw [hres1]; rfl
        rw [if_neg (by decide), himg, if_pos hn1]
        exact hr1
      · rw [hb1] at hres1
        have hn1 : ConLecheX86.F2.Prove.Kept.CtPut.nresW img1.us x.h = false := by rw [hres1]; rfl
        rw [if_pos rfl, himg, if_neg (by rw [hn1]; decide)]
        have hl1 : x.h + 7 < img1.us.length := by rw [hfw.2.1]; exact hl
        exact hr1.putTy hC1 hl1 hv0 hv hok1.wf2

/-- **`kr_ctval_put` is the model's `constVal` put with the refresh** (`putConstValF fe`), as `link_ctty_put`. -/
theorem link_ctval_put {x : ConLecheX86.F2.Prove.Kept.CtPut.Args} {s : RState} {st' : Store} {img' : StoreImg2}
    (hr : CtRel s x.fx.img.us) (hst : s.store = x.fx.st) (hok : ConLecheX86.F2.Prove.Kept.CtPut.FreshOK x.fx)
    (hh : x.fx.h = x.h) (hC : IsC s.store x.h) (hl : x.h + 7 < x.fx.img.us.length) (hv0 : x.v ≠ 0)
    (hv : x.v < 2 ^ 32) (hpost : ConLecheX86.F2.Prove.Kept.CtPut.Post 4 x st' img') :
    ∃ s1, s.freshFor x.fx.V x.h = some s1 ∧ (cvPutS s1 x.h x.v).store = st' ∧
      CtRel (cvPutS s1 x.h x.v) img'.us := by
  obtain ⟨hsi, hd, -⟩ := hok
  rw [hh] at hd
  have hres := nres_eq_res hsi hd
  unfold ConLecheX86.F2.Prove.Kept.CtPut.Post at hpost
  cases hn : ConLecheX86.F2.Prove.Kept.CtPut.nresW x.fx.img.us x.h
  · rw [hn] at hpost
    simp only [Bool.false_eq_true, ↓reduceIte] at hpost
    obtain ⟨rfl, rfl⟩ := hpost
    have hb : s.store.resBit x.h = true := by rw [hst]; rw [hn] at hres; simpa using hres.symm
    refine ⟨s, ConLecheX86.Prove.Kept.freshFor_set hb, ?_, ?_⟩
    · unfold cvPutS; rw [if_pos hb]; exact hst
    · unfold cvPutS; rw [if_pos hb]; exact hr.putVal hC hl hv0 hv (by rw [hst]; exact hsi.wf2)
  · rw [hn] at hpost
    simp only [↓reduceIte] at hpost
    obtain ⟨img1, hfs, hok1, hfw, himg⟩ := hpost
    have hb : s.store.resBit x.h = false := by rw [hst]; rw [hn] at hres; simpa using hres.symm
    have hfs' : freshStore s.store x.fx.V x.h = some st' := by rw [hst, ← hh]; exact hfs
    refine ⟨{ s with store := st' }, ConLecheX86.Prove.Kept.freshFor_clear hb hfs', ?_, ?_⟩
    · unfold cvPutS; split <;> rfl
    · have hr1 : CtRel { s with store := st' } img1.us :=
        hr.fresh (by rw [hst]; exact hsi.wf2) (ConLecheX86.Prove.Kept.Fresh.freshStore_res hfs')
          (by rw [hst]; exact hfw.2)
      have hd1 : (st'.decodeE x.h).isSome := by rw [ConLecheX86.Prove.Kept.decode_fresh hfs]; exact hd
      have hres1 := nres_eq_res hok1 hd1
      have hC1 : IsC st' x.h := by rw [ConLecheX86.Prove.Kept.Fresh.freshStore_res hfs']; exact hC
      unfold cvPutS
      show CtRel (if st'.resBit x.h = true then _ else _) img'.us
      cases hb1 : st'.resBit x.h
      · rw [hb1] at hres1
        have hn1 : ConLecheX86.F2.Prove.Kept.CtPut.nresW img1.us x.h = true := by rw [hres1]; rfl
        rw [if_neg (by decide), himg, if_pos hn1]
        exact hr1
      · rw [hb1] at hres1
        have hn1 : ConLecheX86.F2.Prove.Kept.CtPut.nresW img1.us x.h = false := by rw [hres1]; rfl
        rw [if_pos rfl, himg, if_neg (by rw [hn1]; decide)]
        have hl1 : x.h + 7 < img1.us.length := by rw [hfw.2.1]; exact hl
        exact hr1.putVal hC1 hl1 hv0 hv hok1.wf2

theorem t89_iff {s : RState} {us : List (BitVec 32)} :
    ConLecheX86.F2.Prove.View.T89Rel s us ↔ CtRel s us := by
  constructor
  · intro h
    exact ⟨fun h' hC => by rw [ctyRead_fld]; exact h.ty h' hC, fun h' hC => by rw [cvalRead_fld]; exact h.val h' hC,
      h.tydom, h.valdom⟩
  · intro h
    exact ⟨fun h' hC => by rw [h.ty h' hC, ctyRead_fld], fun h' hC => by rw [h.val h' hC, cvalRead_fld],
      h.tydom, h.valdom⟩

/-- **`kr_ctty_put` is the model's `putConstTyF`**, over `T89Rel`. -/
theorem link_ctty_put_t89 {x : ConLecheX86.F2.Prove.Kept.CtPut.Args} {s : RState} {st' : Store}
    {img' : StoreImg2} (hr : ConLecheX86.F2.Prove.View.T89Rel s x.fx.img.us) (hst : s.store = x.fx.st)
    (hok : ConLecheX86.F2.Prove.Kept.CtPut.FreshOK x.fx) (hh : x.fx.h = x.h)
    (hC : ConLecheX86.Prove.View.IsConstN s.store x.h) (hl : x.h + 7 < x.fx.img.us.length) (hv0 : x.v ≠ 0)
    (hv : x.v < 2 ^ 32) (hpost : ConLecheX86.F2.Prove.Kept.CtPut.Post 0 x st' img') :
    ∃ s1, s.freshFor x.fx.V x.h = some s1 ∧ (ctPutS s1 x.h x.v).store = st' ∧
      ConLecheX86.F2.Prove.View.T89Rel (ctPutS s1 x.h x.v) img'.us := by
  obtain ⟨s1, h1, h2, h3⟩ := link_ctty_put (t89_iff.mp hr) hst hok hh hC hl hv0 hv hpost
  exact ⟨s1, h1, h2, t89_iff.mpr h3⟩

/-- **`kr_ctval_put` is the model's `putConstValF`**, over `T89Rel`. -/
theorem link_ctval_put_t89 {x : ConLecheX86.F2.Prove.Kept.CtPut.Args} {s : RState} {st' : Store}
    {img' : StoreImg2} (hr : ConLecheX86.F2.Prove.View.T89Rel s x.fx.img.us) (hst : s.store = x.fx.st)
    (hok : ConLecheX86.F2.Prove.Kept.CtPut.FreshOK x.fx) (hh : x.fx.h = x.h)
    (hC : ConLecheX86.Prove.View.IsConstN s.store x.h) (hl : x.h + 7 < x.fx.img.us.length) (hv0 : x.v ≠ 0)
    (hv : x.v < 2 ^ 32) (hpost : ConLecheX86.F2.Prove.Kept.CtPut.Post 4 x st' img') :
    ∃ s1, s.freshFor x.fx.V x.h = some s1 ∧ (cvPutS s1 x.h x.v).store = st' ∧
      ConLecheX86.F2.Prove.View.T89Rel (cvPutS s1 x.h x.v) img'.us := by
  obtain ⟨s1, h1, h2, h3⟩ := link_ctval_put (t89_iff.mp hr) hst hok hh hC hl hv0 hv hpost
  exact ⟨s1, h1, h2, t89_iff.mpr h3⟩

end ConLecheX86.F2.Compose.LinkF8.Ct
