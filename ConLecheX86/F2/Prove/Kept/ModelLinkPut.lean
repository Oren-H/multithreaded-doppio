import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.Kept.SideViewPut
import ConLecheX86.F2.Prove.Kept.TypeBit
import ConLecheX86.F2.Prove.Kept.TypePutCJ

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords FreshW)

namespace ConLecheX86.F2.Prove.Kept

open ConLecheX86.Prove.Kept

/-! ## The plain writes -/

/-- **T1 after `kr_type_put`'s plain write**: unit `h + 4` of a node that is not 12 bytes, T1M's put of a
12-byte node; the model's `putURaw2 L2 false .infer`. -/
theorem KRel.putT1 {L2 : Lim2} {s : RState} {us : List (BitVec 32)} {t1m t2m : SideImg} {t : XImg} {p : PairImg} {q : PairHome.HImg}
    (hr : KRel L2 s us t1m t2m t p q) (hwf : s.store.WF2) {h : Nat} (hE : IsE s.store h)
    (hsm : smallU us h = s.store.smallAt h) (hl : s.store.smallAt h = false → h + 4 < us.length)
    (hh : h < 2 ^ 32) {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 32) :
    KRel L2 (s.putURaw2 L2 false .infer h v) (if smallU us h then us else putT1 us h v)
      (if smallU us h then sidePut t1m h v else t1m) t2m t p q := by
  have hx := XRel.putT L2 hr.x .infer (Or.inl rfl) h v
  have hp := PairRel.putURaw L2 hr.pair false .infer h v
  cases hs : s.store.smallAt h
  · rw [hsm, hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.putT1U hr.t12 hwf hE hs (hl hs) hv0 hv, hx, hp⟩
  · rw [hsm, hs]
    simp only [↓reduceIte]
    have h2 := two_le_of_isE hwf hE
    obtain ⟨hside, hcnt, hlim⟩ := SideViewPut.sideView_put (st := s.store) (tm := s.t1) (lim := L2.t1)
      hr.t12.side1 hr.t12.cnt1 hr.t12.lim1 hs (by omega) hh hv0 hv
    exact ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.putT1M hr.t12 hE hs hside hcnt hlim (hr.t12.t1ok.put hh hside.ok), hx, hp⟩

/-- **T2 after `kr_wcore_put`'s plain write**: unit `h + 5`, or T2M's put of a 12-byte node; the model's
`putURaw2 L2 false .whnfCore`. -/
theorem KRel.putT2 {L2 : Lim2} {s : RState} {us : List (BitVec 32)} {t1m t2m : SideImg} {t : XImg} {p : PairImg} {q : PairHome.HImg}
    (hr : KRel L2 s us t1m t2m t p q) (hwf : s.store.WF2) {h : Nat} (hE : IsE s.store h) (hfv : isFv s.store h = false)
    (hsm : smallU us h = s.store.smallAt h) (hl : s.store.smallAt h = false → h + 5 < us.length)
    (hh : h < 2 ^ 32) {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 32) :
    KRel L2 (s.putURaw2 L2 false .whnfCore h v) (if smallU us h then us else putT2 us h v) t1m
      (if smallU us h then sidePut t2m h v else t2m) t p q := by
  have hx := XRel.putT L2 hr.x .whnfCore (Or.inr rfl) h v
  have hp := PairRel.putURaw L2 hr.pair false .whnfCore h v
  cases hs : s.store.smallAt h
  · rw [hsm, hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.putT2U hr.t12 hwf hE hs hfv (hl hs) hv0 hv, hx, hp⟩
  · rw [hsm, hs]
    simp only [↓reduceIte]
    have h2 := two_le_of_isE hwf hE
    obtain ⟨hside, hcnt, hlim⟩ := SideViewPut.sideView_put (st := s.store) (tm := s.t2) (lim := L2.t2)
      hr.t12.side2 hr.t12.cnt2 hr.t12.lim2 hs (by omega) hh hv0 hv
    exact ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.putT2M hr.t12 hE hs hside hcnt hlim ((SP.sidePut_short _ _ _).trans hr.t12.sh2), hx, hp⟩

theorem TypePut.wImg_us (x : TypePut.ArgsJ) (img : StoreImg2) :
    (TypePut.wImg x img).us = if smallU img.us x.h then img.us else putT1 img.us x.h x.v := by
  unfold TypePut.wImg; split <;> rfl

theorem TypePut.nres_wImg (x : TypePut.ArgsJ) (img : StoreImg2) :
    nres (TypePut.wImg x img).us x.h = nres img.us x.h := by
  rw [TypePut.wImg_us]; split
  · rfl
  · exact nres_putT1_self _ _ _

theorem TypePut.smallU_wImg (x : TypePut.ArgsJ) (img : StoreImg2) :
    smallU (TypePut.wImg x img).us x.h = smallU img.us x.h := by
  rw [TypePut.wImg_us]; split
  · rfl
  · exact smallU_putT1_self _ _ _

theorem WcorePut.wImg_us (x : WcorePut.Args) (img : StoreImg2) :
    (WcorePut.wImg x img).us = if smallU img.us x.h then img.us else putT2 img.us x.h x.v := by
  unfold WcorePut.wImg; split <;> rfl

theorem WcorePut.nres_wImg (x : WcorePut.Args) (img : StoreImg2) :
    nres (WcorePut.wImg x img).us x.h = nres img.us x.h := by
  rw [WcorePut.wImg_us]; split
  · rfl
  · exact nres_putT2_self _ _ _

theorem WcorePut.smallU_wImg (x : WcorePut.Args) (img : StoreImg2) :
    smallU (WcorePut.wImg x img).us x.h = smallU img.us x.h := by
  rw [WcorePut.wImg_us]; split
  · rfl
  · exact smallU_putT2_self _ _ _

/-! ## T1 and the eager infer: `kr_type_put` -/

theorem link_type_put {L2 : Lim2} {x : TypePut.ArgsJ} {s : RState} {t2m : SideImg} {p : PairImg} {q : PairHome.HImg} {st' : Store}
    {img' : StoreImg2}
    (hr : KRel L2 s x.fx.img.us x.m t2m x.xt p q) (hst : s.store = x.fx.st) (hok : TypePut.FreshOK x.fx)
    (hh : x.fx.h = x.h) (hh32 : x.h < 2 ^ 32) (hv0 : x.v ≠ 0) (hv : x.v < 2 ^ 32)
    (hpost : TypePut.PostJ x st' img') :
    ∃ s1, s.freshFor x.fx.V x.h = some s1 ∧ (s1.putUF2 L2 x.fx.V x.e .infer x.h x.v).store = st' ∧
      KRel L2 (s1.putUF2 L2 x.fx.V x.e .infer x.h x.v) img'.us (TypePut.mAfterJ x img') t2m
        (TypePut.xAfterJ x img') p q ∧
      s1.putUF2 L2 x.fx.V x.e .infer x.h x.v =
        if nres img'.us x.h then (if x.fx.ovl ≠ 0#64 then s1.putLRaw (Slot.infer.sid x.e) x.h x.v else s1)
        else s1.putURaw2 L2 x.e .infer x.h x.v := by
  cases he : x.e
  ·
    unfold TypePut.PostJ at hpost
    rw [if_neg (show ¬ (x.e = true) by rw [he]; decide)] at hpost
    have hxa : TypePut.xAfterJ x img' = x.xt := by
      unfold TypePut.xAfterJ; rw [if_neg (show ¬ (x.e = true) by rw [he]; decide)]
    rw [hxa]
    obtain ⟨hsi, hd, hov, -⟩ := hok
    rw [hh] at hd
    have hres := nres_eq_res hsi hd
    have hwf : s.store.WF2 := by rw [hst]; exact hsi.wf2
    have hE' : IsE x.fx.st x.h := isE_of_decode hd
    have hE : IsE s.store x.h := by rw [hst]; exact hE'
    cases hn : nres x.fx.img.us x.h
    ·
      rw [hn] at hpost
      simp only [Bool.false_eq_true, ↓reduceIte] at hpost
      obtain ⟨hst', himg⟩ := hpost
      have hb : s.store.resBit x.h = true := by rw [hst]; rw [hn] at hres; simpa using hres.symm
      have hU := putU_eq_sl (L := L2) (s := s) (fe := x.fx.V) (e := false) (sl := .infer) rfl hov x.h x.v false
        (by rw [hb]; rfl)
      have hn' : nres img'.us x.h = false := by rw [himg, TypePut.nres_wImg]; exact hn
      have hm : TypePut.mAfterJ x img' = if smallU x.fx.img.us x.h then sidePut x.m x.h x.v else x.m := by
        simp only [TypePut.mAfterJ, he, himg, TypePut.nres_wImg, hn, TypePut.smallU_wImg, Bool.false_eq_true,
          ↓reduceIte]
      refine ⟨s, freshFor_set hb, ?_, ?_, ?_⟩
      · rw [hU]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [M.putURaw2_store, hst, hst']
      · rw [hU]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hm, himg, TypePut.wImg_us]
        exact hr.putT1 hwf hE (by rw [hst]; exact smallU_eq hsi hE')
          (fun hs => by have := len5_of_isE hsi hE' (by rw [← hst]; exact hs); omega) hh32 hv0 hv
      · rw [hU, hn']
    ·
      rw [hn] at hpost
      simp only [↓reduceIte] at hpost
      obtain ⟨img1, hfs, hok1, hfw, himg⟩ := hpost
      have hb : s.store.resBit x.h = false := by rw [hst]; rw [hn] at hres; simpa using hres.symm
      have hfs' : freshStore s.store x.fx.V x.h = some st' := by rw [hst, ← hh]; exact hfs
      have hr1 : KRel L2 { s with store := st' } img1.us x.m t2m x.xt p q :=
        hr.fresh hwf hfs' (by rw [hst]; exact hfw.2)
      have hd1 : (st'.decodeE x.h).isSome := by rw [decode_fresh hfs]; exact hd
      have hres1 := nres_eq_res hok1 hd1
      have hE1 : IsE st' x.h := isE_of_decode hd1
      have hni : nres img'.us x.h = nres img1.us x.h := by
        rw [himg]; split
        · rfl
        · exact TypePut.nres_wImg _ _
      have hU := putU_eq_sl (L := L2) (s := { s with store := st' }) (fe := x.fx.V) (e := false) (sl := .infer)
        rfl hov x.h x.v (nres img'.us x.h) (by rw [hni, hres1, Bool.not_not])
      refine ⟨{ s with store := st' }, freshFor_clear hb hfs', ?_, ?_, hU⟩
      · rw [hU]
        split
        · split <;> rfl
        · rw [M.putURaw2_store]
      · rw [hU]
        cases hb1 : nres img'.us x.h
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hb1' : nres img1.us x.h = false := by rw [← hni]; exact hb1
          have hi1 : img' = TypePut.wImg x img1 := by simp only [himg, hb1', Bool.false_eq_true, ↓reduceIte]
          have hm : TypePut.mAfterJ x img' = if smallU img1.us x.h then sidePut x.m x.h x.v else x.m := by
            simp only [TypePut.mAfterJ, he, hi1, TypePut.nres_wImg, hb1', TypePut.smallU_wImg,
              Bool.false_eq_true, ↓reduceIte]
          rw [hm, hi1, TypePut.wImg_us]
          exact hr1.putT1 hok1.wf2 hE1 (smallU_eq hok1 hE1)
            (fun hs => by have := len5_of_isE hok1 hE1 hs; omega) hh32 hv0 hv
        · simp only [↓reduceIte]
          have hb1' : nres img1.us x.h = true := by rw [← hni]; exact hb1
          have hi1 : img' = img1 := by simp only [himg, hb1', ↓reduceIte]
          have hm : TypePut.mAfterJ x img' = x.m := by
            simp only [TypePut.mAfterJ, he, hi1, hb1', Bool.false_eq_true, ↓reduceIte]
          rw [hm, hi1]
          split
          · exact hr1.putLRaw _ _ _
          · exact hr1
  ·
    have hk : XImg.xslot (TypePut.xargs x).e (TypePut.xargs x).f = some 4 := by
      show XImg.xslot x.e 3 = some 4
      rw [he]; rfl
    have hpost' : XPut.Post (TypePut.xargs x) st' img' := by
      unfold TypePut.PostJ at hpost; rw [if_pos he] at hpost; exact hpost
    obtain ⟨s1, h1, h2, h3, h4⟩ := link_x_put (x := TypePut.xargs x) (k := 4) hr hst hok hh hk hh32 hv0 hv hpost'
    have hxa : TypePut.xAfterJ x img' = XPut.xAfter (TypePut.xargs x) img' := by
      unfold TypePut.xAfterJ; rw [if_pos he]
    have hm : TypePut.mAfterJ x img' = x.m := by
      unfold TypePut.mAfterJ; rw [if_pos he]
    rw [hxa, hm]
    have he' : (TypePut.xargs x).e = true := he
    rw [he'] at h2 h3 h4
    exact ⟨s1, h1, h2, h3, h4⟩

/-! ## T2 and the eager whnfCore: `kr_wcore_put` -/

/-- **`kr_wcore_put` is the model's whnfCore put**: as `link_type_put`, with unit `h + 5` / T2M (`WcorePut.mAfter`), `sid = 7`, and in the eager tower
`link_x_put` at memo `2`, record slot `2`. -/
theorem link_wcore_put {L2 : Lim2} {x : WcorePut.Args} {s : RState} {t1m : SideImg} {p : PairImg} {q : PairHome.HImg} {st' : Store}
    {img' : StoreImg2}
    (hr : KRel L2 s x.fx.img.us t1m x.m x.t p q) (hst : s.store = x.fx.st) (hok : TypePut.FreshOK x.fx)
    (hh : x.fx.h = x.h) (hh32 : x.h < 2 ^ 32) (hfv : isFv x.fx.st x.h = false) (hv0 : x.v ≠ 0) (hv : x.v < 2 ^ 32)
    (hpost : WcorePut.Post x st' img') :
    ∃ s1, s.freshFor x.fx.V x.h = some s1 ∧ (s1.putUF2 L2 x.fx.V x.e .whnfCore x.h x.v).store = st' ∧
      KRel L2 (s1.putUF2 L2 x.fx.V x.e .whnfCore x.h x.v) img'.us t1m (WcorePut.mAfter x img')
        (WcorePut.tAfter x img') p q ∧
      s1.putUF2 L2 x.fx.V x.e .whnfCore x.h x.v =
        if nres img'.us x.h then (if x.fx.ovl ≠ 0#64 then s1.putLRaw (Slot.whnfCore.sid x.e) x.h x.v else s1)
        else s1.putURaw2 L2 x.e .whnfCore x.h x.v := by
  cases he : x.e
  ·
    unfold WcorePut.Post at hpost
    rw [if_neg (show ¬ (x.e = true) by rw [he]; decide)] at hpost
    have hta : WcorePut.tAfter x img' = x.t := by
      unfold WcorePut.tAfter; rw [if_neg (show ¬ (x.e = true) by rw [he]; decide)]
    rw [hta]
    obtain ⟨hsi, hd, hov, -⟩ := hok
    rw [hh] at hd
    have hres := nres_eq_res hsi hd
    have hwf : s.store.WF2 := by rw [hst]; exact hsi.wf2
    have hE' : IsE x.fx.st x.h := isE_of_decode hd
    have hE : IsE s.store x.h := by rw [hst]; exact hE'
    cases hn : nres x.fx.img.us x.h
    · rw [hn] at hpost
      simp only [Bool.false_eq_true, ↓reduceIte] at hpost
      obtain ⟨hst', himg⟩ := hpost
      have hb : s.store.resBit x.h = true := by rw [hst]; rw [hn] at hres; simpa using hres.symm
      have hU := putU_eq_sl (L := L2) (s := s) (fe := x.fx.V) (e := false) (sl := .whnfCore) rfl hov x.h x.v
        false (by rw [hb]; rfl)
      have hn' : nres img'.us x.h = false := by rw [himg, WcorePut.nres_wImg]; exact hn
      have hm : WcorePut.mAfter x img' = if smallU x.fx.img.us x.h then sidePut x.m x.h x.v else x.m := by
        simp only [WcorePut.mAfter, he, himg, WcorePut.nres_wImg, hn, WcorePut.smallU_wImg, Bool.false_eq_true,
          ↓reduceIte]
      refine ⟨s, freshFor_set hb, ?_, ?_, ?_⟩
      · rw [hU]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [M.putURaw2_store, hst, hst']
      · rw [hU]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hm, himg, WcorePut.wImg_us]
        exact hr.putT2 hwf hE (by rw [hst]; exact hfv) (by rw [hst]; exact smallU_eq hsi hE')
          (fun hs => len5_of_isE hsi hE' (by rw [← hst]; exact hs)) hh32 hv0 hv
      · rw [hU, hn']
    · rw [hn] at hpost
      simp only [↓reduceIte] at hpost
      obtain ⟨img1, hfs, hok1, hfw, himg⟩ := hpost
      have hb : s.store.resBit x.h = false := by rw [hst]; rw [hn] at hres; simpa using hres.symm
      have hfs' : freshStore s.store x.fx.V x.h = some st' := by rw [hst, ← hh]; exact hfs
      have hr1 : KRel L2 { s with store := st' } img1.us t1m x.m x.t p q :=
        hr.fresh hwf hfs' (by rw [hst]; exact hfw.2)
      have hd1 : (st'.decodeE x.h).isSome := by rw [decode_fresh hfs]; exact hd
      have hres1 := nres_eq_res hok1 hd1
      have hE1 : IsE st' x.h := isE_of_decode hd1
      have hni : nres img'.us x.h = nres img1.us x.h := by
        rw [himg]; split
        · rfl
        · exact WcorePut.nres_wImg _ _
      have hfv1 : isFv st' x.h = isFv x.fx.st x.h := isFv_congr (by rw [Fresh.freshStore_res hfs]; rfl)
      have hU := putU_eq_sl (L := L2) (s := { s with store := st' }) (fe := x.fx.V) (e := false)
        (sl := .whnfCore) rfl hov x.h x.v (nres img'.us x.h) (by rw [hni, hres1, Bool.not_not])
      refine ⟨{ s with store := st' }, freshFor_clear hb hfs', ?_, ?_, hU⟩
      · rw [hU]
        split
        · split <;> rfl
        · rw [M.putURaw2_store]
      · rw [hU]
        cases hb1 : nres img'.us x.h
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hb1' : nres img1.us x.h = false := by rw [← hni]; exact hb1
          have hi1 : img' = WcorePut.wImg x img1 := by simp only [himg, hb1', Bool.false_eq_true, ↓reduceIte]
          have hm : WcorePut.mAfter x img' = if smallU img1.us x.h then sidePut x.m x.h x.v else x.m := by
            simp only [WcorePut.mAfter, he, hi1, WcorePut.nres_wImg, hb1', WcorePut.smallU_wImg,
              Bool.false_eq_true, ↓reduceIte]
          rw [hm, hi1, WcorePut.wImg_us]
          exact hr1.putT2 hok1.wf2 hE1 (hfv1.trans hfv) (smallU_eq hok1 hE1) (fun hs => len5_of_isE hok1 hE1 hs) hh32 hv0 hv
        · simp only [↓reduceIte]
          have hb1' : nres img1.us x.h = true := by rw [← hni]; exact hb1
          have hi1 : img' = img1 := by simp only [himg, hb1', ↓reduceIte]
          have hm : WcorePut.mAfter x img' = x.m := by
            simp only [WcorePut.mAfter, he, hi1, hb1', Bool.false_eq_true, ↓reduceIte]
          rw [hm, hi1]
          split
          · exact hr1.putLRaw _ _ _
          · exact hr1
  ·
    have hta : WcorePut.tAfter x img' = XPut.xAfter x.xp img' := by
      unfold WcorePut.tAfter; rw [if_pos he]
    have hm : WcorePut.mAfter x img' = x.m := by
      unfold WcorePut.mAfter; rw [if_pos he]
    have hpx : XPut.Post x.xp st' img' := by
      unfold WcorePut.Post at hpost; rw [if_pos he] at hpost; exact hpost
    rw [hta, hm]
    exact link_x_put (x := x.xp) (k := 2) hr hst hok hh rfl hh32 hv0 hv hpx

end ConLecheX86.F2.Prove.Kept
