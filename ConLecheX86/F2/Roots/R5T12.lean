import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.ModelT12

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Roots

/-! ## Helpers -/

theorem t12_getD_set_self {us : List (BitVec 32)} {i : Nat} {x : BitVec 32} (hi : i < us.length) :
    (us.set i x).getD i 0#32 = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

theorem t12_getD_set_ne {us : List (BitVec 32)} {i j : Nat} {x : BitVec 32} (hij : i ≠ j) :
    (us.set i x).getD j 0#32 = us.getD j 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

theorem t12_dec32_val {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 32) :
    ConLecheX86.Prove.Kept.dec32 (BitVec.ofNat 32 v).toNat = some v := by
  rw [BitVec.toNat_ofNat]; exact ConLecheX86.Prove.Kept.dec32_some hv0 hv

theorem t12_smallAt_of {st : Store} {h : Handle} {v : Node} (hn : st.node? h = some v) : st.smallAt h = v.small := by
  unfold Store.smallAt; rw [hn]

theorem t12_smallAt_true {st : Store} {h : Handle} (hs : st.smallAt h = true) :
    ∃ v, st.node? h = some v ∧ v.small = true := by
  unfold Store.smallAt at hs
  cases hn : st.node? h with
  | none => rw [hn] at hs; cases hs
  | some v => rw [hn] at hs; exact ⟨v, rfl, hs⟩

/-- A node that is not 12 bytes starts at an even unit. -/
theorem t12_even {st : Store} (hwf : st.WF2) {h : Nat} (hE : ConLecheX86.Prove.Kept.IsE st h)
    (hs : st.smallAt h = false) : h % 2 = 0 := by
  obtain ⟨n, hn⟩ := (ConLecheX86.Prove.Kept.IsE_def st h).mp hE
  have hn' : st.nodes[h]?.map Entry.node = some (.e n) := hn
  cases he : st.nodes[h]? with
  | none => rw [he] at hn'; cases hn'
  | some ent =>
    rw [he] at hn'
    have hent : ent.node = .e n := Option.some.inj hn'
    apply hwf.parity h ent he
    rw [t12_smallAt_of hn] at hs; rw [hent]; exact hs

/-- A side view depends on the memo only at 12-byte nodes. -/
theorem t12_sideView_congr {st : Store} {m m' : Handle → Option Handle} {t : SideImg} (hv : SideView st m t)
    (hm : ∀ (k : Handle) (v : Node), st.node? k = some v → v.small = true → m' k = m k) : SideView st m' t :=
  ⟨hv.ok, hv.small, fun k v hn hsm => by rw [hm k v hn hsm]; exact hv.get k v hn hsm, hv.uniq⟩

theorem t12_put2_big {st : Store} {lim : Nat} {t : Memo Handle Handle} {k v : Handle} (hs : st.smallAt k = false) :
    t.put2 st lim k v = t.put k v := by
  unfold Memo.put2; rw [ite_eq_right (by rw [hs]; simp)]

theorem t12_put2_other {st : Store} {lim : Nat} {t : Memo Handle Handle} {k v k' : Handle} (hk : k ≠ k') :
    (t.put2 st lim k v).get? k' = t.get? k' := by
  unfold Memo.put2
  split
  · rfl
  · rw [ConLecheX86.Prove.Kept.M.get?_put, ite_eq_right hk]

theorem t12_put2_dom {st : Store} {lim : Nat} {t : Memo Handle Handle} {k v k' : Handle}
    (hs : ((t.put2 st lim k v).get? k').isSome = true) : k = k' ∨ (t.get? k').isSome = true := by
  by_cases hk : k = k'
  · exact Or.inl hk
  · rw [t12_put2_other hk] at hs; exact Or.inr hs

section T12

variable {L2 : Lim2} {s : RState} {us : List (BitVec 32)} {t1m t2m : SideImg} {h : Nat}

/-- **`kr_type_get`'s answer at a node that is not 12 bytes**: unit `h + 4` decodes to the model's probe. -/
theorem Prove.Kept.T12Rel.type_getU (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m)
    (hE : ConLecheX86.Prove.Kept.IsE s.store h) (hs : s.store.smallAt h = false) :
    ConLecheX86.Prove.Kept.dec32 (us.getD (h + 4) 0#32).toNat = s.getU false .infer h := by
  rw [ConLecheX86.Prove.Kept.M.getU_ff_infer, hr.t1 h hE hs]

/-- **`kr_type_get`'s answer at a 12-byte node**: T1M's answer decodes to the model's probe. -/
theorem Prove.Kept.T12Rel.type_getM (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m)
    (hs : s.store.smallAt h = true) :
    ConLecheX86.Prove.Kept.dec32 (t1m.get h) = s.getU false .infer h := by
  obtain ⟨v, hv, hsm⟩ := t12_smallAt_true hs
  rw [ConLecheX86.Prove.Kept.M.getU_ff_infer]
  rcases hr.side1.get h v hv hsm with ⟨h0, hm⟩ | ⟨x, hx, hx0, hm⟩
  · have hm' : s.t1.get? h = none := hm
    rw [h0, hm']; rfl
  · have hm' : s.t1.get? h = some x := hm
    rw [hx, hm', ConLecheX86.Prove.Kept.dec32_def, ite_eq_right hx0]

/-- **`kr_wcore_get`'s answer at a node that is not 12 bytes**: unit `h + 5` decodes to the model's probe. -/
theorem Prove.Kept.T12Rel.wcore_getU (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m)
    (hE : ConLecheX86.Prove.Kept.IsE s.store h) (hs : s.store.smallAt h = false) (hv : ConLecheX86.F2.Prove.Kept.isFv s.store h = false) :
    ConLecheX86.Prove.Kept.dec32 (us.getD (h + 5) 0#32).toNat = s.getU false .whnfCore h := by
  rw [ConLecheX86.Prove.Kept.M.getU_ff_whnfCore, hr.t2 h hE hs, ConLecheX86.F2.Prove.Kept.w2hi_of hv]

/-- **`kr_wcore_get`'s answer at a 12-byte node**: T2M's answer decodes to the model's probe. -/
theorem Prove.Kept.T12Rel.wcore_getM (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m)
    (hs : s.store.smallAt h = true) :
    ConLecheX86.Prove.Kept.dec32 (t2m.get h) = s.getU false .whnfCore h := by
  obtain ⟨v, hv, hsm⟩ := t12_smallAt_true hs
  rw [ConLecheX86.Prove.Kept.M.getU_ff_whnfCore]
  rcases hr.side2.get h v hv hsm with ⟨h0, hm⟩ | ⟨x, hx, hx0, hm⟩
  · have hm' : s.t2.get? h = none := hm
    rw [h0, hm']; rfl
  · have hm' : s.t2.get? h = some x := hm
    rw [hx, hm', ConLecheX86.Prove.Kept.dec32_def, ite_eq_right hx0]

theorem Prove.Kept.T12Rel.putT1U (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m) (hwf : s.store.WF2)
    (hE : ConLecheX86.Prove.Kept.IsE s.store h) (hs : s.store.smallAt h = false) (hl : h + 4 < us.length)
    {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 32) :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 (s.putURaw2 L2 false .infer h v) (ConLecheX86.F2.Prove.Kept.putT1 us h v) t1m t2m := by
  have hc1 := (RState.count_law L2 s).1 h v
  rw [ite_eq_right (by rw [hs]; simp)] at hc1
  have hc2 := ((RState.count_law L2 s).2.2.1 h v).1
  have hp : s.putURaw2 L2 false .infer h v = { s with t1 := s.t1.put h v } := by
    show ({ s with t1 := s.t1.put2 s.store L2.t1 h v } : RState) = _
    rw [t12_put2_big hs]
  rw [hp] at hc1 hc2 ⊢
  have hev := t12_even hwf hE hs
  refine
    { t1 := ?_, t2 := ?_, side1 := ?_, side2 := hr.side2, cnt1 := ?_, cnt2 := ?_, lim1 := hr.lim1,
      lim2 := hr.lim2, t1dom := ?_, t2dom := hr.t2dom, t1ok := hr.t1ok, sh2 := hr.sh2
      pl := ConLecheX86.F2.Prove.Kept.pl_congr hr.pl rfl fun x hx => ⟨hx, t12_getD_set_ne (by
        have := t12_even hwf (ConLecheX86.F2.Prove.Kept.isE_of_isFv hx).1 (ConLecheX86.F2.Prove.Kept.isE_of_isFv hx).2; lia)⟩ }
  · intro h' hE' hs'
    show (s.t1.put h v).get? h' =
      ConLecheX86.Prove.Kept.dec32 ((us.set (h + 4) (BitVec.ofNat 32 v)).getD (h' + 4) 0#32).toNat
    rw [ConLecheX86.Prove.Kept.M.get?_put]
    by_cases hh : h = h'
    · subst hh; rw [ite_eq_left rfl, t12_getD_set_self hl, t12_dec32_val hv0 hv]
    · rw [ite_eq_right hh, t12_getD_set_ne (by lia)]; exact hr.t1 h' hE' hs'
  · intro h' hE' hs'
    show s.t2.get? h' =
      ConLecheX86.Prove.Kept.dec32 (ConLecheX86.F2.Prove.Kept.w2hi s.store (us.set (h + 4) (BitVec.ofNat 32 v)) h').toNat
    have hev' := t12_even hwf hE' hs'
    rw [ConLecheX86.F2.Prove.Kept.w2hi_congr (st := s.store) (us := us) rfl (fun _ => t12_getD_set_ne (by lia))]; exact hr.t2 h' hE' hs'
  · apply t12_sideView_congr hr.side1
    intro k w hk hsm
    show (s.t1.put h v).get? k = s.t1.get? k
    have hne : h ≠ k := by
      rintro rfl; rw [t12_smallAt_of hk, hsm] at hs; cases hs
    rw [ConLecheX86.Prove.Kept.M.get?_put, ite_eq_right hne]
  · rw [hc1]; exact hr.cnt1
  · rw [hc2]; exact hr.cnt2
  · intro h' hs'
    change ((s.t1.put h v).get? h').isSome = true at hs'
    rw [ConLecheX86.Prove.Kept.M.get?_put] at hs'
    by_cases hh : h = h'
    · subst hh; exact hE
    · rw [ite_eq_right hh] at hs'; exact hr.t1dom h' hs'

theorem Prove.Kept.T12Rel.putT2U (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m) (hwf : s.store.WF2)
    (hE : ConLecheX86.Prove.Kept.IsE s.store h) (hs : s.store.smallAt h = false) (hfv : ConLecheX86.F2.Prove.Kept.isFv s.store h = false) (hl : h + 5 < us.length)
    {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 32) :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 (s.putURaw2 L2 false .whnfCore h v)
      (ConLecheX86.F2.Prove.Kept.putT2 us h v) t1m t2m := by
  have hc2 := (RState.count_law L2 s).2.1 h v
  rw [ite_eq_right (by rw [hs]; simp)] at hc2
  have hc1 := ((RState.count_law L2 s).2.2.1 h v).2
  have hp : s.putURaw2 L2 false .whnfCore h v = { s with t2 := s.t2.put h v } := by
    show ({ s with t2 := s.t2.put2 s.store L2.t2 h v } : RState) = _
    rw [t12_put2_big hs]
  rw [hp] at hc1 hc2 ⊢
  have hev := t12_even hwf hE hs
  refine
    { t1 := ?_, t2 := ?_, side1 := hr.side1, side2 := ?_, cnt1 := ?_, cnt2 := ?_, lim1 := hr.lim1,
      lim2 := hr.lim2, t1dom := hr.t1dom, t2dom := ?_, t1ok := hr.t1ok, sh2 := hr.sh2
      pl := ConLecheX86.F2.Prove.Kept.pl_congr hr.pl rfl fun x hx => ⟨hx, t12_getD_set_ne (by
        have hne : h ≠ x := by rintro rfl; rw [hfv] at hx; cases hx
        lia)⟩ }
  · intro h' hE' hs'
    show s.t1.get? h' = _
    have hev' := t12_even hwf hE' hs'
    show _ = ConLecheX86.Prove.Kept.dec32 ((us.set (h + 5) (BitVec.ofNat 32 v)).getD (h' + 4) 0#32).toNat
    rw [t12_getD_set_ne (by lia)]; exact hr.t1 h' hE' hs'
  · intro h' hE' hs'
    show (s.t2.put h v).get? h' =
      ConLecheX86.Prove.Kept.dec32 (ConLecheX86.F2.Prove.Kept.w2hi s.store (us.set (h + 5) (BitVec.ofNat 32 v)) h').toNat
    rw [ConLecheX86.Prove.Kept.M.get?_put]
    by_cases hh : h = h'
    · subst hh; rw [ite_eq_left rfl, ConLecheX86.F2.Prove.Kept.w2hi_of hfv, t12_getD_set_self hl, t12_dec32_val hv0 hv]
    · rw [ite_eq_right hh, ConLecheX86.F2.Prove.Kept.w2hi_congr (st := s.store) (us := us) rfl (fun _ => t12_getD_set_ne (by lia))]; exact hr.t2 h' hE' hs'
  · apply t12_sideView_congr hr.side2
    intro k w hk hsm
    show (s.t2.put h v).get? k = s.t2.get? k
    have hne : h ≠ k := by
      rintro rfl; rw [t12_smallAt_of hk, hsm] at hs; cases hs
    rw [ConLecheX86.Prove.Kept.M.get?_put, ite_eq_right hne]
  · rw [hc1]; exact hr.cnt1
  · rw [hc2]; exact hr.cnt2
  · intro h' hs'
    change ((s.t2.put h v).get? h').isSome = true at hs'
    rw [ConLecheX86.Prove.Kept.M.get?_put] at hs'
    by_cases hh : h = h'
    · subst hh; exact hE
    · rw [ite_eq_right hh] at hs'; exact hr.t2dom h' hs'

/-- **T1 after `kr_type_put` at a 12-byte node**: the units stay; any T1M image that views the model's new T1 (put
or dropped by the limit, `putURaw2`), with the model's count and the limit, makes the relation. -/
theorem Prove.Kept.T12Rel.putT1M (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m)
    (hE : ConLecheX86.Prove.Kept.IsE s.store h) (hs : s.store.smallAt h = true) {v : Nat} {t1m' : SideImg}
    (hside : SideView s.store (fun k => (s.putURaw2 L2 false .infer h v).t1.get? k) t1m')
    (hcnt : t1m'.count = (s.putURaw2 L2 false .infer h v).cnt1) (hlim : t1m'.limit = L2.t1) (hok1 : T1OK t1m') :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 (s.putURaw2 L2 false .infer h v) us t1m' t2m := by
  have hc2 := ((RState.count_law L2 s).2.2.1 h v).1
  refine
    { t1 := ?_, t2 := hr.t2, pl := hr.pl, side1 := hside, side2 := hr.side2, cnt1 := hcnt, cnt2 := ?_, lim1 := hlim,
      lim2 := hr.lim2, t1dom := ?_, t2dom := hr.t2dom, t1ok := hok1, sh2 := hr.sh2 }
  · intro h' hE' hs'
    have hs'' : s.store.smallAt h' = false := hs'
    have hne : h ≠ h' := by rintro rfl; rw [hs] at hs''; cases hs''
    show (s.t1.put2 s.store L2.t1 h v).get? h' = _
    rw [t12_put2_other hne]; exact hr.t1 h' hE' hs'
  · rw [hc2]; exact hr.cnt2
  · intro h' hs'
    rcases t12_put2_dom (st := s.store) (lim := L2.t1) (t := s.t1) (v := v) hs' with rfl | hold
    · exact hE
    · exact hr.t1dom h' hold

/-- **T2 after `kr_wcore_put` at a 12-byte node**: as `putT1M`, for T2M. -/
theorem Prove.Kept.T12Rel.putT2M (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m)
    (hE : ConLecheX86.Prove.Kept.IsE s.store h) (hs : s.store.smallAt h = true) {v : Nat} {t2m' : SideImg}
    (hside : SideView s.store (fun k => (s.putURaw2 L2 false .whnfCore h v).t2.get? k) t2m')
    (hcnt : t2m'.count = (s.putURaw2 L2 false .whnfCore h v).cnt2) (hlim : t2m'.limit = L2.t2) (hsh2 : t2m'.ord = some ConLecheX86.Prove.Kept.Path.turn2) :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 (s.putURaw2 L2 false .whnfCore h v) us t1m t2m' := by
  have hc1 := ((RState.count_law L2 s).2.2.1 h v).2
  refine
    { t1 := hr.t1, t2 := ?_, pl := hr.pl, side1 := hr.side1, side2 := hside, cnt1 := ?_, cnt2 := hcnt, lim1 := hr.lim1,
      lim2 := hlim, t1dom := hr.t1dom, t2dom := ?_, t1ok := hr.t1ok, sh2 := hsh2 }
  · intro h' hE' hs'
    have hs'' : s.store.smallAt h' = false := hs'
    have hne : h ≠ h' := by rintro rfl; rw [hs] at hs''; cases hs''
    show (s.t2.put2 s.store L2.t2 h v).get? h' = _
    rw [t12_put2_other hne]; exact hr.t2 h' hE' hs'
  · rw [hc1]; exact hr.cnt1
  · intro h' hs'
    rcases t12_put2_dom (st := s.store) (lim := L2.t2) (t := s.t2) (v := v) hs' with rfl | hold
    · exact hE
    · exact hr.t2dom h' hold

theorem Prove.Kept.T12Rel.congr {s' : RState} (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m)
    (h1 : s'.t1 = s.t1) (h2 : s'.t2 = s.t2) (hst : s'.store = s.store) (ho : s'.opened = s.opened := by first | rfl | assumption) :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 s' us t1m t2m := by
  have e1 : s'.cnt1 = s.cnt1 := by unfold RState.cnt1; rw [h1, hst]
  have e2 : s'.cnt2 = s.cnt2 := by unfold RState.cnt2; rw [h2, hst]
  refine
    { t1 := ?_, t2 := ?_, side1 := ?_, side2 := ?_, cnt1 := ?_, cnt2 := ?_, lim1 := hr.lim1,
      lim2 := hr.lim2, t1dom := ?_, t2dom := ?_, t1ok := hr.t1ok, sh2 := hr.sh2
      pl := ConLecheX86.F2.Prove.Kept.pl_congr hr.pl ho fun x hx => ⟨by rw [hst]; exact hx, rfl⟩ }
  · intro h' hE hs; rw [h1]; rw [hst] at hE hs; exact hr.t1 h' hE hs
  · intro h' hE hs; rw [h2, hst]; rw [hst] at hE hs; exact hr.t2 h' hE hs
  · rw [hst, h1]; exact hr.side1
  · rw [hst, h2]; exact hr.side2
  · rw [e1]; exact hr.cnt1
  · rw [e2]; exact hr.cnt2
  · intro h' hs; rw [h1] at hs; rw [hst]; exact hr.t1dom h' hs
  · intro h' hs; rw [h2] at hs; rw [hst]; exact hr.t2dom h' hs

theorem Prove.Kept.T12Rel.putBRaw (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m) (e : Bool)
    (k : Handle × Handle) (r : Bool) : ConLecheX86.F2.Prove.Kept.T12Rel L2 (s.putBRaw e k r) us t1m t2m := by
  rw [ConLecheX86.Prove.Kept.M.putBRaw_eq]; exact Prove.Kept.T12Rel.congr hr rfl rfl rfl

theorem Prove.Kept.T12Rel.putPRaw (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m) (e : Bool)
    (k : Handle × Handle) (r : Bool) : ConLecheX86.F2.Prove.Kept.T12Rel L2 (s.putPRaw e k r) us t1m t2m := by
  rw [ConLecheX86.Prove.Kept.M.putPRaw_eq]; exact Prove.Kept.T12Rel.congr hr rfl rfl rfl

end T12

end ConLecheX86.F2.Roots
