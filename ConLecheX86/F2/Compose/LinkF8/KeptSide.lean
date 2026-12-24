import ConLecheX86.F2.Compose.LinkF8.Rule
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Kept.ModelGrow

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Kept ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.LinkF8.KeptSide

theorem T12Rel.words {L2 : Lim2} {s s' : RState} {us us' : List (BitVec 32)} {t1m t2m : SideImg}
    (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m) (h1 : s'.t1 = s.t1) (h2 : s'.t2 = s.t2)
    (hst : s'.store = s.store)
    (hw : ∀ h, IsE s.store h → s.store.smallAt h = false →
      us'.getD (h + 4) 0#32 = us.getD (h + 4) 0#32 ∧ us'.getD (h + 5) 0#32 = us.getD (h + 5) 0#32)
    (ho : s'.opened = s.opened := by first | rfl | assumption) :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 s' us' t1m t2m := by
  refine ⟨?_, ?_, ConLecheX86.F2.Prove.Kept.pl_congr hr.pl ho fun v hv => ⟨by rw [hst]; exact hv, (hw v (ConLecheX86.F2.Prove.Kept.isE_of_isFv hv).1 (ConLecheX86.F2.Prove.Kept.isE_of_isFv hv).2).2⟩,
    ?_, ?_, ?_, ?_, hr.lim1, hr.lim2, ?_, ?_, hr.t1ok, hr.sh2⟩
  · intro h hE hs; rw [hst] at hE hs; rw [h1, (hw h hE hs).1]; exact hr.t1 h hE hs
  · intro h hE hs; rw [hst] at hE hs; rw [h2, ConLecheX86.F2.Prove.Kept.w2hi_congr (st := s.store) (us := us) (by rw [hst]) (fun _ => (hw h hE hs).2)]; exact hr.t2 h hE hs
  · rw [hst, h1]; exact hr.side1
  · rw [hst, h2]; exact hr.side2
  · show t1m.count = s'.t1.smallCount s'.store
    rw [h1, hst]; exact hr.cnt1
  · show t2m.count = s'.t2.smallCount s'.store
    rw [h2, hst]; exact hr.cnt2
  · intro h hs; rw [h1] at hs; rw [hst]; exact hr.t1dom h hs
  · intro h hs; rw [h2] at hs; rw [hst]; exact hr.t2dom h hs

theorem T89Rel.words {s s' : RState} {us us' : List (BitVec 32)} (hr : ConLecheX86.F2.Prove.View.T89Rel s us)
    (h1 : s'.constTy = s.constTy) (h2 : s'.constVal = s.constVal) (hst : s'.store = s.store)
    (hw : ∀ k, ConLecheX86.Prove.View.IsConstN s.store k →
      us'.getD (k + 6) 0#32 = us.getD (k + 6) 0#32 ∧ us'.getD (k + 7) 0#32 = us.getD (k + 7) 0#32) :
    ConLecheX86.F2.Prove.View.T89Rel s' us' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hC; rw [hst] at hC; rw [h1, (hw h hC).1]; exact hr.ty h hC
  · intro h hC; rw [hst] at hC; rw [h2, (hw h hC).2]; exact hr.val h hC
  · intro h hs; rw [h1] at hs; rw [hst]; exact hr.tydom h hs
  · intro h hs; rw [h2] at hs; rw [hst]; exact hr.valdom h hs

theorem T11Rel.words {s s' : RState} {us us' : List (BitVec 32)} (hr : ConLecheX86.F2.Prove.View.T11Rel s us)
    (h1 : s'.lsimp = s.lsimp) (h2 : s'.lnz = s.lnz) (hst : s'.store = s.store)
    (hw : ∀ h, ConLecheX86.Prove.View.IsLevelN s.store h → us'.getD (h + 4) 0#32 = us.getD (h + 4) 0#32) :
    ConLecheX86.F2.Prove.View.T11Rel s' us' := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hL; rw [hst] at hL; rw [h1, hw h hL]; exact hr.simp h hL
  · intro h hs; rw [h1] at hs; rw [hst]; exact hr.dom h hs
  · intro h; rw [h2]; exact hr.lnz h

/-! ## The side tables' steps -/

theorem keptOKW_sideX {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {kw : ConLecheX86.F2.Prove.View.KeptW}
    {σ σ' : RState} (hk : ConLecheX86.F2.Prove.View.KeptOKW L2 fe img kw σ) (r q : DImg) (x' : XImg) (hX : XRel σ' x')
    (hside : ConLecheX86.Prove.View.SideRel σ' r q) (hq : ConLecheX86.Prove.View.LeqvVals q)
    (hst : σ'.store = σ.store) (h1 : σ'.t1 = σ.t1) (h2 : σ'.t2 = σ.t2)
    (hp : σ'.pairTab = σ.pairTab) (hpl : σ'.pairLog = σ.pairLog)
    (hty : σ'.constTy = σ.constTy) (hval : σ'.constVal = σ.constVal) (hls : σ'.lsimp = σ.lsimp)
    (hlnz : σ'.lnz = σ.lnz) (hinst : σ'.inst = σ.inst)
    (hloc : σ'.loc = σ.loc := by first | rfl | assumption) (hlgen : σ'.lgen = σ.lgen := by first | rfl | assumption)
    (hllog : σ'.localLog = σ.localLog := by first | rfl | assumption)
    (ho : σ'.opened = σ.opened := by first | rfl | assumption)
    (hgeom : ConLecheX86.F2.Prove.View.KeptGeomOK x' kw.p r q kw.l kw.lbvB kw.wb kw.t1m kw.t2m) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe img { kw with rule := r, leqv := q, x := x' } σ' :=
  { krel := ⟨T12Rel.words hk.krel.t12 h1 h2 hst (fun _ _ _ => ⟨rfl, rfl⟩) ho, hX,
      PairRel.congr hk.krel.pair hp hlgen hpl⟩
    t89 := T89Rel.words hk.t89 hty hval hst (fun _ _ => ⟨rfl, rfl⟩)
    t11 := T11Rel.words hk.t11 hls hlnz hst (fun _ _ => rfl)
    side := hside
    leqvVals := hq
    inst := fun key => by rw [hinst]; exact hk.inst key
    walkLen := hk.walkLen
    stamps := hk.stamps
    lrel := LocRel.of_eq hk.lrel hloc hlgen hllog
    lbound := hk.lbound
    hbound := hk.hbound
    lbvLen := hk.lbvLen
    lbvFit := hk.lbvFit
    lbvOK := by rw [hst]; exact hk.lbvOK
    geom := hgeom }

theorem keptOKW_side {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {kw : ConLecheX86.F2.Prove.View.KeptW}
    {σ σ' : RState} (hk : ConLecheX86.F2.Prove.View.KeptOKW L2 fe img kw σ) (r q : DImg)
    (hside : ConLecheX86.Prove.View.SideRel σ' r q) (hq : ConLecheX86.Prove.View.LeqvVals q)
    (hst : σ'.store = σ.store) (h1 : σ'.t1 = σ.t1) (h2 : σ'.t2 = σ.t2) (hx : σ'.xrec = σ.xrec)
    (hxl : σ'.xLog = σ.xLog) (hp : σ'.pairTab = σ.pairTab) (hpl : σ'.pairLog = σ.pairLog)
    (hty : σ'.constTy = σ.constTy) (hval : σ'.constVal = σ.constVal) (hls : σ'.lsimp = σ.lsimp)
    (hlnz : σ'.lnz = σ.lnz) (hinst : σ'.inst = σ.inst)
    (hxr : σ'.xRecLim = σ.xRecLim := by first | rfl | assumption)
    (hloc : σ'.loc = σ.loc := by first | rfl | assumption) (hlgen : σ'.lgen = σ.lgen := by first | rfl | assumption)
    (hllog : σ'.localLog = σ.localLog := by first | rfl | assumption)
    (ho : σ'.opened = σ.opened := by first | rfl | assumption) (hx2 : σ'.xrec2 = σ.xrec2 := by first | rfl | assumption)
    (ho2 : σ'.x2Off = σ.x2Off := by first | rfl | assumption)
    (hgeom : ConLecheX86.F2.Prove.View.KeptGeomOK kw.x kw.p r q kw.l kw.lbvB kw.wb kw.t1m kw.t2m) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe img { kw with rule := r, leqv := q } σ' :=
  keptOKW_sideX hk r q kw.x (XRel.congr hk.krel.x hx hxl hxr hx2 ho2) hside hq hst h1 h2 hp hpl hty hval hls hlnz hinst hloc hlgen hllog ho hgeom

def Sleeps (x : ConLecheX86.F2.Prove.Kept.PArgs) : Prop :=
  (x.au.getD (x.c + 4) 0#32).toNat ≠ 0 ∧ ConLecheX86.F2.Prove.Kept.driveOut x.tab (x.tab.slotOf (ruleHash x.c x.cj x.us)) (keyW x.c x.us) x.cj = none

def xSleep (t : XImg) : XImg := { t with m2 := ∅, off2 := true }

open Classical in
noncomputable def xRule (x : ConLecheX86.F2.Prove.Kept.PArgs) (t : XImg) : XImg := if Sleeps x then xSleep t else t

theorem wordsNew_sleeps {x : ConLecheX86.F2.Prove.Kept.PArgs} (h : Sleeps x) : ConLecheX86.F2.Prove.Kept.wordsNew x = ConLecheX86.F2.Prove.Kept.asleepW := by
  unfold ConLecheX86.F2.Prove.Kept.wordsNew
  rw [ite_eq_right h.1, h.2]; rfl

theorem wordsNew_awake {x : ConLecheX86.F2.Prove.Kept.PArgs} (h : ¬ Sleeps x) : ConLecheX86.F2.Prove.Kept.wordsNew x = x.xw := by
  unfold ConLecheX86.F2.Prove.Kept.wordsNew
  by_cases h0 : (x.au.getD (x.c + 4) 0#32).toNat = 0
  · exact ite_eq_left h0
  · rw [ite_eq_right h0]
    refine ite_eq_left (Option.isSome_iff_ne_none.mpr fun e => h ⟨h0, e⟩)

theorem XRel.sleep {s s' : RState} {t : XImg} (hr : XRel s t) (hx : s'.xrec = s.xrec) (hl : s'.xLog = s.xLog) (hq : s'.xRecLim = s.xRecLim) (h2 : s'.xrec2 = {}) (ho : s'.x2Off = true) :
    XRel s' (xSleep t) where
  ok := ⟨hr.ok.lg_pos, hr.ok.lg_le, hr.ok.len, hr.ok.count, hr.ok.limit, hr.ok.limit_lt, hr.ok.idx, hr.ok.top_pos, hr.ok.top_le, hr.ok.rlim_le, hr.ok.rlen, hr.ok.mwrap, hr.ok.rwrap, hr.ok.ord, hr.ok.key⟩
  inv := ⟨hr.inv.nodup, hr.inv.path, hr.inv.rdist⟩
  lg := hr.lg.trans hl.symm
  limit := by rw [hl]; exact hr.limit
  top := hr.top
  rlim := hr.rlim.trans hq.symm
  size := by rw [hx]; exact hr.size
  map := fun h hh => by rw [hx, XImg.find_congr (show (xSleep t).slots = t.slots from rfl) rfl rfl h]; exact hr.map h hh
  big := fun h hh => by rw [hx]; exact hr.big h hh
  two := h2.symm
  twoNe := fun h v e => absurd (e.symm.trans (ConLecheX86.Model.FormSets.look_empty h)) (by simp)
  off := ho.symm

theorem keptOKW_rule_put {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {kw : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} {e : ConLecheX86.Prove.Env.EnvImg} (hk : ConLecheX86.F2.Prove.View.KeptOKW L2 fe img kw σ)
    (hE : ConLecheX86.F2.Prove.Env.EnvRep σ.store fe img e) {x : ConLecheX86.F2.Prove.Kept.PArgs}
    (htab : x.tab = kw.rule) (hws : x.au = img.us) {nv : NodeN} (hn : σ.store.node? x.c = some (.n nv))
    (hc1 : 1 ≤ x.c) (hc : x.c < 2 ^ 32) (hcj : x.cj < 2 ^ 32) (hus : x.us < 2 ^ 32) (hv : x.body < 2 ^ 32) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe img { kw with rule := ConLecheX86.F2.Prove.Kept.ruleNew x, x := xRule x kw.x }
      (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS fe σ (x.c, x.cj, x.us) x.body) := by
  have hr : ConLecheX86.Prove.View.SideRel σ x.tab kw.leqv := htab ▸ hk.side
  have hs := ConLecheX86.F2.Compose.LinkF8.Rule.rule_new_env (q := kw.leqv) hr hE hws hn hc1 hc hcj hus hv
  have hgd : (x.au.getD (x.c + 4) 0#32).toNat ≠ 0 ↔ fe.base.declared σ.store x.c = true := by rw [hws]; exact ConLecheX86.F2.Compose.LinkF8.Rule.guard_of_envRep hE hn
  have hgt : ConLecheX86.F2.Prove.View.KeptGeomOK kw.x kw.p x.tab kw.leqv kw.l kw.lbvB kw.wb kw.t1m kw.t2m := by
    rw [htab]; exact hk.geom
  have hxs : (xRule x kw.x).mbase = kw.x.mbase ∧ (xRule x kw.x).rbase = kw.x.rbase ∧ (xRule x kw.x).lg = kw.x.lg ∧ (xRule x kw.x).rlim = kw.x.rlim := by
    unfold xRule; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hgr : ConLecheX86.F2.Prove.View.KeptGeomOK (xRule x kw.x) kw.p (ConLecheX86.F2.Prove.Kept.ruleNew x) kw.leqv kw.l
      kw.lbvB kw.wb kw.t1m kw.t2m := by
    refine ConLecheX86.F2.Prove.View.KeptGeomOK.of_parts hgt hxs ⟨rfl, rfl⟩ ?_ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    unfold ConLecheX86.F2.Prove.Kept.ruleNew
    split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ConLecheX86.F2.Prove.View.KeptGeomOK.dput x.tab _ _ _
  unfold ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS at hs ⊢
  by_cases hd : fe.base.declared σ.store x.c = true
  · rw [ite_eq_left (show fe.base.declared σ.store (x.c, x.cj, x.us).1 = true from hd)] at hs ⊢
    have hp := ConLecheX86.Compose.LinkF8.rule_put_sleeps (v := x.body) hr hc hcj hus
    revert hp
    cases ho : ConLecheX86.F2.Prove.Kept.driveOut x.tab (x.tab.slotOf (ruleHash x.c x.cj x.us)) (keyW x.c x.us) x.cj with
    | none =>
      intro hp
      dsimp only at hp
      have hz : xRule x kw.x = xSleep kw.x := ite_eq_left ⟨hgd.mpr hd, ho⟩
      rw [hz] at hgr ⊢
      rw [hp] at hs ⊢
      exact keptOKW_sideX hk _ _ _ (XRel.sleep hk.krel.x rfl rfl rfl rfl rfl) hs hk.leqvVals rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hgeom := hgr)
    | some sp =>
      intro hp
      dsimp only at hp
      obtain ⟨M, hp⟩ := hp
      have hz : xRule x kw.x = kw.x := ite_eq_right fun h => by rw [h.2] at ho; cases ho
      rw [hz] at hgr ⊢
      rw [hp] at hs ⊢
      exact keptOKW_side hk _ _ hs hk.leqvVals rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hgeom := hgr)
  · rw [ite_eq_right (show ¬ fe.base.declared σ.store (x.c, x.cj, x.us).1 = true from hd)] at hs ⊢
    have hz : xRule x kw.x = kw.x := ite_eq_right fun h => hd (hgd.mp h.1)
    rw [hz] at hgr ⊢
    exact keptOKW_side hk _ _ hs hk.leqvVals rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hgeom := hgr)

end ConLecheX86.F2.Compose.LinkF8.KeptSide
