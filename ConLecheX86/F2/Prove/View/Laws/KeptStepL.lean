import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.Lvl.LvlC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.View

/-- The entry behind a node of the store. -/
private theorem entry_of_nodeL {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  have hv' : st.nodes[h]?.map Entry.node = some v := hv
  rcases he : st.nodes[h]? with _ | ent
  · rw [he] at hv'; simp at hv'
  · rw [he] at hv'; exact ⟨ent, rfl, by simpa using hv'⟩

private theorem old_entry_eqL {st st' : Store} (hx : st.Ext st') {h : Handle} {ent e : Entry}
    (hn' : st'.nodes[h]? = some ent) (he : st.nodes[h]? = some e) : e = ent := by
  have h2 : st'.nodes[h]? = some e := hx.nodes h e he
  rw [hn'] at h2
  exact (Option.some.inj h2).symm

private theorem isLevelN_of_isLL {st : Store} {h : Nat} (hL : ConLecheX86.Prove.Lvl.LvlC.IsL st h) :
    ConLecheX86.Prove.View.IsLevelN st h := by
  obtain ⟨v, hv⟩ := hL
  simp only [Store.viewL?] at hv
  split at hv
  · next l heq => exact ⟨l, heq⟩
  · exact absurd hv (by simp)

/-- And back. -/
private theorem isL_of_isLevelNL {st : Store} {h : Nat} (hL : ConLecheX86.Prove.View.IsLevelN st h) :
    ConLecheX86.Prove.Lvl.LvlC.IsL st h := by
  obtain ⟨l, hl⟩ := hL
  exact ⟨l, by simp [Store.viewL?, hl]⟩

/-- An expression node is not a level node. -/
private theorem not_isL_of_isE_atL {st : Store} {h : Nat} (hE : IsE st h) :
    ¬ ConLecheX86.Prove.Lvl.LvlC.IsL st h := by
  intro hL
  obtain ⟨v, hv⟩ := hE
  obtain ⟨l, hl⟩ := isLevelN_of_isLL hL
  rw [hv] at hl
  exact absurd hl (by simp)

private theorem not_isL_of_isEL {st st' : Store} (hx : st.Ext st') {h : Nat} (hE : IsE st h) :
    ¬ ConLecheX86.Prove.Lvl.LvlC.IsL st' h := by
  obtain ⟨v, hv⟩ := hE
  obtain ⟨ent, hent, hnode⟩ := entry_of_nodeL hv
  refine not_isL_of_isE_atL (st := st') ⟨v, ?_⟩
  show st'.nodes[h]?.map Entry.node = some (.e v)
  rw [hx.nodes h ent hent]
  simpa using hnode

/-- **(b) at a level call**: a cache word of a node the call MADE is zero as one 64-bit load, EXCEPT a new
level node's word 2 (its lsimp cell, unit `h + 4`). -/
theorem lfresh_word_of {st st' : Store} {img' : StoreImg2} (hx : st.Ext st')
    (hf : ∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none →
      ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 ent.node, u64At img'.us (h + 2 * w) = 0#64 ∨
        (w = 2 ∧ ConLecheX86.Prove.Lvl.LvlC.IsL st' h ∧ img'.us.getD (h + 5) 0#32 = 0#32))
    {h : Handle} {v : Node} {w : Nat}
    (hv : st'.node? h = some v) (hold : st.node? h ≠ some v) (hw : w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v)
    (hno : ¬ (w = 2 ∧ ConLecheX86.Prove.Lvl.LvlC.IsL st' h)) :
    u64At img'.us (h + 2 * w) = 0#64 := by
  obtain ⟨ent, hent, hnode⟩ := entry_of_nodeL hv
  have hnone : st.nodes[h]? = none := by
    rcases he : st.nodes[h]? with _ | e
    · rfl
    · exfalso
      have heq : e = ent := old_entry_eqL hx hent he
      refine hold ?_
      show st.nodes[h]?.map Entry.node = some v
      rw [he, heq]
      simpa using hnode
  rcases hf h ent hent hnone w (by rw [hnode]; exact hw) with h0 | ⟨hw2, hL, -⟩
  · exact h0
  · exact absurd ⟨hw2, hL⟩ hno

/-- Units `h + 4`, `h + 5` (T1 / T2) of an EXPRESSION node that is not 12 bytes are never an lsimp cell, so
`LGrow` keeps them. -/
theorem lgrow_e_word {st st' : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hok' : StoreImgOK2 st' img') (hx : st.Ext st')
    (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow st' img img') {h : Nat}
    (hE : IsE st h) (hsm : st.smallAt h = false) :
    img'.us.getD (h + 4) 0#32 = img.us.getD (h + 4) 0#32 ∧
      img'.us.getD (h + 5) 0#32 = img.us.getD (h + 5) 0#32 := by
  obtain ⟨v, hv⟩ := hE
  obtain ⟨ent, hent, hnode⟩ := entry_of_nodeL hv
  have hu : 5 < ent.node.units := by rw [hnode]; exact five_lt_units_e v (small_of_smallAt hv hsm)
  have hspan : h + ent.node.units ≤ st.top := (hok.wf2.span h ent hent).2
  have hent' : st'.nodes[h]? = some ent := hx.nodes h ent hent
  refine ⟨?_, ?_⟩
  · rcases hg.old (h + 4) (by rw [hok.top]; lia) with heq | ⟨h0, hj, hL0⟩
    · exact heq
    · exfalso
      have h0eq : h0 = h := by lia
      subst h0eq
      exact not_isL_of_isEL hx ⟨v, hv⟩ hL0
  · rcases hg.old (h + 5) (by rw [hok.top]; lia) with heq | ⟨h0, hj, hL0⟩
    · exact heq
    · exfalso
      have h0eq : h0 = h + 1 := by lia
      subst h0eq
      obtain ⟨l, hl⟩ := isLevelN_of_isLL hL0
      obtain ⟨ent1, hent1, _⟩ := entry_of_nodeL hl
      have hap : (h : Nat) + ent.node.units ≤ h + 1 :=
        hok'.wf2.apart h ent (h + 1) ent1 hent' hent1 (Nat.lt_succ_self h)
      have hu' : (5 : Nat) < ent.node.units := hu
      lia

theorem lgrow_const_word {st st' : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hok' : StoreImgOK2 st' img') (hx : st.Ext st')
    (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow st' img img') {h : Nat}
    (hC : ConLecheX86.Prove.View.IsConstN st h) :
    img'.us.getD (h + 6) 0#32 = img.us.getD (h + 6) 0#32 ∧
      img'.us.getD (h + 7) 0#32 = img.us.getD (h + 7) 0#32 := by
  obtain ⟨n, us, hv⟩ := hC
  obtain ⟨ent, hent, hnode⟩ := entry_of_nodeL hv
  have hu : ent.node.units = 8 := by rw [hnode]; exact units_const n us
  have hspan : h + ent.node.units ≤ st.top := (hok.wf2.span h ent hent).2
  have hent' : st'.nodes[h]? = some ent := hx.nodes h ent hent
  have key : ∀ j, j = 6 ∨ j = 7 → img'.us.getD (h + j) 0#32 = img.us.getD (h + j) 0#32 := by
    intro j hj
    rcases hg.old (h + j) (by rw [hok.top]; lia) with heq | ⟨h0, hj0, hL0⟩
    · exact heq
    · exfalso
      obtain ⟨l, hl⟩ := isLevelN_of_isLL hL0
      obtain ⟨ent1, hent1, _⟩ := entry_of_nodeL hl
      have hlt : h < h0 := by lia
      have hap : (h : Nat) + ent.node.units ≤ h0 := hok'.wf2.apart h ent h0 ent1 hent' hent1 hlt
      have hu' : ent.node.units = (8 : Nat) := hu
      lia
  exact ⟨key 6 (Or.inl rfl), key 7 (Or.inr rfl)⟩

theorem keptOKW_of_lstep {L2 : Lim2} {fe : EnvV} {img img' : StoreImg2} {k k' : KeptW} {σ σ' : RState}
    (hk : keptOKW L2 fe img k σ) (hok : StoreImgOK2 σ.store img) (hok' : StoreImgOK2 σ'.store img')
    (hls : ConLecheX86.F2.Prove.Lvl.LvlC.LsRel σ' img'.us)
    (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow σ'.store img img') (hx : σ.store.Ext σ'.store)
    (hfresh : ∀ (h : Handle) (ent : Entry), σ'.store.nodes[h]? = some ent →
      σ.store.nodes[h]? = none → ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 ent.node,
        u64At img'.us (h + 2 * w) = 0#64 ∨
        (w = 2 ∧ ConLecheX86.Prove.Lvl.LvlC.IsL σ'.store h ∧ img'.us.getD (h + 5) 0#32 = 0#32))
    (ht1 : σ'.t1 = σ.t1) (ht2 : σ'.t2 = σ.t2) (hxr : σ'.xrec = σ.xrec) (hxl : σ'.xLog = σ.xLog)
    (hpr : σ'.pairTab = σ.pairTab) (hpl : σ'.pairLog = σ.pairLog)
    (hct : σ'.constTy = σ.constTy) (hcv : σ'.constVal = σ.constVal)
    (hlnz : σ'.lnz = σ.lnz) (hinst : σ'.inst = σ.inst)
    (hrb : ∀ (key : Handle × Handle × Handle) (v : Handle),
      σ'.RuleHas key v → σ.RuleHas key v)
    (hmx : σ'.maxNatSize = σ.maxNatSize)
    (hmem : ∀ (e : Bool) (sl : Slot) (key v : Handle), ((σ'.memos e).get sl).get? key = some v →
      ((σ.memos e).get sl).get? key = some v)
    (hkx : k'.x = k.x) (hkp : k'.p = k.p) (hkwb : k'.wb = k.wb) (hkgen : k'.gen = k.gen)
    (hkwalk : k'.walk = k.walk) (hklimb : k'.lsp = k.lsp ∧ k'.bt = k.bt ∧ k'.bf = k.bf)
    (hside : ConLecheX86.Prove.View.SideRel σ' k'.rule k'.leqv)
    (hvals : ConLecheX86.Prove.View.LeqvVals k'.leqv) (hklr : k'.lr = k.lr)
    (hfl : σ'.store.decl = σ.store.decl ∧ σ'.store.natRes = σ.store.natRes ∧ σ'.store.strRes = σ.store.strRes)
    (hR : ConLecheX86.Prove.View.StoreStepR σ.store σ'.store)
    (hkt1m : k'.t1m = k.t1m) (hkt2m : k'.t2m = k.t2m)
    (hxq : σ'.xRecLim = σ.xRecLim := by first | rfl | assumption)
    (hkl : k'.l = k.l := by first | rfl | assumption) (hklbB : k'.lbvB = k.lbvB := by first | rfl | assumption)
    (hklbv : k'.lbv = k.lbv := by first | rfl | assumption) (hloc : σ'.loc = σ.loc := by first | rfl | assumption)
    (hlgen : σ'.lgen = σ.lgen := by first | rfl | assumption)
    (hllog : σ'.localLog = σ.localLog := by first | rfl | assumption)
    (hkm : k'.mem = k.mem := by first | rfl | assumption)
    (hgeom : KeptGeomOK k'.x k'.p k'.rule k'.leqv k'.l k'.lbvB k'.wb k'.t1m k'.t2m := by assumption)
    (hlsg : ∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v := by assumption)
    (hhm : σ'.hm = σ.hm := by first | rfl | assumption)
    (hcx : ConLecheX86.F2.Prove.Kept.MemoTable.CtxSame σ σ' := by first | exact ⟨rfl, rfl, rfl⟩ | assumption)
    (hxr2 : σ'.xrec2 = σ.xrec2 := by first | rfl | assumption) (hxo2 : σ'.x2Off = σ.x2Off := by first | rfl | assumption) :
    keptOKW L2 fe img' k' σ' := by
  have hEold : ∀ h, IsE σ.store h → σ.store.smallAt h = false →
      img'.us.getD (h + 4) 0#32 = img.us.getD (h + 4) 0#32 ∧
        img'.us.getD (h + 5) 0#32 = img.us.getD (h + 5) 0#32 :=
    fun h hE hsm => lgrow_e_word hok hok' hx hg hE hsm
  have hCold : ∀ h, ConLecheX86.Prove.View.IsConstN σ.store h →
      img'.us.getD (h + 6) 0#32 = img.us.getD (h + 6) 0#32 ∧
        img'.us.getD (h + 7) 0#32 = img.us.getD (h + 7) 0#32 :=
    fun h hC => lgrow_const_word hok hok' hx hg hC
  have hEnew : ∀ h, IsE σ'.store h → ¬ IsE σ.store h → σ'.store.smallAt h = false →
      img'.us.getD (h + 4) 0#32 = 0#32 ∧ img'.us.getD (h + 5) 0#32 = 0#32 := by
    intro h hE' hE hsm
    obtain ⟨v, hv⟩ := hE'
    have h0 : u64At img'.us (h + 2 * 2) = 0#64 :=
      lfresh_word_of (w := 2) hx hfresh hv (fun hc => hE ⟨v, hc⟩)
        (two_mem_cache2_e v (small_of_smallAt hv hsm))
        (fun hc => not_isL_of_isE_atL ⟨v, hv⟩ hc.2)
    exact units_of_u64At_zero (by lia) (by rw [show h + 4 = h + 2 * 2 by lia]; exact h0)
  have hCnew : ∀ h, ConLecheX86.Prove.View.IsConstN σ'.store h → ¬ ConLecheX86.Prove.View.IsConstN σ.store h →
      img'.us.getD (h + 6) 0#32 = 0#32 ∧ img'.us.getD (h + 7) 0#32 = 0#32 := by
    intro h hC' hC
    obtain ⟨n, us, hv⟩ := hC'
    have h0 : u64At img'.us (h + 2 * 3) = 0#64 :=
      lfresh_word_of (w := 3) hx hfresh hv (fun hc => hC ⟨n, us, hc⟩) (three_mem_cache2_const n us)
        (fun hc => absurd hc.1 (by lia))
    exact units_of_u64At_zero (by lia) (by rw [show h + 6 = h + 2 * 3 by lia]; exact h0)
  have ht11 : ConLecheX86.F2.Prove.View.T11Rel σ' img'.us := by
    refine ⟨?_, ?_, ?_⟩
    · intro h hL
      have hc := hls.cell h (isL_of_isLevelNL hL)
      exact hc
    · intro h hd
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hd
      exact isLevelN_of_isLL (hls.dom h v hv)
    · intro h
      rw [hlnz]
      exact hk.1.t11.lnz h
  have hsmk : ∀ g, (σ.t1.get? g ≠ none ∨ σ.t2.get? g ≠ none) → σ'.store.smallAt g = σ.store.smallAt g := by
    intro g hg'
    have hE : IsE σ.store g := by
      rcases hg' with h1 | h2
      · exact hk.1.krel.t12.t1dom g (Option.ne_none_iff_isSome.mp h1)
      · exact hk.1.krel.t12.t2dom g (Option.ne_none_iff_isSome.mp h2)
    obtain ⟨v, hv⟩ := hE
    exact ConLecheX86.F2.Prove.Kept.smallAt_grow hx hv
  have hcnt := (RState.count_law L2 σ).2.2.2.2.1 σ'.store hsmk
  have hc1 : σ'.cnt1 = σ.cnt1 := by
    have e : σ'.cnt1 = ({ σ with store := σ'.store } : RState).cnt1 := by
      unfold RState.cnt1; rw [ht1]
    rw [e]; exact hcnt.1
  have hc2 : σ'.cnt2 = σ.cnt2 := by
    have e : σ'.cnt2 = ({ σ with store := σ'.store } : RState).cnt2 := by
      unfold RState.cnt2; rw [ht2]
    rw [e]; exact hcnt.2
  refine
    ⟨{ krel := ?_
       t89 := ConLecheX86.F2.Compose.LinkF8.T89Rel.grow hk.1.t89 hct hcv hx hCold hCnew
       t11 := ht11
       side := hside
       leqvVals := hvals
       inst := ?_
       walkLen := ?_
       stamps := ?_
       lrel := by rw [hkl]; exact LocRel.of_eq hk.1.lrel hloc hlgen hllog
       lbound := by rw [hkl]; exact hk.1.lbound
       hbound := by rw [hkm]; exact hk.1.hbound
       lbvLen := by rw [hklbv]; exact hk.1.lbvLen
       lbvFit := by rw [hklbB]; exact hk.1.lbvFit
       lbvOK := by
         show ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨k'.lbvB, k'.lbv⟩ σ'.store
         rw [hklbB, hklbv]
         exact lbvOK_ext hk.1.lbvOK hok.wf2 hx
       geom := hgeom },
     { live := ?_
       wfit := ?_
       lsBack := hls.back
       liveT89 := ?_
       liveRB := ?_
       maxNat := ?_
       limbLen := by rw [hklimb.1]; exact hk.2.limbLen
       bools := by
         obtain ⟨nil, h0, h1, h2⟩ := hk.2.bools
         rw [hklimb.2.1, hklimb.2.2]
         exact ⟨nil, hx.node? h0, hx.node? h1, hx.node? h2⟩
       lit := by
         rw [hklr]
         exact ⟨ConLecheX86.Prove.View.LitBasisWk.of_decl hfl.1 hk.2.lit.1,
           ConLecheX86.Prove.View.LitResOK.of_flags hfl.2.1 hfl.2.2 hk.2.lit.2⟩
       res := ConLecheX86.Prove.View.RBase.step hk.2.res hx hfl.1 hfl.2.1 hfl.2.2 hR
       lrHi := by rw [hklr]; exact hk.2.lrHi
       llive := LocLive.of_loc hk.2.llive hloc hx
       mem := by
         rw [hkm]
         have hm := hk.2.mem.ext hok.wf hx hfl.1
         exact ⟨hm.1, ConLecheX86.F2.Prove.Kept.MemoTable.FrOK.lsUp hm.2 hlsg hhm hcx⟩ }⟩
  · rw [hkx, hkp, hkt1m, hkt2m, hkm]
    exact ConLecheX86.F2.Prove.Kept.KRel.grow hk.1.krel ht1 ht2 hc1 hc2 hxr hxl hpr hpl hx hEold hEnew hxq hcx.2.1 (hx2 := hxr2) (ho2 := hxo2)
  · intro key
    rw [hinst]
    exact hk.1.inst key
  · rw [hkwalk]; exact hk.1.walkLen
  · rw [hkgen, hkwalk]; exact hk.1.stamps
  · refine ⟨fun e sl key v hget => ConLecheX86.Prove.F7.LiveE.ext hx (hk.2.live.1 e sl key v (hmem e sl key v hget)), hk.2.live.2.mono (fun p q h => ?_) hx⟩
    unfold RState.getW RState.xGet at h ⊢
    rwa [hxr, hxr2] at h
  · rw [hkwb]; exact hk.2.wfit
  · intro h v hor
    rw [hct, hcv] at hor
    exact ConLecheX86.Prove.F7.LiveE.ext hx (hk.2.liveT89 h v hor)
  · intro key v hget
    exact ConLecheX86.Prove.F7.LiveE.ext hx (hk.2.liveRB key v (hrb key v hget))
  · rw [hmx]; exact hk.2.maxNat

/-- The level call of `lvl_equiv`: the state also writes `leqvC` and the kept image its T12 table, whose two
facts come with the put. -/
theorem keptOKW_of_leqv_step {L2 : Lim2} {fe : EnvV} {img img' : StoreImg2} {k k' : KeptW} {σ σ' : RState}
    (hk : keptOKW L2 fe img k σ) (hok : StoreImgOK2 σ.store img) (hok' : StoreImgOK2 σ'.store img')
    (hls : ConLecheX86.F2.Prove.Lvl.LvlC.LsRel σ' img'.us)
    (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow σ'.store img img') (hx : σ.store.Ext σ'.store)
    (hfresh : ∀ (h : Handle) (ent : Entry), σ'.store.nodes[h]? = some ent →
      σ.store.nodes[h]? = none → ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 ent.node,
        u64At img'.us (h + 2 * w) = 0#64 ∨
        (w = 2 ∧ ConLecheX86.Prove.Lvl.LvlC.IsL σ'.store h ∧ img'.us.getD (h + 5) 0#32 = 0#32))
    (honly : σ' = { σ with store := σ'.store, lsimp := σ'.lsimp, leqvC := σ'.leqvC })
    (hkeq : k' = { k with leqv := k'.leqv })
    (hside : ConLecheX86.Prove.View.SideRel σ' k'.rule k'.leqv)
    (hvals : ConLecheX86.Prove.View.LeqvVals k'.leqv)
    (hfl : σ'.store.decl = σ.store.decl ∧ σ'.store.natRes = σ.store.natRes ∧ σ'.store.strRes = σ.store.strRes)
    (hR : ConLecheX86.Prove.View.StoreStepR σ.store σ'.store)
    (hgq : k'.leqv.base = k.leqv.base ∧ k'.leqv.lg = k.leqv.lg ∧
      k'.leqv.ws.length = k.leqv.ws.length)
    (hlsg : ∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v := by assumption) :
    keptOKW L2 fe img' k' σ' :=
  keptOKW_of_lstep hk hok hok' hls hg hx hfresh
    (by rw [honly]) (by rw [honly]) (by rw [honly]) (by rw [honly]) (by rw [honly]; rfl)
    (by rw [honly]) (by rw [honly]) (by rw [honly]) (by rw [honly]) (by rw [honly])
    (fun key v h => by rw [honly] at h; exact h) (by rw [honly])
    (fun e sl key v h => by rw [honly] at h; exact h)
    (by rw [hkeq]) (by rw [hkeq]) (by rw [hkeq]) (by rw [hkeq]) (by rw [hkeq])
    ⟨by rw [hkeq], by rw [hkeq], by rw [hkeq]⟩ hside hvals (by rw [hkeq]) hfl hR
    (by rw [hkeq]) (by rw [hkeq]) (by rw [honly])
    (hkl := by rw [hkeq]) (hklbB := by rw [hkeq]) (hklbv := by rw [hkeq])
    (hloc := by rw [honly]) (hlgen := by rw [honly]) (hllog := by rw [honly]) (hkm := by rw [hkeq]) (hhm := by rw [honly])
    (hcx := by rw [honly]; exact ⟨rfl, rfl, rfl⟩) (hxr2 := by rw [honly]) (hxo2 := by rw [honly])
    (hgeom := by
      have h := KeptGeomOK.of_side hk.1.geom ⟨rfl, rfl, rfl⟩ hgq
      rw [show k'.x = k.x from by rw [hkeq], show k'.p = k.p from by rw [hkeq],
        show k'.rule = k.rule from by rw [hkeq], show k'.l = k.l from by rw [hkeq],
        show k'.lbvB = k.lbvB from by rw [hkeq], show k'.wb = k.wb from by rw [hkeq],
        show k'.t1m = k.t1m from by rw [hkeq], show k'.t2m = k.t2m from by rw [hkeq]]
      exact h)

end ConLecheX86.F2.Prove.View
