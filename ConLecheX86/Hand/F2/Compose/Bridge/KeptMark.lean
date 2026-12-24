import ConLecheX86.F2.Compose.Bridge.KeptWhole
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.View.Laws.PutLaws
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.Prove.Kept.ModelX
import ConLecheX86.Prove.Kept.ModelPair
import ConLecheX86.Prove.Kept.LocRelSteps
import ConLecheX86.Prove.View.RBits
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.Prove.View.LitBasisDef
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.LitFlags
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.M1.LinkBase
import ConLecheX86.M2.MarkS
import ConLecheX86.M4a.ResWalk

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Bridge.KeptMark

/-- **The marking walk changes only the R set**, at either view. -/
theorem mark_store {st st' : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool} {h : Handle} {b : Bool}
    (hr : resMarkH st V lN lS h = some (b, st')) : st' = { st with res := st'.res } := by
  by_cases hV : V.ovl = []
  · unfold resMarkH at hr
    have ho : V.ovl.isEmpty = true := by rw [hV]; rfl
    simp only [ho, ite_true, Option.map_eq_some_iff] at hr
    obtain ⟨⟨b', r⟩, -, heq⟩ := hr
    simp only [Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    rfl
  · have e := ConLecheX86.Link.Kept.resMarkH_ovl hV hr
    subst e
    rfl

/-- The store's literal flags are the view's literal walks, at a boundary view (`KeptMore.lit`). -/
theorem natLit_res {st : Store} {fe : EnvV} {lr : BitVec 64} (hV : fe.ovl = [])
    (h : ConLecheX86.Prove.View.LitBasisWk st fe lr ∧ ConLecheX86.Prove.Store.LitResOK st lr) :
    natLitH st fe fe.wk = st.natRes ∧ litFlagsH st fe fe.wk = st.strRes := by
  have e1 := ConLecheX86.Prove.View.natLitH_eq_found st (fe := fe) (E := fe.base) (wk := fe.wk) rfl rfl
  have e2 := ConLecheX86.Prove.View.litFlagsH_eq_found st (fe := fe) (E := fe.base) (wk := fe.wk) rfl rfl
  rw [ConLecheX86.Prove.View.ofT_eq_of_ovl hV] at e1 e2
  rw [e1, e2]
  obtain ⟨b1, b2⟩ := h.1
  obtain ⟨r1, r2⟩ := ConLecheX86.Prove.F7.LitOk.litResOK_iff.mp h.2
  exact ⟨b1.symm.trans r1, b2.symm.trans r2⟩

/-- **The R-bit basis after the marking walk**: at a boundary view by `RBase.resMarkH`, under an overlay the store
is the call's. -/
theorem mark_rbase {st st' : Store} {fe : EnvV} {lr : BitVec 64} {h : Handle} {e : ConLeche.Expr} {b : Bool}
    (hwf : st.WF) (hR : ConLecheX86.Prove.View.RBase st fe)
    (hlit : ConLecheX86.Prove.View.LitBasisWk st fe lr ∧ ConLecheX86.Prove.Store.LitResOK st lr)
    (hd : st.decodeE h = some e)
    (hr : resMarkH st fe (natLitH st fe fe.wk) (litFlagsH st fe fe.wk) h = some (b, st')) :
    ConLecheX86.Prove.View.RBase st' fe := by
  by_cases hV : fe.ovl = []
  · obtain ⟨hN, hS⟩ := natLit_res hV hlit
    rw [hN, hS] at hr
    exact ConLecheX86.Prove.View.RBase.resMarkH hwf hR rfl rfl hV hd hr
  · have e' := ConLecheX86.Link.Kept.resMarkH_ovl hV hr
    subst e'
    exact hR

/-- **Fresh units keep the pads**: `FreshW` changes only units at node handles, and a pad is covered by no
node. -/
theorem kpads_of_freshW {st st' : Store} {img img' : ConLecheX86.Prove.Store.StoreImg2}
    (hst : st' = { st with res := st'.res })
    (hw : ConLecheX86.F2.Prove.Kept.Fresh.FreshW st img.us img'.us) :
    ConLecheX86.F2.Prove.F7.KPadsKept st st' img img' := by
  intro u _ hpad
  rcases hw.2 u with h | ⟨hn, -⟩
  · exact h
  · exfalso
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨ent, hent, -⟩ := Option.map_eq_some_iff.mp hv
    have hent' : st'.nodes[u]? = some ent := by rw [hst]; exact hent
    exact hpad.2 u ent hent' ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (ConLecheX86.Model.Node.units_pos _)⟩

/-- The model state's parts a put keeps, at the marked store: the kept tables' relation (`KRel`), T15's
(`LocRel`), the memo and local-way liveness. -/
theorem mark_rels {L2 : Lim2} {σ : ConLecheX86.Model.RState} {st' : Store} {us us' : List (BitVec 32)}
    {t1m t2m : ConLecheX86.Prove.Store.SideImg} {t : ConLecheX86.Prove.Kept.XImg} {p : ConLecheX86.Prove.Kept.PairImg} {h : ConLecheX86.F2.Prove.Kept.PairHome.HImg}
    {l : ConLecheX86.Prove.Kept.LImg}
    (hwf : σ.store.WF2) (hst : st' = { σ.store with res := st'.res })
    (hw : ConLecheX86.F2.Prove.Kept.Fresh.FreshW σ.store us us')
    (hr : ConLecheX86.F2.Prove.Kept.KRel L2 σ us t1m t2m t p h) (hl : ConLecheX86.Prove.Kept.LocRel σ l)
    (hlive : ConLecheX86.Compose.Bridge.Kept.MemoLive σ)
    (hll : ConLecheX86.Prove.Kept.LocLive σ) :
    ConLecheX86.F2.Prove.Kept.KRel L2 { σ with store := st' } us' t1m t2m t p h ∧
      ConLecheX86.Prove.Kept.LocRel { σ with store := st' } l ∧
      ConLecheX86.Compose.Bridge.Kept.MemoLive { σ with store := st' } ∧
      ConLecheX86.Prove.Kept.LocLive { σ with store := st' } := by
  have hext : σ.store.Ext st' := by rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
  refine ⟨⟨hr.t12.fresh hwf hst hw, hr.x.store st', hr.pair.store st'⟩, { hl with }, ?_, ?_⟩
  · exact ⟨fun e sl k v hk => ConLecheX86.Prove.F7.LiveE.ext hext (hlive.1 e sl k v hk), hlive.2.mono (fun _ _ h => h) hext⟩
  · exact fun j w₀ w₁ hj =>
      ⟨fun w hw => ConLecheX86.Prove.F7.LiveE.ext hext ((hll j w₀ w₁ hj).1 w hw),
        fun w hw => ConLecheX86.Prove.F7.LiveE.ext hext ((hll j w₀ w₁ hj).2 w hw)⟩

/-- **The map's whole representation after a marking call** (`resolve_preM`'s middle step, over the map). -/
theorem wholeRepM_mark [X86WP.XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {fe : EnvV} {x : ConLecheX86.F2.Prove.View.WholeImg}
    {σ : ConLecheX86.Model.RState} {h : Handle} {st' : Store} {img' : ConLecheX86.Prove.Store.StoreImg2}
    (hk : ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 fe x σ) (hd : (σ.store.decodeE h).isSome)
    (hr : resMarkH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some (true, st'))
    (hok' : ConLecheX86.Prove.Store.StoreImgOK2 st' img')
    (hfw : ConLecheX86.F2.Prove.Kept.Fresh.FreshWords σ.store x.img img') :
    ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 fe { x with img := img' } { σ with store := st' } := by
  obtain ⟨himg, hT, henv, hH, hK, hM⟩ := hk
  have hst := mark_store hr
  have hext : σ.store.Ext st' := by rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
  have hput : ConLecheX86.F2.Compose.Bridge.Kept.StorePut σ.store st' x.img img' :=
    ⟨hst, hfw.1, ConLecheX86.F2.Compose.Bridge.Kept.putWords_of_freshW hfw.2⟩
  have hstep : ConLecheX86.F2.Compose.Bridge.Kept.PutStep σ { σ with store := st' } x.img img' := ⟨hput, rfl⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  have hR := mark_rbase himg.wf hM.res hM.lit he hr
  obtain ⟨hkrel, hlrel, hlive, hllive⟩ := mark_rels himg.wf2 hst hfw.2 hK.krel hK.lrel hM.live hM.llive
  exact ⟨hok', ConLecheX86.F2.Prove.View.law_t_put_of_freshW hT himg hok' hput hfw.2,
    ConLecheX86.F2.Prove.View.law_env_put henv himg hok' hput, L.h_step hH hext,
    ConLecheX86.F2.Compose.Bridge.Kept.keptOKW_putStep (t := x.kept.x) (p := x.kept.p) (h := x.kept.mem.fr.home) (l := x.kept.l)
      (m1 := x.kept.t1m) (m2 := x.kept.t2m) hK himg hstep hkrel hlrel rfl rfl rfl rfl rfl rfl rfl rfl hK.hbound.1,
    ConLecheX86.F2.Compose.Bridge.KeptM.keptMore_putStepM (t := x.kept.x) (p := x.kept.p) (h := x.kept.mem.fr.home) (l := x.kept.l)
      (m1 := x.kept.t1m) (m2 := x.kept.t2m) hM hstep hlive hllive hR himg.wf⟩

end ConLecheX86.F2.Compose.Bridge.KeptMark
