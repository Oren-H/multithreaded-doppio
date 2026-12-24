import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterAt
import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterKept
import ConLecheX86.F2.FlushCone.Cap16.PromoteStepCM
import ConLecheX86.F2.Prove.View.KeptMoreZeroed
import ConLecheX86.F2.Prove.F9.ClCheckCapRetopD
import ConLecheX86.F2.FlushCone.Cap16.PromoteLawCM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.ZeroKept

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Model (Store RState EnvV EnvT Wk Handle)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.View (foundBaseWk LitBasisWk RBase)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.Prove.Store (LitResOK)
open ConLecheX86.F2.Prove.View.WholeM (KeptMore)
open ConLecheX86.F2.Prove.KeptMoreZeroed (flushZeroSt keptMore_congr_kept)

/-! ## 1. The table's lookup under the renaming, and the literal basis -/

theorem findH_mapH_isSome (st : Store) (E : EnvT) (ρ : Handle → Handle) (n : Handle) :
    ((E.mapH ρ).findH st n).isSome = (E.findH st n).isSome := by
  rw [ConLecheX86.Link.Kept.findH_mapH (st := st) (st' := st) (E := E) (ρ := ρ) (n := n) rfl]
  cases E.findH st n <;> rfl

theorem foundBaseWk_mapH (st : Store) (fe : EnvV) (ρ : Handle → Handle) (ks : List ConLecheX86.Model.WkN) :
    foundBaseWk st { fe with base := fe.base.mapH ρ } ks = foundBaseWk st fe ks := by
  unfold foundBaseWk
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.all_cons, ih]
    show ((((fe.base.mapH ρ)).findH st (fe.wk.get k)).isSome && _) = _
    rw [findH_mapH_isSome]

theorem findH_of_declOf {st st' : Store} (E : EnvT) {n : Handle} (hd : st'.declOf n = st.declOf n) :
    E.findH st' n = E.findH st n := by
  unfold EnvT.findH
  rw [hd]

theorem foundBaseWk_of_declOf {st st' : Store} {K : Handle → Bool} (fe : EnvV)
    (ks : List ConLecheX86.Model.WkN) (hd : ∀ n : Handle, K n = true → st'.declOf n = st.declOf n)
    (hwkb : ∀ k ∈ ks, K (fe.wk.get k) = true) :
    foundBaseWk st' fe ks = foundBaseWk st fe ks := by
  unfold foundBaseWk
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.all_cons, ih (fun k' h' => hwkb k' (by simp [h']))]
    rw [findH_of_declOf fe.base (hd (fe.wk.get k) (hwkb k (by simp)))]

theorem litBasisWk_ren {st st' : Store} {fe : EnvV} {lr : BitVec 64} {ρ : Handle → Handle}
    {K : Handle → Bool} (hd : ∀ n : Handle, K n = true → st'.declOf n = st.declOf n)
    (hwkb : ∀ k : ConLecheX86.Model.WkN, K (fe.wk.get k) = true) (h : LitBasisWk st fe lr) :
    LitBasisWk st' { fe with base := fe.base.mapH ρ } lr := by
  unfold LitBasisWk at h ⊢
  rw [foundBaseWk_mapH, foundBaseWk_mapH, foundBaseWk_mapH,
    foundBaseWk_of_declOf _ _ hd (fun k _ => hwkb k), foundBaseWk_of_declOf _ _ hd (fun k _ => hwkb k),
    foundBaseWk_of_declOf _ _ hd (fun k _ => hwkb k)]
  exact h

theorem envOK_of_rbase {st : Store} {E : EnvT} {wk : Wk} {env : ConLeche.Env}
    (hv : EnvOKV st (EnvV.ofT E wk) env) (hd : ConLecheX86.Link.Kept.DeclRes st env)
    (hl : ConLecheX86.Link.Kept.LitRes st env) : EnvOK st E env where
  decode := by
    have h := hv.decode
    simp only [EnvV.decode, EnvV.ofT, List.mapM_nil] at h
    cases hc : EnvT.decode st E with
    | none =>
      rw [hc] at h
      have h' : (none : Option ConLeche.Env) = some env := h
      exact absurd h' (by simp)
    | some e =>
      rw [hc] at h
      have he : (some e : Option ConLeche.Env) = some env := h
      first
        | exact he
        | exact hc.trans he
  find := fun n N hN => by simpa [EnvV.findV, EnvV.ofT] using hv.find n N hN
  word := fun n hn => by
    obtain ⟨N, hN, hsome⟩ := hd n hn
    have hf : (E.findH st n).bind st.decCI = env.find? N := by
      simpa [EnvV.findV, EnvV.ofT] using hv.find n N hN
    cases hc : E.findH st n with
    | none =>
      rw [hc] at hf
      rw [← hf] at hsome
      exact absurd hsome (by simp)
    | some c =>
      refine ⟨N, c, hN, rfl, ?_⟩
      rw [hc] at hf
      rw [show st.decCI c = env.find? N from hf]
      exact hsome
  natRes := hl.nat
  strRes := hl.str

section Fields
variable (K : Handle → Bool) (st' : Store) (σ : RState)

private theorem fl_store : (flushZeroSt K st' σ).store = st' := rfl
private theorem fl_lsimp :
    (flushZeroSt K st' σ).lsimp = σ.lsimp.keep (fun a b => K a && K b) := rfl
private theorem fl_constTy :
    (flushZeroSt K st' σ).constTy = σ.constTy.keep (fun a b => K a && (b == 1 || K b)) := rfl
private theorem fl_constVal :
    (flushZeroSt K st' σ).constVal = σ.constVal.keep (fun a b => K a && K b) := rfl
private theorem fl_ruleC : (flushZeroSt K st' σ).ruleC = ∅ := rfl
private theorem fl_spareC : (flushZeroSt K st' σ).spareC = ∅ := rfl
private theorem fl_loc : (flushZeroSt K st' σ).loc = ∅ := rfl

end Fields

/-- **`LiveE` where the node is the same**. -/
private theorem liveE_of_node {st st' : Store} {h : Handle} (hn : st'.node? h = st.node? h)
    (hl : ConLecheX86.Prove.F7.LiveE st h) : ConLecheX86.Prove.F7.LiveE st' h := by
  unfold ConLecheX86.Prove.F7.LiveE Store.viewE? at hl ⊢
  rw [hn]
  exact hl

private theorem fl_live {M : LMap} {fe : EnvV} {k : KeptW} {σ : RState} {st' : Store} {K : Handle → Bool}
    (h : KeptMore M fe k σ) (hnode : ∀ g, K g = true → st'.node? g = σ.store.node? g) :
    ∀ (e : Bool) (sl : Slot) (key v : Handle),
      (((flushZeroSt K st' σ).memos e).get sl).get? key = some v →
      ConLecheX86.Prove.F7.LiveE (flushZeroSt K st' σ).store v := by
  intro e sl key v hv
  cases e
  · cases sl
    · obtain ⟨h0, hp⟩ :=
        Memo.get?_keep (show (σ.t2.keep fun a b => K a && K b && !σ.store.smallAt a).get? key = some v from hv)
      simp only [Bool.and_eq_true] at hp
      exact liveE_of_node (hnode v hp.1.2) (h.live.1 false .whnfCore key v h0)
    · exact absurd (show (none : Option Handle) = some v from hv) (by simp)
    · exact absurd (show ((∅ : Std.HashMap Handle XRec)[key]?.bind (·.whnfP)).or ((FormSets.look {} key).bind fun w => ({ whnfP := some w } : XRec).whnfP) = some v from hv) (by simp [FormSets.look_empty])
    · obtain ⟨h0, hp⟩ :=
        Memo.get?_keep (show (σ.t1.keep fun a b => K a && K b && !σ.store.smallAt a).get? key = some v from hv)
      simp only [Bool.and_eq_true] at hp
      exact liveE_of_node (hnode v hp.1.2) (h.live.1 false .infer key v h0)
    · exact absurd (show ((∅ : Std.HashMap Handle XRec)[key]?.bind (·.inferIOP)).or ((FormSets.look {} key).bind fun w => ({ whnfP := some w } : XRec).inferIOP) = some v from hv) (by simp [FormSets.look_empty])
  · cases sl
    · exact absurd (show (∅ : Std.HashMap Handle XRec)[key]?.bind (·.whnfCoreE) = some v from hv) (by simp)
    · exact absurd (show (none : Option Handle) = some v from hv) (by simp)
    · exact absurd (show (∅ : Std.HashMap Handle XRec)[key]?.bind (·.whnfE) = some v from hv) (by simp)
    · exact absurd (show (∅ : Std.HashMap Handle XRec)[key]?.bind (·.inferE) = some v from hv) (by simp)
    · exact absurd (show (∅ : Std.HashMap Handle XRec)[key]?.bind (·.inferIOE) = some v from hv) (by simp)

/-! ## 3. The twin: `KeptMore` across the flush, AT THE RENAMED VIEW -/

theorem keptMore_flushRen {M : LMap} {fe : EnvV} {k : KeptW} {σ : RState} {st' : Store}
    {K : Handle → Bool} {P : ConLeche.Env} {ρ : Handle → Handle} {m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg}
    (h : KeptMore M fe k σ)
    (hk : ConLecheX86.Link.Kept.DecKept σ.store st' K)
    (hnode : ∀ g, K g = true → st'.node? g = σ.store.node? g)
    (hb : EnvOK st' (fe.base.mapH ρ) P) (hwk : WkOK st' fe.wk)
    (hres : st'.ResOK P) (hctx : st'.ctx = [])
    (hdecl : ∀ n : Handle, K n = true → st'.declOf n = σ.store.declOf n)
    (hwkb : ∀ kk : ConLecheX86.Model.WkN, K (fe.wk.get kk) = true) (hlit2 : LitResOK st' k.lr)
    (hbt : K k.bt.toNat = true) (hbf : K k.bf.toNat = true)
    (hnil : ∀ nil : Handle, σ.store.node? nil = some (.ls []) → K nil = true)
    (hmem : ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK { fe with base := fe.base.mapH ρ } (flushZeroSt K st' σ) m) :
    KeptMore M { fe with base := fe.base.mapH ρ } { k with mem := m } (flushZeroSt K st' σ) where
  live := ⟨fl_live h hnode, .none fun p => by simp [RState.getW, RState.xGet, FormSets.look_empty, flushZeroSt, RState.flushT2]⟩
  wfit := h.wfit
  lsBack u v hv := by
    rw [fl_lsimp] at hv
    obtain ⟨h0, hp⟩ := ConLecheX86.Model.Memo.get?_keep hv
    simp only [Bool.and_eq_true] at hp
    obtain ⟨lu, h1, h2⟩ := h.lsBack u v h0
    exact ⟨lu, hk.l u lu hp.1 h1, hk.l v (Level.simplify lu) hp.2 h2⟩
  liveT89 g v hv := by
    rw [fl_constTy, fl_constVal] at hv
    rcases hv with ⟨hv, h1⟩ | hv
    · obtain ⟨h0, hp⟩ := ConLecheX86.Model.Memo.get?_keep hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      exact liveE_of_node (hnode v (hp.2.resolve_left h1)) (h.liveT89 g v (Or.inl ⟨h0, h1⟩))
    · obtain ⟨h0, hp⟩ := ConLecheX86.Model.Memo.get?_keep hv
      simp only [Bool.and_eq_true] at hp
      exact liveE_of_node (hnode v hp.2) (h.liveT89 g v (Or.inr h0))
  liveRB _ _ hv := absurd hv (RState.no_rule (fl_ruleC K st' σ) (fl_spareC K st' σ))
  maxNat := h.maxNat
  limbLen := h.limbLen
  bools := by
    obtain ⟨nil, h0, h1, h2⟩ := h.bools
    rw [fl_store]
    exact ⟨nil, by rw [hnode nil (hnil nil h0)]; exact h0, by rw [hnode _ hbt]; exact h1,
      by rw [hnode _ hbf]; exact h2⟩
  lit := by
    rw [fl_store]
    exact ⟨litBasisWk_ren hdecl hwkb h.lit.1, hlit2⟩
  res := by
    rw [fl_store]
    exact ConLecheX86.Prove.View.RBase.of_envOK hctx hb hwk hres
  lrHi := h.lrHi
  llive := ConLecheX86.Prove.Kept.LocLive.of_empty (fl_loc K st' σ)
  mem := hmem

/-! ## 4. (k2) at the instance -/

section
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf)
open ConLecheX86.F2.Prove.Cap16.ZeroAfter (ZavPre pureW_before)

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

theorem zavKeptMore_at (hpt : ∀ S B s g, RV.pt S B s g = g.o.2.promoTop.toNat) :
    ConLecheX86.F2.Prove.Cap16.ZeroAfter.ZavKeptMoreAt M F11 Front Lw L W DF (RV := RV)
      (promote := promote) scan := by
  intro S B d s' g' w gw aw hpre hdcl hlw
  have hWst := hpre.2.1
  have hp := hpre.2.2.1
  obtain ⟨hbt, hbf, hnil⟩ := hlw
  have hW := pureW_before M F11 Front Lw L W DF scan hp
  have hKM := hW.1.2.2.2.2.2
  have hwf : w.s.core.store.WF := hW.1.1.wf2.toWF
  have hpost := hp.2.2.2.2.2.1
  have hspec := hpost.2.1
  have hlit2 : LitResOK w.st2 w.g.w.kept.lr := hpost.2.2.2.2.2.2.2.1
  have hag : ConLecheX86.Model.Cap16.NodesAgree (W.store w.s) w.st2 (RV.pt S B w.s w.g) := hspec.low
  have hnodes : ∀ h, h < RV.pt S B w.s w.g → w.st2.node? h = (W.store w.s).node? h :=
    hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hA3 : ∀ env : ConLeche.Env, ConLecheX86.Model.Store.ResOK env (W.store w.s) →
      EnvOK (W.store w.s) (fvW w.s).base env →
      ConLecheX86.Model.Store.ResOK env w.st2 ∧
        EnvOK w.st2 ((fvW w.s).base.mapH w.rho) env := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hWst w.s, hpt S B w.s w.g] at hag hnodes
  rw [hWst w.s] at hA3
  obtain ⟨env, hv, hr, hdr, hlr⟩ := hKM.res.closed hp.2.2.1.inl.ctx
  have hbase : EnvOK w.s.core.store (fvW w.s).base env := envOK_of_rbase hv hdr hlr
  obtain ⟨hres2, hb2⟩ := hA3 env hr hbase
  have hk : ConLecheX86.Link.Kept.DecKept w.s.core.store w.st2
      (fun h => decide (h < w.g.o.2.promoTop.toNat)) :=
    ConLecheX86.F2.Prove.Cap16.PartStep.decKept_of_agree hwf hag
  have hT := hp.2.2.1
  have hwkb : ∀ kk : ConLecheX86.Model.WkN, w.s.wk.get kk < w.g.o.2.promoTop.toNat :=
    fun kk => hT.wkinl.1 kk
  have hwk2 : WkOK w.st2 w.s.wk :=
    (ConLecheX86.Link.Kept.EnvOKV.ren hb2 hv.wk hk (fun kk => decide_eq_true (hwkb kk))).wk
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hp.2.1
  have hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top :=
    congrArg Prod.snd hp.2.1
  subst hs hg
  have hPtop : RV.pt S B w.s w.g ≤ w.st2.top := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hpt S B w.s w.g] at hPtop
  have hFK : ConLecheX86.F2.Prove.Kept.MemoTable.FlushKeep w.s.core.store w.st2 w.g.o.2.promoTop.toNat
      w.g.o.2.promoTop.toNat :=
    { agree := hag
      top := hPtop
      tiled := ConLecheX86.F2.Prove.Cap16.PartStep.tilesS2_of_tiles2
        hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      le := Nat.le_refl _ }
  have hfin := keptMore_flushRen (P := env) (ρ := w.rho) hKM hk
    (fun g hg => hnodes g (by simpa using hg)) hb2 hwk2 hres2 (hag.2.trans hT.inl.ctx)
    (fun n hn => hdcl n (by simpa using hn)) (fun kk => decide_eq_true (hwkb kk)) hlit2
    (by simpa using hbt) (by simpa using hbf) (fun nil hn => by simpa using hnil nil hn)
    (ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.flush hKM.mem hFK rfl rfl rfl rfl)
  refine keptMore_congr_kept
    (k0 := { w.g.w.kept with mem := ConLecheX86.F2.Prove.Kept.MemoTable.zeroImg w.g.w.kept.mem }) rfl rfl rfl rfl rfl
    ?_ (ConLecheX86.F2.Prove.F9.ClCheckCap.keptMore_retop _ _ (by rw [fl_store]; exact hspec.wf) hfin)
  exact (ConLecheX86.F2.Prove.F9.ClCheckCap.keptMore_retop _ _ (by rw [fl_store]; exact hspec.wf) hfin).mem

end

end ConLecheX86.F2.Prove.Cap16.ZeroKept
