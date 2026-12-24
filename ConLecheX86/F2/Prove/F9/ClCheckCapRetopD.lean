import ConLecheX86.F2.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.Hand.Kept.KeptTblRetop
import ConLecheX86.Prove.View.LitView

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model (Store RState EnvT EnvV)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Flush.Tiers (scrBase)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

/-! ## The retopped store: the same decodes everywhere, the same name words at names -/

section Store
variable {st : Store} (t c : Nat) (hwf : st.WF)
include hwf

private theorem rt_decodeE :
    (st.restrict (fun g => decide (g < st.top)) t c).decodeE = st.decodeE :=
  funext (ConLecheX86.Link.retop_decodeE hwf t c)

private theorem rt_decodeN :
    (st.restrict (fun g => decide (g < st.top)) t c).decodeN = st.decodeN :=
  funext (ConLecheX86.Link.retop_decodeN hwf t c)

private theorem rt_decodeL :
    (st.restrict (fun g => decide (g < st.top)) t c).decodeL = st.decodeL :=
  funext (ConLecheX86.Link.retop_decodeL hwf t c)

private theorem rt_liveE {v : ConLecheX86.Model.Handle} (h : ConLecheX86.Prove.F7.LiveE st v) :
    ConLecheX86.Prove.F7.LiveE (st.restrict (fun g => decide (g < st.top)) t c) v := by
  unfold ConLecheX86.Prove.F7.LiveE at h ⊢
  rw [ConLecheX86.Link.viewE_congr (K := fun _ => true)
    (fun g _ => ConLecheX86.Link.retop_node? hwf t c g) rfl]
  exact h

private theorem rt_stays {v : ConLecheX86.Model.Handle} (h : ConLecheX86.Prove.F7.LiveE st v) :
    (st.restrict (fun g => decide (g < st.top)) t c).viewE? v = st.viewE? v ∧ (st.restrict (fun g => decide (g < st.top)) t c).lbr v = st.lbr v := by
  refine ⟨ConLecheX86.Link.viewE_congr (K := fun _ => true) (fun g _ => ConLecheX86.Link.retop_node? hwf t c g) rfl, ?_⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  have hlt : v < st.top := by
    obtain ⟨ent, he, -⟩ := ConLecheX86.Prove.Store.node?_eq_some (ConLecheX86.Link.node?_of_viewE hw)
    exact hwf.lt_top he
  unfold Store.lbr
  rw [ConLecheX86.Link.restrict_hdrD st (fun g => decide (g < st.top)) t c (g := v) (decide_eq_true hlt)]

private theorem rt_decCV :
    (st.restrict (fun g => decide (g < st.top)) t c).decCV = st.decCV := by
  funext cv
  simp only [Store.decCV, Store.decNs, rt_decodeE t c hwf, rt_decodeN t c hwf]

private theorem rt_decFire :
    (st.restrict (fun g => decide (g < st.top)) t c).decFire = st.decFire := by
  funext f
  cases f <;> simp only [Store.decFire, Store.decLs, Store.decEs, rt_decodeE t c hwf, rt_decodeL t c hwf]

private theorem rt_decRule :
    (st.restrict (fun g => decide (g < st.top)) t c).decRule = st.decRule := by
  funext r
  simp only [Store.decRule, rt_decodeE t c hwf, rt_decodeN t c hwf, rt_decFire t c hwf]

private theorem rt_decCaps :
    (st.restrict (fun g => decide (g < st.top)) t c).decCaps = st.decCaps := by
  funext cp
  simp only [Store.decCaps, Store.decNs, rt_decodeN t c hwf]

private theorem rt_decPT :
    (st.restrict (fun g => decide (g < st.top)) t c).decPT = st.decPT := by
  funext pt
  simp only [Store.decPT, Store.decNs, rt_decodeE t c hwf, rt_decodeN t c hwf]

private theorem rt_decCI :
    (st.restrict (fun g => decide (g < st.top)) t c).decCI = st.decCI := by
  funext ci
  cases ci <;> simp only [Store.decCI, rt_decCV t c hwf, rt_decodeE t c hwf, rt_decodeN t c hwf,
    rt_decCaps t c hwf, rt_decRule t c hwf]

private theorem rt_envTDecode (E : EnvT) :
    E.decode (st.restrict (fun g => decide (g < st.top)) t c) = E.decode st := by
  simp only [EnvT.decode, rt_decCI t c hwf, rt_decPT t c hwf]

private theorem rt_envVDecode (V : EnvV) :
    V.decode (st.restrict (fun g => decide (g < st.top)) t c) = V.decode st := by
  simp only [EnvV.decode, rt_envTDecode t c hwf, rt_decCI t c hwf]

/-- A handle that decodes to a name has a node, so it lies below the top. -/
private theorem lt_top_of_decodeN {n : ConLecheX86.Model.Handle} {N : ConLeche.Name}
    (h : st.decodeN n = some N) : n < st.top := by
  cases hn : st.nodes[n]? with
  | some ent => exact hwf.lt_top hn
  | none =>
    have hv : st.viewN? n = none := by
      unfold Store.viewN? Store.node?
      rw [hn]
      rfl
    rw [Store.decodeN.eq_def, hv] at h
    simp at h

private theorem rt_findH (E : EnvT) {n : ConLecheX86.Model.Handle} (hn : n < st.top) :
    E.findH (st.restrict (fun g => decide (g < st.top)) t c) n = E.findH st n := by
  unfold EnvT.findH
  rw [ConLecheX86.Link.restrict_declOf, if_pos (by simpa using hn)]

private theorem rt_findV (V : EnvV) {n : ConLecheX86.Model.Handle} (hn : n < st.top) :
    V.findV (st.restrict (fun g => decide (g < st.top)) t c) n = V.findV st n := by
  unfold EnvV.findV
  rw [rt_findH t c hwf V.base hn]

/-- The view's facts at the retopped store: the view decodes and finds as before (every name handle is below the
top), the R bits are a subset of the old ones with the same decodes, the name words are the old ones or 0, and the
literal flags are the old ones. -/
private theorem rt_facts {V : EnvV} {env : ConLeche.Env} (hv : ConLecheX86.Model.EnvOKV st V env) (hr : ConLecheX86.Model.Store.ResOK env st)
    (hd : ConLecheX86.Link.Kept.DeclRes st env) (hl : ConLecheX86.Link.Kept.LitRes st env) :
    ConLecheX86.Model.EnvOKV (st.restrict (fun g => decide (g < st.top)) t c) V env ∧
      ConLecheX86.Model.Store.ResOK env (st.restrict (fun g => decide (g < st.top)) t c) ∧
      ConLecheX86.Link.Kept.DeclRes (st.restrict (fun g => decide (g < st.top)) t c) env ∧
      ConLecheX86.Link.Kept.LitRes (st.restrict (fun g => decide (g < st.top)) t c) env := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨hl.nat, hl.str⟩⟩
  · rw [rt_envVDecode t c hwf]
    exact hv.decode
  · intro n N hN
    rw [rt_decodeN t c hwf] at hN
    rw [rt_findV t c hwf _ (lt_top_of_decodeN hwf hN), rt_decCI t c hwf]
    exact hv.find n N hN
  · intro k
    rw [rt_decodeN t c hwf]
    exact hv.wk k
  · intro g hg
    rw [ConLecheX86.Link.restrict_resBit, Bool.and_eq_true] at hg
    obtain ⟨e, he, hres⟩ := hr g hg.2
    exact ⟨e, by rw [rt_decodeE t c hwf]; exact he, hres⟩
  · intro n hn
    rw [ConLecheX86.Link.restrict_declOf] at hn
    split at hn
    · obtain ⟨N, hN, hf⟩ := hd n hn
      exact ⟨N, by rw [rt_decodeN t c hwf]; exact hN, hf⟩
    · exact absurd rfl hn

/-- **`RBase` at the retopped store**: it speaks of the store with nothing open, which is retopped with it. -/
private theorem rt_rbase {fe : EnvV} (h : ConLecheX86.Prove.View.RBase st fe) :
    ConLecheX86.Prove.View.RBase (st.restrict (fun g => decide (g < st.top)) t c) fe := by
  obtain ⟨env, hv, hr, hd, hl⟩ := h
  exact ⟨env, rt_facts (st := st.withCtx []) t c (ConLecheX86.Link.wf_withCtx hwf []) hv hr hd hl⟩

/-- **The literal basis at the retopped store**: it reads the name words of the view's well-known handles, which
decode (`RBase`'s `WkOK`), so they lie below the top. -/
private theorem rt_litBasis {fe : EnvV} {lr : BitVec 64} (hR : ConLecheX86.Prove.View.RBase st fe)
    (h : ConLecheX86.Prove.View.LitBasisWk st fe lr) :
    ConLecheX86.Prove.View.LitBasisWk (st.restrict (fun g => decide (g < st.top)) t c) fe lr := by
  obtain ⟨_, hv, -, -, -⟩ := hR
  have hfb : ∀ ks, ConLecheX86.Prove.View.foundBaseWk (st.restrict (fun g => decide (g < st.top)) t c) fe ks =
      ConLecheX86.Prove.View.foundBaseWk st fe ks := by
    intro ks
    unfold ConLecheX86.Prove.View.foundBaseWk
    congr 1
    funext k
    have hk : st.decodeN (fe.wk.get k) = some k.name := (ConLecheX86.Link.decodeN_withCtx [] _).symm.trans (hv.wk k)
    rw [rt_findH t c hwf _ (lt_top_of_decodeN hwf hk)]
  unfold ConLecheX86.Prove.View.LitBasisWk at h ⊢
  rw [hfb, hfb, hfb]
  exact h

end Store

section
variable [XHost]

/-! ## The kept part's other invariants -/

/-- **`KeptMore M` at the retopped store**, at a free top `t` and capacity `c`: every table but the store is the
same, and every fact about the store carries by the lemmas above (the kept memo tables' clause by
`KeptTblOK.retop`). -/
theorem keptMore_retop {M : LMap} {fe : EnvV} {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState} (t c : Nat)
    (hwf : σ.store.WF) (h : ConLecheX86.F2.Prove.View.WholeM.KeptMore M fe k σ) :
    ConLecheX86.F2.Prove.View.WholeM.KeptMore M fe k
      { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } where
  live := ⟨fun e sl key v hv => rt_liveE t c hwf (h.live.1 e sl key v hv), h.live.2.stays (fun _ _ h => h) fun hl => rt_stays t c hwf hl⟩
  wfit := h.wfit
  lsBack u v hv := by
    obtain ⟨lu, h1, h2⟩ := h.lsBack u v hv
    dsimp only
    rw [rt_decodeL t c hwf]
    exact ⟨lu, h1, h2⟩
  liveT89 g v hv := rt_liveE t c hwf (h.liveT89 g v hv)
  liveRB key v hv := rt_liveE t c hwf (h.liveRB key v hv)
  maxNat := h.maxNat
  limbLen := h.limbLen
  bools := by
    obtain ⟨nil, h0, h1, h2⟩ := h.bools
    dsimp only
    refine ⟨nil, ?_, ?_, ?_⟩ <;> rw [ConLecheX86.Link.retop_node? hwf] <;> assumption
  lit := ⟨rt_litBasis t c hwf h.res h.lit.1,
    ConLecheX86.Prove.View.LitResOK.of_flags rfl rfl h.lit.2⟩
  res := rt_rbase t c hwf h.res
  lrHi := h.lrHi
  llive j w₀ w₁ hj :=
    ⟨fun w hw => rt_liveE t c hwf ((h.llive j w₀ w₁ hj).1 w hw),
     fun w hw => rt_liveE t c hwf ((h.llive j w₀ w₁ hj).2 w hw)⟩
  mem := ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.retop t c hwf h.mem

/-! ## Group (d) -/

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
