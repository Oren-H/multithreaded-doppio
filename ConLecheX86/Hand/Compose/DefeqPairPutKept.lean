import ConLecheX86.Hand.Compose.DefeqPairKept
import ConLecheX86.Hand.Prove.F7.DefeqPairPut
import ConLecheX86.F2.Compose.F7Edges.F7Edges10PmPut
import ConLecheX86.F2.Prove.Kept.PmPutMeets
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Prove.View.Laws.InstancesM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs)
open ConLecheX86.Hand.Prove.F7.DefeqPair

namespace ConLecheX86.Hand.Compose.DefeqPairKept

open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel FreshEnv)
open ConLecheX86.Compose.Bridge.Kept (envV_ovl_nil)
open ConLecheX86.F2.Compose.F7Edges10 (pmPost_store pm_model pm_loc pm_rbase pAfter_base pAfter_len)

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

omit [XHost] in
/-- `pm_put`'s post with both `F_NRES` bits clear: store and image unchanged. -/
theorem post_clear {px : ConLecheX86.F2.Prove.Kept.PmPut.Args}
    (ha : ConLecheX86.F2.Prove.Kept.nres px.fx.img.us px.a = false)
    (hb : ConLecheX86.F2.Prove.Kept.nres px.fx.img.us px.b = false) :
    ConLecheX86.F2.Prove.Kept.PmPut.Post px px.fx.st px.fx.img := by
  unfold ConLecheX86.F2.Prove.Kept.PmPut.Post
  rw [if_neg (by rw [ha]; exact Bool.false_ne_true), if_neg (by rw [hb]; exact Bool.false_ne_true)]
  exact ⟨rfl, rfl⟩

/-- **The PAIR's write in place of a knot view with a kept-table relation.** -/
theorem pairPutI_of_kept (K : KeptKRel L2 V) (F : FreshEnv L2 V K)
    (hlink : ∀ {x : ConLecheX86.F2.Prove.Kept.PmPut.Args} {s : RState} {m1 m2 : SideImg} {t : XImg} {st' : Store}
      {img' : StoreImg2},
      ConLecheX86.F2.Prove.Kept.KRel L2 s x.fx.img.us m1 m2 t x.p → s.store = x.fx.st →
      ConLecheX86.F2.Prove.Kept.TypePut.FreshOK x.fx → x.fx.h = x.a → (x.fx.st.decodeE x.b).isSome →
      1 ≤ x.a → x.a < 2 ^ 32 → x.b < 2 ^ 32 → x.gen = s.lgen → x.gen < 2 ^ 32 →
      ConLecheX86.F2.Prove.Kept.PmPut.Post x st' img' →
      ∃ s1 s', s.freshFor x.fx.V x.a = some s1 ∧
        (if s1.store.resBit x.a = true then ∃ s2, s1.freshFor x.fx.V x.b = some s2 ∧ s' = s2.putB x.fx.V x.e x.a x.b x.r
         else s' = s1.putB x.fx.V x.e x.a x.b x.r) ∧ s'.store = st' ∧
        ConLecheX86.F2.Prove.Kept.KRel L2 s' img'.us m1 m2 t (ConLecheX86.F2.Prove.Kept.PmPut.pAfter x img'))
    (hgeo : ∀ {k k' : V.Kept}, V.keptGeom k k' →
      (K.pi k').base = (K.pi k).base ∧ (K.pi k').ws.length = (K.pi k).ws.length) :
    PairPutI V (pairOfKept K) where
  geom h := hgeo h
  wacc h := (K.acc h.2.2.2.2).2.2.1
  put := by
    intro fe x σ e a b r hrep hla hlb hna hnb
    obtain ⟨hsok, htok, henv, hhok, hkept⟩ := id hrep
    obtain ⟨hfo, hname⟩ := F.ok hsok htok henv
    obtain ⟨hfl0, hfl1⟩ := F.litOK hsok hkept
    obtain ⟨hane, -, -, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hla
    obtain ⟨-, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hlb
    have hkr := K.krel hkept
    have hlr := K.lrel hkept
    have hg32 : (K.li x.kept).gen < 2 ^ 32 := by
      rw [hlr.gen]; exact Nat.lt_of_lt_of_le hlr.gen_lt (by decide)
    have hdea : (σ.store.decodeE a).isSome :=
      ConLecheX86.Link.decodeE_isSome_of_view hsok.wf (Option.get_mem hla)
    have hdeb : (σ.store.decodeE b).isSome :=
      ConLecheX86.Link.decodeE_isSome_of_view hsok.wf (Option.get_mem hlb)
    let fx : FArgs := ⟨σ.store, x.img, fe, F.ovl x.tv x.env, F.lit x.kept, 16#64, 0#64, a⟩
    have hfok : ConLecheX86.F2.Prove.Kept.TypePut.FreshOK fx :=
      ⟨hsok, hdea, hfo, hfl0, hfl1, fun h0 => (envV_ovl_nil h0) ▸ hname,
        show (0#64 : BitVec 64).toNat + 16 ≤ (16#64 : BitVec 64).toNat by decide⟩
    let px : ConLecheX86.F2.Prove.Kept.PmPut.Args := ⟨fx, K.pi x.kept, e, a, b, r, (K.li x.kept).gen⟩
    have hpost : ConLecheX86.F2.Prove.Kept.PmPut.Post px σ.store x.img := post_clear (px := px) hna hnb
    obtain ⟨hsp, -⟩ := pmPost_store (x := px) hsok hpost
    obtain ⟨s1, s', hf1, hif, hst', hkr'⟩ :=
      hlink (x := px) hkr rfl hfok rfl hdeb (Nat.pos_of_ne_zero hane) ha32 hb32 hlr.gen hg32 hpost
    obtain ⟨hrun, hshape, hlive'⟩ := pm_model (K.live hkept) hf1 hif
    obtain ⟨hl1, hl2, hl3, hlx⟩ := pm_loc hf1 hif
    have hlrel' : LocRel s' (K.li x.kept) := LocRel.of_eq (K.lrel hkept) hl1 hl2 hl3
    have hllive' : LocLive s' := LocLive.of_loc (K.llive hkept) hl1 hlx
    have hsp' : ConLecheX86.F2.Compose.Bridge.Kept.StorePut σ.store s'.store x.img x.img := by
      rw [hst']; exact hsp
    obtain ⟨k', hk'ok, hgeom, hxi, hpi, hli, ht1, ht2, hrest⟩ :=
      K.back hkept hsok ⟨hsp', hshape⟩ hkr' hlrel' hlive' hllive'
        (pm_rbase hsok.wf (K.rbase hkept) hdea hdeb hf1 hif) rfl rfl rfl rfl
        (pAfter_base _ _) (pAfter_len _ _) rfl rfl rfl rfl rfl rfl
    refine ⟨k', s', hrun, hst', ⟨?_, ?_, ?_, ?_, hk'ok⟩, hgeom, ?_, fun S B => ?_⟩
    · rw [hst']; exact hsok
    · rw [hst']; exact htok
    · rw [hst']; exact henv
    · rw [hst']; exact hhok
    · show K.pi k' = (K.pi x.kept).put e a b r
      rw [hpi]
      exact ConLecheX86.F2.Prove.Kept.PmPut.pAfter_clear (x := px) hna hnb
    · show XCells S (K.xi k') ∗ LGCells S (K.li k') ∗ T1MCells S (K.t1m k') ∗ T2MCells S (K.t2m k') ∗
          K.rest S B k' =
        XCells S (K.xi x.kept) ∗ LGCells S (K.li x.kept) ∗ T1MCells S (K.t1m x.kept) ∗
          T2MCells S (K.t2m x.kept) ∗ K.rest S B x.kept
      rw [hxi, hli, ht1, ht2, hrest]

/-- **The PAIR's write in place at the whole view.** -/
theorem pairPutI_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    PairPutI (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (pairOfKept (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L)) :=
  pairPutI_of_kept (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L)
    (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M L)
    (fun hr hst hok ha hdb ha1 ha32 hb32 hg hg32 hpost =>
      ConLecheX86.F2.Prove.Kept.link_pm_put hr hst hok ha hdb ha1 ha32 hb32 hg hg32 hpost)
    (fun h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩)

end ConLecheX86.Hand.Compose.DefeqPairKept
