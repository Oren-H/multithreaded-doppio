import ConLecheX86.Compose.F7Edges.F7Edges10PmPut
import ConLecheX86.F2.Compose.F7Edges.F7Edges10Pm
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells)
open ConLecheX86.F2.Prove.Kept.PairTwo (Two PutArgs PutPost putC)

set_option maxRecDepth 1000000

namespace ConLecheX86.F2.Compose.F7Edges10

open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel FreshEnv PutLaws PutWords StorePut PutStep
  storePut_refl putWords_refl putWords_of_freshW geom_of_put)
open ConLecheX86.Compose.Bridge.Kept (PutShape MemoLive isE_res ext_of_res envV_ovl_nil freshFor_shape
  stackArea_top area48)

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-! ## A chain of two refreshes is one store step -/

theorem store_res_trans {st st1 st2 : Store} (h1 : st1 = { st with res := st1.res })
    (h2 : st2 = { st1 with res := st2.res }) : st2 = { st with res := st2.res } :=
  ConLecheX86.Compose.F7Edges10.store_res_trans h1 h2

theorem node_res {st st1 : Store} (h : st1 = { st with res := st1.res }) {j : Nat}
    (hn : (st1.node? j).isSome) : (st.node? j).isSome :=
  ConLecheX86.Compose.F7Edges10.node_res h hn

theorem putWords_trans {st st1 : Store} {us us1 us2 : List (BitVec 32)}
    (hres : st1 = { st with res := st1.res }) (h1 : PutWords st us us1) (h2 : PutWords st1 us1 us2) :
    PutWords st us us2 := by
  obtain ⟨hl1, hj1⟩ := h1
  obtain ⟨hl2, hj2⟩ := h2
  refine ⟨by omega, fun j => ?_⟩
  rcases hj2 j with he2 | ⟨hn2, hw2⟩ | ⟨h, hje, hE2, hs2⟩
  · rcases hj1 j with he1 | ⟨hn1, hw1⟩ | ⟨h, hje, hE1, hs1⟩
    · exact Or.inl (by rw [he2, he1])
    · exact Or.inr (Or.inl ⟨hn1, by rw [he2, hw1]⟩)
    · exact Or.inr (Or.inr ⟨h, hje, hE1, hs1⟩)
  · rcases hj1 j with he1 | ⟨hn1, hw1⟩ | ⟨h, hje, hE1, hs1⟩
    · exact Or.inr (Or.inl ⟨node_res hres hn2, by rw [hw2, he1]⟩)
    · refine Or.inr (Or.inl ⟨node_res hres hn2, ?_⟩)
      rw [hw2, hw1, BitVec.and_assoc, BitVec.and_self]
    · exact Or.inr (Or.inr ⟨h, hje, hE1, hs1⟩)
  · have hs : st.smallAt h = false := by
      rw [hres] at hs2
      exact hs2
    exact Or.inr (Or.inr ⟨h, hje, (isE_res hres).1 hE2, hs⟩)

theorem storePut_trans {st st1 st2 : Store} {img img1 img2 : StoreImg2}
    (h1 : StorePut st st1 img img1) (h2 : StorePut st1 st2 img1 img2) : StorePut st st2 img img2 := by
  obtain ⟨e1, i1, w1⟩ := h1
  obtain ⟨e2, i2, w2⟩ := h2
  exact ⟨store_res_trans e1 e2, by rw [i2, i1], putWords_trans e1 w1 w2⟩

theorem pmPost_store {x : ConLecheX86.F2.Prove.Kept.PmPut.Args} {st' : Store} {img' : StoreImg2}
    (hok : StoreImgOK2 x.fx.st x.fx.img) (hpost : ConLecheX86.F2.Prove.Kept.PmPut.Post x st' img') :
    StorePut x.fx.st st' x.fx.img img' ∧ StoreImgOK2 st' img' := by
  unfold ConLecheX86.F2.Prove.Kept.PmPut.Post at hpost
  split at hpost
  · obtain ⟨st1, img1, ⟨hs1, hok1, hw1⟩, hrest⟩ := hpost
    have hsp1 : StorePut x.fx.st st1 x.fx.img img1 :=
      ⟨ConLecheX86.Prove.Kept.Fresh.freshStore_res hs1, hw1.1, putWords_of_freshW hw1.2⟩
    split at hrest
    · obtain ⟨rfl, rfl⟩ := hrest
      exact ⟨hsp1, hok1⟩
    · split at hrest
      · obtain ⟨hs2, hok2, hw2⟩ := hrest
        exact ⟨storePut_trans hsp1
          ⟨ConLecheX86.Prove.Kept.Fresh.freshStore_res hs2, hw2.1, putWords_of_freshW hw2.2⟩, hok2⟩
      · obtain ⟨rfl, rfl⟩ := hrest
        exact ⟨hsp1, hok1⟩
  · split at hpost
    · obtain ⟨hs, hok1, hw⟩ := hpost
      exact ⟨⟨ConLecheX86.Prove.Kept.Fresh.freshStore_res hs, hw.1, putWords_of_freshW hw.2⟩, hok1⟩
    · obtain ⟨rfl, rfl⟩ := hpost
      exact ⟨storePut_refl _ _, hok⟩

theorem pm_model {σ : RState} {fe : EnvV} {e : Bool} {a b : Handle} {r : Bool} {s1 s' : RState}
    (hl : MemoLive σ) (hf1 : σ.freshFor fe a = some s1)
    (hif : if s1.store.resBit a = true then ∃ s2, s1.freshFor fe b = some s2 ∧ s' = s2.putB fe e a b r
           else s' = s1.putB fe e a b r) :
    putBM fe e a b r σ = .ok ((), s') ∧ PutShape σ s' ∧ MemoLive s' :=
  ConLecheX86.Compose.F7Edges10.pm_model hl hf1 hif

theorem pm_rbase {σ : RState} {fe : EnvV} {e : Bool} {a b : Handle} {r : Bool} {s1 s' : RState}
    (hwf : σ.store.WF) (hR : ConLecheX86.Prove.View.RBase σ.store fe) (hda : (σ.store.decodeE a).isSome)
    (hdb : (σ.store.decodeE b).isSome) (hf1 : σ.freshFor fe a = some s1)
    (hif : if s1.store.resBit a = true then ∃ s2, s1.freshFor fe b = some s2 ∧ s' = s2.putB fe e a b r
           else s' = s1.putB fe e a b r) :
    ConLecheX86.Prove.View.RBase s'.store fe :=
  ConLecheX86.Compose.F7Edges10.pm_rbase hwf hR hda hdb hf1 hif

theorem pm_loc {σ : RState} {fe : EnvV} {e : Bool} {a b : Handle} {r : Bool} {s1 s' : RState}
    (hf1 : σ.freshFor fe a = some s1)
    (hif : if s1.store.resBit a = true then ∃ s2, s1.freshFor fe b = some s2 ∧ s' = s2.putB fe e a b r
           else s' = s1.putB fe e a b r) :
    s'.loc = σ.loc ∧ s'.lgen = σ.lgen ∧ s'.localLog = σ.localLog ∧ σ.store.Ext s'.store :=
  ConLecheX86.Compose.F7Edges10.pm_loc hf1 hif

/-! ## The pairs' table behind a put keeps its geometry -/

omit [XHost] in
/-- **The table behind `pm_put` stands where it stood**, with the lengths that it had; its number is the one before or at most `2 ^ 31`. -/
theorem after_geom {g : PutArgs} {img' : StoreImg2} {x' : Two} (hok : g.x.OK) (h : g.After img' x') :
    (x'.p.base = g.x.p.base ∧ x'.p.ws.length = g.x.p.ws.length ∧ x'.h.base = g.x.h.base ∧ x'.h.ws.length = g.x.h.ws.length) ∧
      (x'.h.num = g.x.h.num ∨ x'.h.num ≤ 2 ^ 31) := by
  unfold PutArgs.After at h
  split at h
  · split at h
    · rw [h]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, .inl rfl⟩
    · exact ⟨h.geom hok.rel, h.cap⟩
  · exact ⟨h.geom hok.rel, h.cap⟩

/-! ## The knot's memory at `pm_put` -/

omit [XHost] in
/-- The stack's area below `R`: its top 64 bytes and the rest. -/
theorem area64 {lo R : BitVec 64} (h : lo.toNat + 64 ≤ R.toNat) :
    memRegion lo (R.toNat - lo.toNat) =
      (memRegion (R - 64#64) (R.toNat - (R - 64#64).toNat) ∗ memRegion lo ((R - 48#64 - 16#64).toNat - lo.toNat)) := by
  have hR := R.isLt
  have e1 : (R - 64#64).toNat = R.toNat - 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : (R - 48#64 - 16#64).toNat = R.toNat - 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, show R.toNat - (R.toNat - 64) = 64 by omega]
  exact ConLecheX86.Compose.Bridge.area_split (d := 64) h

/-- The rest of the knot's memory at `pm_put`; `R` is the kept tables' rest without `S_LIT_RES`. -/
def putFramePm (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (φ : Nat) (R : SepProp) : SepProp :=
  F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    XCells S (K.xi x.kept) ∗ LGCells S (K.li x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗
    R ∗ FuelCell S φ

/-- The knot's memory at `pm_put`: `kr_fresh`'s cells, the pairs' table and the tower, the area's top, the rest. -/
theorem pre_putPm (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (fx : FArgs) (hov : fx.ovl = F.ovl x.tv x.env) (R : SepProp)
    (hR : K.rest S B x.kept = (((S + 704#64) ↦₆₄ fx.lit) ∗ R)) (hlim : fx.lim = lim)
    (Rsp : BitVec 64) (hR64 : fx.lo.toNat + 64 ≤ Rsp.toNat) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗
        memRegion fx.lo (Rsp.toNat - fx.lo.toNat)) =
      (((fCells B S fx x.img (Rsp - 48#64) ∗
          ((PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept)) ∗ ConLecheX86.Prove.Kept.TowerCell S e)) ∗
        memRegion (Rsp - 64#64) (Rsp.toNat - (Rsp - 64#64).toNat)) ∗ putFramePm K F S B x φ R) := by
  unfold ConLecheX86.F2.Prove.F7.KCells KnotWords LimitCell fCells putFramePm
  rw [← sepConj_assoc (V.T.cells S x.tv), F.cells, K.cells, hR, emp_sepConj, area64 hR64, hov, hlim]
  show _ = ((((_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ (_ ∗ ConLecheX86.Prove.F7.TowerCell S e)) ∗ _) ∗ _)
  ac_rfl

/-! ## The bridge -/

theorem pmPutK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 64 ≤ np)
    (h : putC.Meets 64 (Kraken.Labels.label! "pm_put")) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, -, -, hslack, hneed⟩ := hargs
  obtain ⟨hsok, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hfo, hname⟩ := F.ok hsok htok henv
  obtain ⟨hfl0, hfl1⟩ := F.litOK hsok hkept
  obtain ⟨hane, hlen3, hcap, halt, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hla
  obtain ⟨hbne, -, -, hblt, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hlb
  obtain ⟨⟨hSA, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨-, -, hpb, hhb, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have ha1 : y.a.a < 2 ^ 32 - 1 := show @LT.lt Nat instLTNat y.a.a (2 ^ 32 - 1) from by omega
  have hneed' : y.lo.toNat + np ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hR64 : y.lo.toNat + 64 ≤ t.noMem.regs.rsp.toBitVec.toNat := by omega
  have hdea : (y.σ.store.decodeE y.a.a).isSome :=
    ConLecheX86.Link.decodeE_isSome_of_view hsok.wf (Option.get_mem hla)
  have hdeb : (y.σ.store.decodeE y.a.b).isSome :=
    ConLecheX86.Link.decodeE_isSome_of_view hsok.wf (Option.get_mem hlb)
  let fx : FArgs :=
    ⟨y.σ.store, y.x.img, y.fe, F.ovl y.x.tv y.x.env, F.lit y.x.kept, y.lim, y.lo, y.a.a⟩
  have hfok : ConLecheX86.F2.Prove.Kept.TypePut.FreshOK fx :=
    ⟨hsok, hdea, hfo, hfl0, hfl1, fun h0 => (envV_ovl_nil h0) ▸ hname,
      by
        show y.lo.toNat + 16 ≤ y.lim.toNat
        have hs' : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat := hslack
        unfold ConLecheX86.Prove.F7.cStackSlack at hs'
        omega⟩
  have hdx2 : t.noMem.regs.rdx.toBitVec.toNat % 2 = y.a.r.toNat := by rw [hdx]; cases y.a.r <;> rfl
  let g : PutArgs := ⟨fx, twoOf K y.x.kept y.σ, y.e, y.a.a, y.a.b, y.a.r⟩
  refine ⟨(g, t.noMem.regs.rsp.toBitVec - 64#64), putFramePm K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept), ?_,
    ⟨⟨hdi, hsi, halt, hblt, hcap, hdx2, rfl, hfok, hdeb, hkr.pair.ok, hR64⟩, ?_⟩,
    ⟨⟨by rw [h15, h14]; exact hSA, hstk, ⟨by rw [h14]; exact hSA.1, hhb⟩, hpb⟩, stackArea_top hstk hR64⟩, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      ((fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx fx.img (t.noMem.regs.rsp.toBitVec - 48#64) ∗
          ((PairCells t.noMem.regs.r14.toBitVec (K.pi y.x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells t.noMem.regs.r14.toBitVec (K.hi y.x.kept)) ∗
            ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e)) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 64#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 64#64).toNat)) ∗
        putFramePm K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept)
    rw [h14, h15, pre_putPm K F y.S y.B y.x y.lim y.φ y.e fx rfl _ (F.litCells y.S y.B y.x.kept) rfl _ hR64]
    exact SepProp.entails_refl _
  · show (t.noMem.regs.rsp.toBitVec - 64#64).toNat + 64 ≤ t.noMem.regs.rsp.toBitVec.toNat
    generalize t.noMem.regs.rsp.toBitVec = R at hR64 ⊢
    have hr := R.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · intro s
    show ((∃∗ st' : Store, ∃∗ z : StoreImg2 × Two, ⌜g.Post st' z.1 ∧ g.After z.1 z.2⌝ ∗
        (fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx z.1 (t.noMem.regs.rsp.toBitVec - 48#64) ∗
          ((PairCells t.noMem.regs.r14.toBitVec z.2.p ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells t.noMem.regs.r14.toBitVec z.2.h) ∗
            ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e))) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 64#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 64#64).toNat)) ∗
        putFramePm K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept) ⊢ _
    rw [h14, h15]
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun z => ?_
    obtain ⟨img', x'⟩ := z
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hpa => ?_
    obtain ⟨hpost, haft⟩ : g.Post st' img' ∧ g.After img' x' := hpa
    obtain ⟨hsp, hsok'⟩ := pmPost_store (x := ⟨fx, K.pi y.x.kept, y.e, y.a.a, y.a.b, y.a.r, 0⟩) hsok hpost
    obtain ⟨⟨hg1, hg2, hg3, hg4⟩, hcapn⟩ := after_geom (g := g) hkr.pair.ok haft
    have hnb : x'.h.num + y.fe.ovl.length ≤ ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT + C_OVL := by
      obtain ⟨hb, ho⟩ := K.hbound hkept
      rcases hcapn with h1 | h1
      · rw [h1]; exact hb
      · have h2 : (2 : Nat) ^ 31 = ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT := rfl
        omega
    obtain ⟨s1, s', hf1, hif, hst', hkr', -⟩ :=
      ConLecheX86.F2.Prove.Kept.link_pm_put (x := g) hkr rfl rfl hfok rfl hdeb (Nat.pos_of_ne_zero hane) ha1 hb32 hpost haft
    obtain ⟨hrun, hshape, hlive'⟩ := pm_model (K.live hkept) hf1 hif
    obtain ⟨hl1, hl2, hl3, hlx⟩ := pm_loc hf1 hif
    have hlrel' : LocRel s' (K.li y.x.kept) := LocRel.of_eq (K.lrel hkept) hl1 hl2 hl3
    have hllive' : LocLive s' := LocLive.of_loc (K.llive hkept) hl1 hlx
    have hsp' : StorePut y.σ.store s'.store y.x.img img' := by rw [hst']; exact hsp
    have hext' : y.σ.store.Ext s'.store := by rw [hst']; exact ext_of_res hsp.1
    have hsok'' : StoreImgOK2 s'.store img' := by rw [hst']; exact hsok'
    obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
      K.back hkept hsok ⟨hsp', hshape⟩ hkr' hlrel' hlive' hllive'
        (pm_rbase hsok.wf (K.rbase hkept) hdea hdeb hf1 hif) rfl rfl rfl rfl
        hg1 hg2 hg3 hg4 hnb rfl rfl rfl rfl rfl rfl
    refine Entails.sepExists_right () (Entails.sepExists_right s'
      (Entails.sepExists_right ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨hrun, trivial,
      ⟨hsok'', L.t_put htok hsok hsok'' hsp', L.env_put henv hsok hsok'' hsp', V.h_step hhok hext', hk'ok⟩,
      ⟨geom_of_put hsp', V.tGeom_refl _, rfl, rfl, hgeom⟩, hext', Nat.le_refl _,
      ConLecheX86.F2.Compose.Bridge.Kept.storePut_pads hsp'⟩ ?_
    rw [pre_putPm K F y.S y.B ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ y.lim y.φ y.e fx rfl _
      ((hrest y.S y.B).trans (F.litCells y.S y.B y.x.kept)) rfl _ hR64, ← sepConj_assoc]
    unfold putFramePm
    dsimp only
    rw [hxi, hpi, hhi, hli, ht1, ht2]
    exact SepProp.entails_refl _

end ConLecheX86.F2.Compose.F7Edges10
