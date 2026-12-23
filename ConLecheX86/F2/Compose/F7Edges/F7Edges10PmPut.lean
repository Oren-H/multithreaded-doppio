import ConLecheX86Text.Version14
import ConLecheX86.Compose.F7Edges.F7Edges10PmPut
import ConLecheX86.F2.Compose.F7Edges.F7Edges10Pm
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutMeets
import ConLecheX86.F2.Prove.Kept.PutClosed
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells)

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

/-! ## The PAIR after a put keeps its geometry -/

theorem pAfter_base (x : ConLecheX86.F2.Prove.Kept.PmPut.Args) (img' : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.PmPut.pAfter x img').base = x.p.base := by
  unfold ConLecheX86.F2.Prove.Kept.PmPut.pAfter
  split
  · split <;> rfl
  · rfl

theorem pAfter_len (x : ConLecheX86.F2.Prove.Kept.PmPut.Args) (img' : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.PmPut.pAfter x img').ws.length = x.p.ws.length := by
  unfold ConLecheX86.F2.Prove.Kept.PmPut.pAfter
  split
  · split
    · rfl
    · simp only [PairImg.putP, List.length_set]
  · simp only [PairImg.put, List.length_set]

/-! ## The knot's memory at `pm_put` -/

def putFramePm (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (φ : Nat) (R : SepProp) : SepProp :=
  F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    XCells S (K.xi x.kept) ∗ LCells S (K.li x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗
    R ∗ FuelCell S φ

theorem pre_putPm (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (fx : FArgs) (hov : fx.ovl = F.ovl x.tv x.env) (R : SepProp)
    (hR : K.rest S B x.kept = (((S + 704#64) ↦₆₄ fx.lit) ∗ R)) (hlim : fx.lim = lim)
    (Rsp : BitVec 64) (hR48 : fx.lo.toNat + 48 ≤ Rsp.toNat) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗
        memRegion fx.lo (Rsp.toNat - fx.lo.toNat)) =
      (((fCells B S fx x.img (Rsp - 32#64) ∗
          (PairCells S (K.pi x.kept) ∗ ConLecheX86.Prove.Kept.TowerCell S e ∗
            ConLecheX86.F2.Prove.Kept.PmPut.GenCell S (K.li x.kept).gen)) ∗
        memRegion (Rsp - 48#64) (Rsp.toNat - (Rsp - 48#64).toNat)) ∗ putFramePm K F S B x φ R) := by
  unfold ConLecheX86.F2.Prove.F7.KCells KnotWords LimitCell fCells putFramePm
  rw [← sepConj_assoc (V.T.cells S x.tv), F.cells, K.cells, hR, emp_sepConj, area48 hR48, hov, hlim]
  unfold LGCells
  show _ = ((((_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ (_ ∗ ConLecheX86.Prove.F7.TowerCell S e ∗
    ((S + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li x.kept).gen))) ∗ _) ∗ _)
  ac_rfl

/-! ## The bridge -/

theorem pmPutK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 48 ≤ np)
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
    (h : ConLecheX86.F2.Prove.Kept.PmPut.pmPutC.Meets 48 (Kraken.Labels.label! "pm_put")) :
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
  obtain ⟨-, -, hpb⟩ := K.acc hka
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  have hg32 : (K.li y.x.kept).gen < 2 ^ 32 := by
    rw [hlr.gen]; exact Nat.lt_of_lt_of_le hlr.gen_lt (by decide)
  have hneed' : y.lo.toNat + np ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hR48 : y.lo.toNat + 48 ≤ t.noMem.regs.rsp.toBitVec.toNat := by omega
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
        have hs' : y.lo.toNat + 1048576 ≤ y.lim.toNat := hslack
        omega⟩
  refine ⟨(⟨fx, K.pi y.x.kept, y.e, y.a.a, y.a.b, y.a.r, (K.li y.x.kept).gen⟩, t.noMem.regs.rsp.toBitVec - 48#64),
    putFramePm K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept), ?_,
    ⟨⟨hdi, hsi, halt, hblt, hcap, by rw [hdx]; cases y.a.r <;> rfl, rfl, hfok, hdeb, hkr.pair.ok, hg32⟩, ?_⟩,
    ⟨⟨by rw [h15, h14]; exact hSA, StackArea.below hstk hR48, hpb.1⟩, stackArea_top hstk hR48⟩, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      ((fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx fx.img
            (t.noMem.regs.rsp.toBitVec - 32#64) ∗
          (PairCells t.noMem.regs.r14.toBitVec (K.pi y.x.kept) ∗
            ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
            ConLecheX86.F2.Prove.Kept.PmPut.GenCell t.noMem.regs.r14.toBitVec (K.li y.x.kept).gen)) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 48#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 48#64).toNat)) ∗
        putFramePm K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept)
    rw [h14, h15, pre_putPm K F y.S y.B y.x y.lim y.φ y.e fx rfl _ (F.litCells y.S y.B y.x.kept) rfl _ hR48]
    exact SepProp.entails_refl _
  · show (t.noMem.regs.rsp.toBitVec - 48#64).toNat + 48 ≤ t.noMem.regs.rsp.toBitVec.toNat
    generalize t.noMem.regs.rsp.toBitVec = R at hR48 ⊢
    have hr := R.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · intro s
    show ((∃∗ st' : Store, ∃∗ img' : StoreImg2,
        ⌜ConLecheX86.F2.Prove.Kept.PmPut.Post ⟨fx, K.pi y.x.kept, y.e, y.a.a, y.a.b, y.a.r, (K.li y.x.kept).gen⟩ st' img'⌝ ∗
        (fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx img'
            (t.noMem.regs.rsp.toBitVec - 32#64) ∗
          (PairCells t.noMem.regs.r14.toBitVec
              (ConLecheX86.F2.Prove.Kept.PmPut.pAfter ⟨fx, K.pi y.x.kept, y.e, y.a.a, y.a.b, y.a.r, (K.li y.x.kept).gen⟩ img') ∗
            ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
            ConLecheX86.F2.Prove.Kept.PmPut.GenCell t.noMem.regs.r14.toBitVec (K.li y.x.kept).gen))) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 48#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 48#64).toNat)) ∗
        putFramePm K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept) ⊢ _
    rw [h14, h15]
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hpost => ?_
    obtain ⟨hsp, hsok'⟩ := pmPost_store (x := ⟨fx, K.pi y.x.kept, y.e, y.a.a, y.a.b, y.a.r, (K.li y.x.kept).gen⟩) hsok hpost
    obtain ⟨s1, s', hf1, hif, hst', hkr'⟩ :=
      hlink (x := ⟨fx, K.pi y.x.kept, y.e, y.a.a, y.a.b, y.a.r, (K.li y.x.kept).gen⟩)
        hkr rfl hfok rfl hdeb (Nat.pos_of_ne_zero hane) ha32 hb32 hlr.gen hg32 hpost
    obtain ⟨hrun, hshape, hlive'⟩ := pm_model (K.live hkept) hf1 hif
    obtain ⟨hl1, hl2, hl3, hlx⟩ := pm_loc hf1 hif
    have hlrel' : LocRel s' (K.li y.x.kept) := LocRel.of_eq (K.lrel hkept) hl1 hl2 hl3
    have hllive' : LocLive s' := LocLive.of_loc (K.llive hkept) hl1 hlx
    have hsp' : StorePut y.σ.store s'.store y.x.img img' := by rw [hst']; exact hsp
    have hext' : y.σ.store.Ext s'.store := by rw [hst']; exact ext_of_res hsp.1
    have hsok'' : StoreImgOK2 s'.store img' := by rw [hst']; exact hsok'
    obtain ⟨k', hk'ok, hgeom, hxi, hpi, hli, ht1, ht2, hrest⟩ :=
      K.back hkept hsok ⟨hsp', hshape⟩ hkr' hlrel' hlive' hllive'
        (pm_rbase hsok.wf (K.rbase hkept) hdea hdeb hf1 hif) rfl rfl rfl rfl
        (pAfter_base _ _) (pAfter_len _ _) rfl rfl rfl rfl rfl rfl
    refine Entails.sepExists_right () (Entails.sepExists_right s'
      (Entails.sepExists_right ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨hrun, trivial,
      ⟨hsok'', L.t_put htok hsok hsok'' hsp', L.env_put henv hsok hsok'' hsp', V.h_step hhok hext', hk'ok⟩,
      ⟨geom_of_put hsp', V.tGeom_refl _, rfl, rfl, hgeom⟩, hext', Nat.le_refl _,
      ConLecheX86.F2.Compose.Bridge.Kept.storePut_pads hsp'⟩ ?_
    rw [pre_putPm K F y.S y.B ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ y.lim y.φ y.e fx rfl _
      ((hrest y.S y.B).trans (F.litCells y.S y.B y.x.kept)) rfl _ hR48, ← sepConj_assoc]
    unfold putFramePm
    dsimp only
    rw [hxi, hpi, hli, ht1, ht2]
    exact SepProp.entails_refl _

theorem pmPutK_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 48 ≤ np) {k : Nat}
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
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pm_put k)
    (hf : ConLecheX86.F2.Prove.Kept.Fresh.freshC.Meets 16 (Kraken.Labels.label! "kr_fresh")) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put") :=
  pmPutK_of_meets K F L hn hlink
    (ConLecheX86.F2.Prove.Kept.PmPut.pm_put_meets_f2 hk hf ConLecheX86.F2.Prove.Kept.FreshUse.freshNext)

end ConLecheX86.F2.Compose.F7Edges10
