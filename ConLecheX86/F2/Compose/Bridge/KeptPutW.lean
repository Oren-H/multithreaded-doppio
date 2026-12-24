import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.F2.Prove.Kept.ModelLinkPutW
import ConLecheX86.F2.Prove.F7.Whnf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells FreshWords FreshW NameOK)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

variable {V : ConLecheX86.F2.Prove.F7.KView} [XHost] {L2 : ConLecheX86.Model.Lim2}

structure AskEnv (K : KeptKRel L2 V) (F : FreshEnv L2 V K) where
  cnt : V.Kept → BitVec 64
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  cells : ∀ S B k, F.krest S B k = (((S + 3768#64) ↦₆₄ cnt k) ∗ rest S B k)
  ok : ∀ {fe img k σ}, V.keptOK fe img k σ → cnt k = σ.hm.w.deepSeen

omit [XHost] in
theorem asksView_of [XHost] {K : KeptKRel L2 V} {F : FreshEnv L2 V K} (A : AskEnv K F) : ConLecheX86.F2.Prove.F7.Whnf.AsksView V := by
  refine ⟨fun {fe x σ} S B hrep => ?_⟩
  refine ⟨StoreCells2 B S x.img ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    (XCells S (K.xi x.kept) ∗ PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ LGCells S (K.li x.kept) ∗ T1MCells S (K.t1m x.kept) ∗
      T2MCells S (K.t2m x.kept) ∗ (((S + 704#64) ↦₆₄ F.lit x.kept) ∗ A.rest S B x.kept)), ?_⟩
  unfold ConLecheX86.F2.Prove.F7.KCells
  rw [K.cells, F.litCells, A.cells, A.ok hrep.2.2.2.2]
  ac_rfl

set_option maxHeartbeats 2000000 in
theorem putWK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (A : AskEnv K F) (L : PutLaws V) {np : Nat} (hn : 72 ≤ np)
    (h : ConLecheX86.F2.Prove.Kept.XPutW.xPutWC.Meets 72 (Kraken.Labels.label! "kr_x_put_w")) :
    (ConLecheX86.F2.Prove.F7.Whnf.putWC V (putWMF2 L2) np).Meets 0 (Kraken.Labels.label! "kr_x_put_w") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hdx, h11, hla, hlv⟩, hrep, -, -, hslack, hneed⟩ := hargs
  obtain ⟨hsok, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hfo, hname⟩ := F.ok hsok htok henv
  obtain ⟨hfl0, hfl1⟩ := F.litOK hsok hkept
  obtain ⟨hne0, -, hcap, hl1, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hla
  obtain ⟨hvne0, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hlv
  obtain ⟨⟨hSA, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hwm, ⟨hwr, hw2⟩, -, -, hwl, -, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hneed' : y.lo.toNat + np ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hR72 : y.lo.toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat := by lia
  let fx : FArgs := ⟨y.σ.store, y.x.img, y.fe, F.ovl y.x.tv y.x.env, F.lit y.x.kept, y.lim, y.lo, y.a.h⟩
  have hdec := ConLecheX86.Link.decodeE_isSome_of_view hsok.wf2.toWF (Option.get_mem hla)
  have hfok : ConLecheX86.F2.Prove.Kept.TypePut.FreshOK fx :=
    ⟨hsok, hdec, hfo, hfl0, hfl1,
      fun h0 => (envV_ovl_nil h0) ▸ hname, by show y.lo.toNat + 16 ≤ y.lim.toNat; unfold cStackSlack at hslack; lia⟩
  let xa : ConLecheX86.F2.Prove.Kept.XPutW.ArgsW :=
    ⟨⟨fx, K.xi y.x.kept, y.e, y.a.h, 0, y.a.v, K.li y.x.kept, t.noMem.regs.rdx.toBitVec⟩, A.cnt y.x.kept⟩
  have hargsC : ConLecheX86.F2.Prove.Kept.XPutW.xPutWC.args xa t.noMem :=
    ⟨hdi, rfl, hl1, hcap, rfl, by rw [hdx]; exact Nat.mod_eq_of_lt hv32, hfok, hkr.x.ok, (K.lrel hkept).ok, rfl, hR72, Nat.pos_of_ne_zero hne0, Nat.pos_of_ne_zero hvne0⟩
  have hframe : putFrameX K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept) = (((y.S + 3768#64) ↦₆₄ A.cnt y.x.kept) ∗ putFrameX K F y.S y.B y.x y.φ (A.rest y.S y.B y.x.kept)) := by
    unfold putFrameX; rw [A.cells]; ac_rfl
  refine ⟨(xa, t.noMem.regs.rsp.toBitVec - 72#64), putFrameX K F y.S y.B y.x y.φ (A.rest y.S y.B y.x.kept), ?_,
    ⟨hargsC, ?_⟩,
    ⟨⟨⟨by rw [h15, h14]; exact hSA, StackArea.below hstk hR72, hwm, hwr, hwl⟩, hw2⟩, stackArea_top hstk hR72⟩, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (((fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx fx.img (t.noMem.regs.rsp.toBitVec - 56#64) ∗
        (XCells t.noMem.regs.r14.toBitVec (K.xi y.x.kept) ∗
          ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
            (LCells t.noMem.regs.r14.toBitVec (K.li y.x.kept) ∗
              ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li y.x.kept).gen)))) ∗ ((t.noMem.regs.r14.toBitVec + 3768#64) ↦₆₄ A.cnt y.x.kept)) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameX K F y.S y.B y.x y.φ (A.rest y.S y.B y.x.kept)
    rw [h14, h15, pre_putX K F y.S y.B y.x y.lim y.φ y.e fx rfl _ (F.litCells y.S y.B y.x.kept) rfl _ hR72, hframe]
    exact Entails.of_eq (by ac_rfl)
  · show (t.noMem.regs.rsp.toBitVec - 72#64).toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat
    generalize t.noMem.regs.rsp.toBitVec = R at hR72 ⊢
    have hr := R.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  · intro s
    show ((∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜ConLecheX86.F2.Prove.Kept.XPut.PostN xa.toArgs st' img'⌝ ∗
        ((fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx img' (t.noMem.regs.rsp.toBitVec - 56#64) ∗
          (XCells t.noMem.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.XPutW.xAfterW xa t.noMem.regs.r11.toBitVec img') ∗
            ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
              (LCells t.noMem.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.XPut.lAfterN xa.toArgs img') ∗
                ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li y.x.kept).gen)))) ∗ ((t.noMem.regs.r14.toBitVec + 3768#64) ↦₆₄ A.cnt y.x.kept))) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameX K F y.S y.B y.x y.φ (A.rest y.S y.B y.x.kept) ⊢ _
    have hnf : ¬ (xa.toArgs.e = false ∧ xa.toArgs.f = 4) := fun h => absurd (show (0 : Nat) = 4 from h.2) (by decide)
    rw [h14, h15, h11, ConLecheX86.F2.Prove.Kept.XPut.postN_eq hnf, ConLecheX86.F2.Prove.Kept.XPut.lAfterN_eq hnf]
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hpost => ?_
    refine entails_trans (Entails.of_eq (by rw [hframe]; ac_rfl : _ = ((fCells y.B y.S fx img' (t.noMem.regs.rsp.toBitVec - 56#64) ∗
          (XCells y.S (ConLecheX86.F2.Prove.Kept.XPutW.xAfterW xa y.a.c img') ∗ ConLecheX86.Prove.Kept.TowerCell y.S y.e ∗
              (LCells y.S (ConLecheX86.F2.Prove.Kept.XPut.lAfter xa.toArgs img') ∗ ((y.S + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li y.x.kept).gen)))) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64) (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat) ∗
        putFrameX K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept)))) ?_
    obtain ⟨hsp, hsok'⟩ := xPost_store (x := xa.toArgs) hsok hpost
    obtain ⟨kk, hk⟩ : ∃ kk, XImg.xslot y.e 0 = some kk := by cases y.e <;> exact ⟨_, rfl⟩
    have hresb := ConLecheX86.F2.Prove.Kept.nres_eq_res hsok hdec
    by_cases hst0 : ConLecheX86.F2.Prove.Kept.XPutW.Straight xa
    ·
      obtain ⟨he, hnr⟩ := hst0
      replace he : y.e = false := he
      replace hnr : ConLecheX86.F2.Prove.Kept.nres y.x.img.us y.a.h = false := hnr
      have hb : y.σ.store.resBit y.a.h = true := by rw [hnr] at hresb; simpa using hresb.symm
      obtain ⟨rfl, rfl⟩ : st' = y.σ.store ∧ img' = y.x.img := by
        have hp := hpost
        unfold ConLecheX86.F2.Prove.Kept.XPut.Post at hp
        rw [show XImg.xslot xa.toArgs.e xa.toArgs.f = some kk from hk] at hp
        dsimp only at hp
        rw [show ConLecheX86.F2.Prove.Kept.nres xa.fx.img.us xa.h = false from hnr] at hp
        simpa using hp
      have hq : ConLecheX86.F2.Prove.Kept.XPutW.quietW xa.fx.img.us xa.h y.a.c xa.n xa.fx.ovl = quietAt y.fe y.a.c y.a.h y.σ := by
        rw [show xa.n = y.σ.hm.w.deepSeen from A.ok hkept]
        exact ConLecheX86.F2.Prove.Kept.quiet_eq hsok hla hfo y.a.c
      have hkr' := ConLecheX86.F2.Prove.Kept.link_x_putW (x := xa) (c := y.a.c) (img' := y.x.img) hkr ha32 hne0 hvne0 hv32 ⟨he, hnr⟩ hq
      have hgeo : ∀ {t : XImg} {q : Bool} {h v : Nat}, (t.putKW q h v).mbase = t.mbase ∧ (t.putKW q h v).slots.length = t.slots.length ∧
          ((t.putKW q h v).rbase, (t.putKW q h v).base2) = (t.rbase, t.base2) ∧ (t.putKW q h v).recs.length = t.recs.length := by
        intro t q h v
        unfold XImg.putKW
        split
        · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ConLecheX86.Compose.Bridge.Kept.putK_geom _ _ _ _
      have hxg : ConLecheX86.F2.Prove.Kept.XPutW.xAfterW xa y.a.c y.x.img = (K.xi y.x.kept).putKW (ConLecheX86.F2.Prove.Kept.XPutW.quietW xa.fx.img.us xa.h y.a.c xa.n xa.fx.ovl) y.a.h y.a.v := by
        unfold ConLecheX86.F2.Prove.Kept.XPutW.xAfterW
        exact ite_eq_left ⟨he, hnr⟩
      obtain ⟨g1, g2, g3, g4⟩ := hgeo (t := K.xi y.x.kept) (q := ConLecheX86.F2.Prove.Kept.XPutW.quietW xa.fx.img.us xa.h y.a.c xa.n xa.fx.ovl) (h := y.a.h) (v := y.a.v)
      rw [← hxg] at g1 g2 g3 g4
      have hlaf : ConLecheX86.F2.Prove.Kept.XPut.lAfter xa.toArgs y.x.img = K.li y.x.kept := ConLecheX86.F2.Prove.Kept.XPut.lAfter_clear (x := xa.toArgs) (img' := y.x.img) hk hnr
      obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = y.σ.xPutW (quietAt y.fe y.a.c y.a.h y.σ) y.a.h fun a => { a with whnfP := some y.a.v } := ⟨_, rfl⟩
      obtain ⟨r1, r2, hr12⟩ : ∃ r1 r2, σ' = { y.σ with xrec := r1, xrec2 := r2 } := ⟨_, _, by rw [hσ']; exact ConLecheX86.Link.RState.xPutW_eq ..⟩
      have hstσ : σ'.store = y.σ.store := by rw [hr12]
      rw [← hσ'] at hkr'
      have hsp' : StorePut y.σ.store σ'.store y.x.img y.x.img := by rw [hstσ]; exact storePut_refl _ _
      have hshape : PutShape y.σ σ' := by unfold PutShape; rw [hr12]
      have hlive' : MemoLive σ' := by
        have hl := (memoLive_iff _).mp (K.live hkept)
        refine (memoLive_iff _).mpr ⟨fun e' sl' k w hg => ?_, hl.2.mono (fun _ _ h => ?_) (by rw [hstσ]; exact ext_refl _)⟩
        · rw [hstσ]
          rw [hσ'] at hg
          rcases ConLecheX86.Link.RState.getU_xPutW hg with ⟨-, -, -, rfl⟩ | h0
          · exact hlv
          · exact hl.1 e' sl' k w h0
        · rw [hσ'] at h
          exact ConLecheX86.Link.RState.getW_xPutW (f := fun a => { a with whnfP := some y.a.v }) (fun _ => rfl) h
      have hlrel' : LocRel σ' (K.li y.x.kept) := LocRel.of_eq (K.lrel hkept) (by rw [hr12]) (by rw [hr12]) (by rw [hr12])
      have hllive' : LocLive σ' := LocLive.of_loc (K.llive hkept) (by rw [hr12]) (by rw [hstσ]; exact ext_refl _)
      obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
        K.back hkept hsok ⟨hsp', hshape⟩ hkr' hlrel' hlive' hllive' (by rw [hstσ]; exact K.rbase hkept)
          g1 g2 g3 g4 rfl rfl rfl rfl (K.hbound hkept).1 rfl rfl rfl rfl rfl rfl
      have hsok'' : StoreImgOK2 σ'.store y.x.img := by rw [hstσ]; exact hsok
      have hext' : y.σ.store.Ext σ'.store := by rw [hstσ]; exact ext_refl _
      refine Entails.sepExists_right ()
        (Entails.sepExists_right σ'
        (Entails.sepExists_right ⟨y.x.img, y.x.tv, y.x.env, k', y.x.hs⟩ (Entails.sepExists_right y.φ ?_)))
      refine Entails.pure_right ⟨?_, trivial,
        ⟨hsok'', L.t_put htok hsok hsok'' hsp', L.env_put henv hsok hsok'' hsp', V.h_step hhok hext', hk'ok⟩,
        ⟨geom_of_put hsp, V.tGeom_refl _, rfl, rfl, hgeom⟩, hext', Nat.le_refl _, storePut_pads hsp'⟩ ?_
      · show putWMF2 L2 y.fe y.e y.a.c y.a.h y.a.v y.σ = .ok ((), σ')
        rw [ConLecheX86.F2.Prove.Kept.putWMF2_straight (by rw [he, hb]; rfl), hσ']
      · rw [pre_putX K F y.S y.B ⟨y.x.img, y.x.tv, y.x.env, k', y.x.hs⟩ y.lim y.φ y.e fx rfl _
          ((hrest y.S y.B).trans (F.litCells y.S y.B y.x.kept)) rfl _ hR72, ← sepConj_assoc]
        unfold putFrameX
        dsimp only
        rw [hxi, hpi, hhi, hli, ht1, ht2, hlaf]
        exact SepProp.entails_refl _
    ·
      have hold : (y.e || !y.σ.store.resBit y.a.h) = true := by
        rw [← hresb]
        cases he : y.e with
        | true => rfl
        | false =>
          cases hn : ConLecheX86.F2.Prove.Kept.nres y.x.img.us y.a.h with
          | true => rfl
          | false => exact absurd ⟨he, hn⟩ hst0
      have hxw : ConLecheX86.F2.Prove.Kept.XPutW.xAfterW xa y.a.c img' = ConLecheX86.F2.Prove.Kept.XPut.xAfter xa.toArgs img' := by
        unfold ConLecheX86.F2.Prove.Kept.XPutW.xAfterW
        rw [ite_eq_right hst0, ConLecheX86.F2.Prove.Kept.XPut.xAfterN_eq hnf]
      rw [hxw]
      obtain ⟨s1, hf1, hst', hkr', hput⟩ :=
        ConLecheX86.F2.Prove.Kept.link_x_put (x := xa.toArgs) hkr rfl hfok rfl hk ha32 hvne0 hv32 hpost
      replace hst' : (s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v).store = st' := hst'
      replace hput : s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v =
          if ConLecheX86.F2.Prove.Kept.nres img'.us y.a.h then (if fx.ovl ≠ 0#64 then s1.putLRaw kk y.a.h y.a.v else s1) else s1.putURaw2 L2 y.e .whnf y.a.h y.a.v := hput
      have hs1 := freshFor_shape hf1
      have hst1 : s1.store = st' := by rw [← hst', putU_store]
      have hsp' : StorePut y.σ.store (s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v).store
          y.x.img img' := by
        rw [hst']; exact hsp
      have hext : y.σ.store.Ext s1.store := by rw [hst1]; exact ext_of_res hsp.1
      have hlive' := memoLive_put (L := L2) (K.live hkept) hf1 hext hlv y.e .whnf
      have hshape : PutShape y.σ (s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v) := by
        have := putU_shape L2 y.σ s1.store y.fe y.e .whnf y.a.h y.a.v
        rwa [← hs1] at this
      obtain ⟨g1, g2, g3, g4⟩ := xAfter_geom xa.toArgs img'
      obtain ⟨gl1, gl2, gl3⟩ := lAfter_geom xa.toArgs img'
      have hlocS1 : LocRel s1 (K.li y.x.kept) :=
        LocRel.of_eq (K.lrel hkept) (by rw [hs1]) (by rw [hs1]) (by rw [hs1])
      have hsid8 : kk < 8 := Nat.lt_trans (ConLecheX86.F2.Prove.Kept.XPut.xslot_lt hk) (by decide)
      have hqv : X86WP.Heap.fld (t.noMem.regs.rdx.toBitVec).toNat 0 32 = y.a.v := by
        show t.noMem.regs.rdx.toBitVec.toNat / 2 ^ 0 % 2 ^ 32 = y.a.v
        rw [Nat.pow_zero, Nat.div_one, hdx]
        exact Nat.mod_eq_of_lt hv32
      have hlrel' : LocRel (s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v)
          (ConLecheX86.F2.Prove.Kept.XPut.lAfter xa.toArgs img') := by
        rw [hput]
        cases hn : ConLecheX86.F2.Prove.Kept.nres img'.us y.a.h with
        | false =>
          rw [if_neg (by simp [hn]),
            ConLecheX86.F2.Prove.Kept.XPut.lAfter_clear (x := xa.toArgs) (img' := img') hk hn]
          obtain ⟨e1, e2, e3⟩ := putURaw_loc L2 s1 y.e .whnf y.a.h y.a.v
          exact LocRel.of_eq hlocS1 e1 e2 e3
        | true =>
          by_cases hz : fx.ovl = 0#64
          · rw [if_pos (by simp [hn]), if_neg (fun hne => hne hz),
              ConLecheX86.F2.Prove.Kept.XPut.lAfter_out (x := xa.toArgs) (img' := img') hk hz]
            exact hlocS1
          · rw [if_pos (by simp [hn]), if_pos hz,
              ConLecheX86.F2.Prove.Kept.XPut.lAfter_lm (x := xa.toArgs) (img' := img') hk hn hz]
            exact putL hlocS1 ha32 hsid8 hqv
      have hllS1 : LocLive s1 := LocLive.of_loc (K.llive hkept) (by rw [hs1]) hext
      have hllive' : LocLive (s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v) := by
        rw [hput]
        cases hn : ConLecheX86.F2.Prove.Kept.nres img'.us y.a.h with
        | false =>
          rw [if_neg (by simp [hn])]
          obtain ⟨e1, -, -⟩ := putURaw_loc L2 s1 y.e .whnf y.a.h y.a.v
          exact LocLive.of_loc hllS1 e1 (by rw [ConLecheX86.F2.Prove.Kept.M.putURaw2_store]; exact ext_refl _)
        | true =>
          by_cases hz : fx.ovl = 0#64
          · rw [if_pos (by simp [hn]), if_neg (fun hne => hne hz)]
            exact hllS1
          · rw [if_pos (by simp [hn]), if_pos hz]
            exact LocLive.putL hllS1 (LiveE.ext hext hlv)
      obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
        K.back hkept hsok ⟨hsp', hshape⟩ hkr' hlrel' hlive' hllive'
          (by rw [putU_store]; exact ConLecheX86.Prove.View.RBase.freshFor hsok.wf2.toWF (K.rbase hkept) rfl rfl
                hfok.2.1 hf1)
          g1 g2 g3 g4 rfl rfl rfl rfl (K.hbound hkept).1 gl1 gl2 rfl rfl rfl rfl
      have hsok'' : StoreImgOK2 (s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v).store img' := by
        rw [hst']; exact hsok'
      have hext' : y.σ.store.Ext (s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v).store := by
        rw [putU_store]; exact hext
      refine Entails.sepExists_right ()
        (Entails.sepExists_right (s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v)
        (Entails.sepExists_right ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ (Entails.sepExists_right y.φ ?_)))
      refine Entails.pure_right ⟨?_, trivial,
        ⟨hsok'', L.t_put htok hsok hsok'' hsp', L.env_put henv hsok hsok'' hsp', V.h_step hhok hext', hk'ok⟩,
        ⟨geom_of_put hsp, V.tGeom_refl _, rfl, rfl, hgeom⟩, hext', Nat.le_refl _, storePut_pads hsp'⟩ ?_
      · show putWMF2 L2 y.fe y.e y.a.c y.a.h y.a.v y.σ = .ok ((), s1.putUF2 L2 y.fe y.e .whnf y.a.h y.a.v)
        rw [ConLecheX86.F2.Prove.Kept.putWMF2_old hold, putUMF2_runK]
        have : y.σ.freshFor y.fe y.a.h = some s1 := hf1
        rw [this]
      · rw [pre_putX K F y.S y.B ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ y.lim y.φ y.e fx rfl _
          ((hrest y.S y.B).trans (F.litCells y.S y.B y.x.kept)) rfl _ hR72, ← sepConj_assoc]
        unfold putFrameX
        dsimp only
        rw [hxi, hpi, hhi, hli, ht1, ht2, gl3]
        exact SepProp.entails_refl _

end ConLecheX86.F2.Compose.Bridge.Kept
