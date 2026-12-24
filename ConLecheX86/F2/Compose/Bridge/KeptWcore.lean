import ConLecheX86.Prove.View.RBits
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.F2.Compose.Bridge.KeptPutFacts
import ConLecheX86.F2.Compose.Bridge.KeptGet
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.Kept.ModelLinkPut
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Prove.Env.FactsOk
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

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

/-! ## `kr_wcore_get` -/

abbrev wgArgs (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (x : ConLecheX86.F2.Prove.F7.KImg V) (e : Bool) (h : Nat) :
    ConLecheX86.F2.Prove.Kept.WcoreGet.Args :=
  ⟨x.img.us, K.t2m x.kept, K.xi x.kept, e, h, (F.ovl x.tv x.env).toNat, K.li x.kept⟩

def wgFrame (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      HotCellsApp2 S x.img.tapp ∗
      HotCellsLam2 S x.img.tlam ∗
      HotCellsPi2 S x.img.tpi) ∗
    F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ K.lenRest S B x.kept ∗ LimitCell S lim ∗ FuelCell S φ

/-- The knot's memory at `kr_wcore_get`, reordered: the call's cells and the area `M` in front, the rest
`wgFrame`. -/
theorem pre_wget (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (h : Nat) (M : SepProp) (hl : K.lenW x.kept = BitVec.ofNat 32 (F.ovl x.tv x.env).toNat) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗ M) =
      ((ConLecheX86.F2.Prove.Kept.WcoreGet.Cells S B (wgArgs K F x e h) ∗ M) ∗ wgFrame K F S B x lim φ) := by
  have h1 : (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗ M) =
      ((V.T.cells S x.tv ∗ V.envCells S B x.env) ∗ StoreCells2 B S x.img ∗
        ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept ∗
        KnotWords S lim φ e ∗ M) := by
    unfold ConLecheX86.F2.Prove.F7.KCells
    rw [emp_sepConj]
    ac_rfl
  have h2 : BitVec.ofNat 64 (F.ovl x.tv x.env).toNat = F.ovl x.tv x.env := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h1, F.cells, K.cells, K.lenCells, hl]
  unfold ConLecheX86.F2.Prove.Kept.WcoreGet.Cells wgArgs wgFrame StoreCells2 KnotWords LGCells
  simp only [ConLecheX86.Prove.Kept.TowerCell, ConLecheX86.Prove.F7.TowerCell, h2]
  ac_rfl

omit [XHost] in
private theorem six_le_units_w {n : NodeE} (hs : (Node.e n).small = false) : 6 ≤ (Node.e n).units := by
  have h3 := ConLecheX86.Compose.Bridge.Kept.three_le_words_e n
  have hu : (Node.e n).units = 2 * (Node.e n).words := by unfold Node.units; rw [hs]; rfl
  lia

omit [XHost] in
theorem h5_lt_of_E {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hE : ConLecheX86.Prove.Kept.IsE st h) (hs : smallU img.us h = false) : h + 5 < img.us.length := by
  rw [ConLecheX86.F2.Prove.Kept.smallU_eq hok hE] at hs
  obtain ⟨n, hn⟩ := hE
  obtain ⟨en, hen, hen'⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
  have hsn : (Node.e n).small = false := by
    have : st.smallAt h = (Node.e n).small := by unfold Store.smallAt; rw [hn]
    rw [← this]; exact hs
  have hu6 : 6 ≤ en.node.units := by rw [hen']; exact six_le_units_w hsn
  have hspan : h + en.node.units ≤ st.top := (hok.wf2.span h en hen).2
  have htop := hok.wf2.top_le
  have hlen := hok.arena.len
  lia

theorem wgetK_of_meets {W : ConLecheX86.F2.Prove.F7.KView}
    (K : KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (F : FreshEnv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) K) {ng : Nat} (hng : 88 ≤ ng)
    (h : ConLecheX86.F2.Prove.Kept.WcoreGet.wcoreGetC.Meets 88 (Kraken.Labels.label! "kr_wcore_get")) :
    (ConLecheX86.F2.Prove.F7.WhnfCore.wgetC W ng).Meets 0 (Kraken.Labels.label! "kr_wcore_get") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨⟨hdi, hlive⟩, hfv⟩, hrep, -, -, -, hneed⟩ := hargs
  have hn := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, hlen3, hcap, -, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨⟨hS, hB, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hm, ⟨hrb, hb2⟩, -, -, hwl, -, hs2⟩ := K.acc hka
  have hneed' : y.lo.toNat + ng ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hE := live_isE hlive
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  have hl := ConLecheX86.Prove.Kept.get_eq hlr hh32 (sid_lt y.e .whnfCore)
  have h6 : y.σ.getL (Slot.whnfCore.sid y.e) y.a ≠ some 0 :=
    fun h0 => (ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi (llive_get K hkept _ _ _ h0)).1 rfl
  have hsm := ConLecheX86.F2.Prove.Kept.smallU_eq hsi hE
  have hval := ConLecheX86.F2.Prove.Kept.link_wcore_get (x := wgArgs K F y.x y.e y.a) hkr.t12 hkr.x hE hfv hsm hh32 hn
    hl h6
  have hside : T2OK (K.t2m y.x.kept) := ⟨hkr.t12.side2.ok, hkr.t12.sh2⟩
  refine ⟨(wgArgs K F y.x y.e y.a, y.lo), wgFrame K F y.S y.B y.x y.lim y.φ, ?_,
    ⟨⟨hdi, by dsimp only [wgArgs]; lia, fun hs => h5_lt_of_E hsi hE hs, by dsimp only [wgArgs]; lia,
      hkr.x.ok, (ovl_len K F hrep).1, hlr.ok, hside⟩,
      by show y.lo.toNat + 88 ≤ t.noMem.regs.rsp.toBitVec.toNat; lia⟩,
    ⟨⟨by rw [h14]; exact RdOK.of_wr hS, by rw [h15]; exact hB, RdOK.of_wr hm, RdOK.of_wr hrb,
      RdOK.of_wr hwl, by dsimp only [wgArgs]; rw [hside.len]; exact RdOK.of_wr hs2, RdOK.of_wr hb2⟩, hstk⟩, ?_,
    fun _ h => h, fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec
        (wgArgs K F y.x y.e y.a) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
        wgFrame K F y.S y.B y.x y.lim y.φ
    rw [h14, h15, pre_wget K F y.S y.B y.x y.lim y.φ y.e y.a _ (ovl_len K F hrep).2]
    exact SepProp.entails_refl _
  · intro s
    show ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.F2.Prove.Kept.WcoreGet.res (wgArgs K F y.x y.e y.a)⌝ ∗
      ConLecheX86.F2.Prove.Kept.WcoreGet.Cells t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec
        (wgArgs K F y.x y.e y.a)) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
        wgFrame K F y.S y.B y.x y.lim y.φ ⊢ _
    rw [h14, h15, sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right ((y.σ.getU y.e .whnfCore y.a).or
        (if !y.fe.ovl.isEmpty then y.σ.getL (Slot.whnfCore.sid y.e) y.a else none))
      (Entails.sepExists_right y.σ (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨?_, resOH_of_opt (fun w hw => probe_live (K.live hkept) (llive_get K hkept) hw)
      hval hr, hrep, kgeom_refl _, ext_refl _, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    · show probeU y.fe y.e .whnfCore y.a y.σ = _
      rw [probeU_run]
      cases y.σ.getU y.e .whnfCore y.a <;> rfl
    rw [pre_wget K F y.S y.B y.x y.lim y.φ y.e y.a _ (ovl_len K F hrep).2]
    exact Entails.of_eq (by ac_rfl)

/-! ## `kr_wcore_put` -/

omit [XHost] in
theorem wcorePost_store {x : ConLecheX86.F2.Prove.Kept.WcorePut.Args} {st' : Store} {img' : StoreImg2}
    (hok : StoreImgOK2 x.fx.st x.fx.img) (hE : IsE x.fx.st x.h)
    (hpost : ConLecheX86.F2.Prove.Kept.WcorePut.Post x st' img') :
    StorePut x.fx.st st' x.fx.img img' ∧ StoreImgOK2 st' img' := by
  unfold ConLecheX86.F2.Prove.Kept.WcorePut.Post at hpost
  split at hpost
  · exact xPost_store (x := x.xp) hok hpost
  · split at hpost
    · obtain ⟨img1, hs, hok1, ⟨himg1, hw⟩, rfl⟩ := hpost
      have hst := ConLecheX86.Prove.Kept.Fresh.freshStore_res hs
      have hE' : IsE st' x.h := (isE_res hst).2 hE
      have hw1 := putWords_of_freshW hw
      have hsm : st'.smallAt x.h = x.fx.st.smallAt x.h := by rw [hst]; rfl
      split
      · exact ⟨⟨hst, himg1, hw1⟩, hok1⟩
      · unfold ConLecheX86.F2.Prove.Kept.WcorePut.wImg
        split
        · exact ⟨⟨hst, himg1, hw1⟩, hok1⟩
        · rename_i hsu
          have hs0 : st'.smallAt x.h = false := by
            rw [← ConLecheX86.F2.Prove.Kept.smallU_eq hok1 hE']; simpa using hsu
          refine ⟨⟨hst, ?_, putWords_putT2 hw1 hE (hsm.symm.trans hs0) x.v⟩, StoreImgOK.putT2 hok1 hE' hs0 x.v⟩
          rw [himg1]
    · obtain ⟨rfl, rfl⟩ := hpost
      unfold ConLecheX86.F2.Prove.Kept.WcorePut.wImg
      split
      · exact ⟨storePut_refl _ _, hok⟩
      · rename_i hsu
        have hs0 : x.fx.st.smallAt x.h = false := by
          rw [← ConLecheX86.F2.Prove.Kept.smallU_eq hok hE]; simpa using hsu
        exact ⟨⟨rfl, rfl, putWords_putT2 (putWords_refl _ _) hE hs0 x.v⟩, StoreImgOK.putT2 hok hE hs0 x.v⟩

omit [XHost] in
theorem tAfter_geom (x : ConLecheX86.F2.Prove.Kept.WcorePut.Args) (img' : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.WcorePut.tAfter x img').mbase = x.t.mbase ∧
      (ConLecheX86.F2.Prove.Kept.WcorePut.tAfter x img').slots.length = x.t.slots.length ∧
      ((ConLecheX86.F2.Prove.Kept.WcorePut.tAfter x img').rbase, (ConLecheX86.F2.Prove.Kept.WcorePut.tAfter x img').base2) = (x.t.rbase, x.t.base2) ∧
      (ConLecheX86.F2.Prove.Kept.WcorePut.tAfter x img').recs.length = x.t.recs.length := by
  unfold ConLecheX86.F2.Prove.Kept.WcorePut.tAfter
  split
  · exact xAfter_geom x.xp img'
  · exact ⟨rfl, rfl, rfl, rfl⟩

omit [XHost] in
theorem mAfter_geom (x : ConLecheX86.F2.Prove.Kept.WcorePut.Args) (img' : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.WcorePut.mAfter x img').base = x.m.base ∧
      (ConLecheX86.F2.Prove.Kept.WcorePut.mAfter x img').lg = x.m.lg := by
  unfold ConLecheX86.F2.Prove.Kept.WcorePut.mAfter
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · unfold ConLecheX86.F2.Prove.Kept.sidePut
        split
        · exact ⟨rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩

omit [XHost] in
/-- **T15 after `kr_wcore_put`, in one form for both towers**: `lm_put`'s write under the memo id
`Slot.whnfCore.sid e` when the key's `F_NRES` bit is still set after `kr_fresh` and an overlay is in use, else
the table it was. Plain: `WcorePut.lAfter`'s own guard; eager: `kr_x_put`'s at the whnfCore memo (`2`), whose
X-slot is `2`. The value word is `movl %esi, %edx`'s zero extension of `v`. -/
theorem lAfter_cases (x : ConLecheX86.F2.Prove.Kept.WcorePut.Args) (img' : StoreImg2) :
    ConLecheX86.F2.Prove.Kept.WcorePut.lAfter x img' = if nres img'.us x.h = true then
      (if x.fx.ovl ≠ 0#64 then x.l.put (Slot.whnfCore.sid x.e) x.h (BitVec.ofNat 64 x.v) else x.l) else x.l := by
  cases he : x.e
  · cases hn : nres img'.us x.h
    · rw [ConLecheX86.F2.Prove.Kept.WcorePut.lAfter_clear he hn]; try rfl
    · by_cases hz : x.fx.ovl = 0#64
      · rw [ConLecheX86.F2.Prove.Kept.WcorePut.lAfter_out he hz, if_pos rfl,
          if_neg (show ¬(x.fx.ovl ≠ 0#64) from fun h => h hz)]; try rfl
      · rw [ConLecheX86.F2.Prove.Kept.WcorePut.lAfter_lm he hn hz, if_pos rfl, if_pos hz]; try rfl
  · have hxp : ConLecheX86.F2.Prove.Kept.WcorePut.lAfter x img' =
        ConLecheX86.F2.Prove.Kept.XPut.lAfter x.xp img' := by
      simp only [ConLecheX86.F2.Prove.Kept.WcorePut.lAfter, he, ↓reduceIte]
    rw [hxp]
    cases hn : nres img'.us x.h
    · rw [ConLecheX86.F2.Prove.Kept.XPut.lAfter_clear (x := x.xp) (kk := 2) rfl hn]; try rfl
    · by_cases hz : x.fx.ovl = 0#64
      · rw [ConLecheX86.F2.Prove.Kept.XPut.lAfter_out (x := x.xp) (kk := 2) rfl hz, if_pos rfl,
          if_neg (show ¬(x.fx.ovl ≠ 0#64) from fun h => h hz)]; try rfl
      · rw [ConLecheX86.F2.Prove.Kept.XPut.lAfter_lm (x := x.xp) (kk := 2) rfl hn hz, if_pos rfl, if_pos hz]; try rfl

omit [XHost] in
/-- **T15's geometry and generation are the ones it had** after `kr_wcore_put` (`lm_put` writes words inside
the table it was given): the facts `KeptKRel.back` asks of its `l`, and the generation the post's `S + 528`
word states. -/
theorem wlAfter_geom (x : ConLecheX86.F2.Prove.Kept.WcorePut.Args) (img' : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.WcorePut.lAfter x img').base = x.l.base ∧
      (ConLecheX86.F2.Prove.Kept.WcorePut.lAfter x img').ws.length = x.l.ws.length ∧
      (ConLecheX86.F2.Prove.Kept.WcorePut.lAfter x img').gen = x.l.gen := by
  rw [lAfter_cases]
  split
  · split
    · refine ⟨rfl, ?_, rfl⟩
      simp only [LImg.put, List.length_set]
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

def putFrameW (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (φ : Nat) (R : SepProp) : SepProp :=
  F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ R ∗ FuelCell S φ

theorem pre_putW (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (fx : FArgs) (hov : fx.ovl = F.ovl x.tv x.env) (R : SepProp)
    (hR : K.rest S B x.kept = (((S + 704#64) ↦₆₄ fx.lit) ∗ R)) (hlim : fx.lim = lim)
    (Rsp : BitVec 64) (hR72 : fx.lo.toNat + 72 ≤ Rsp.toNat) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗
        memRegion fx.lo (Rsp.toNat - fx.lo.toNat)) =
      ((((fCells B S fx x.img (Rsp - 56#64) ∗ (XCells S (K.xi x.kept) ∗ ConLecheX86.Prove.Kept.TowerCell S e ∗
          (LCells S (K.li x.kept) ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li x.kept).gen)))) ∗
          T2MCells S (K.t2m x.kept)) ∗
        memRegion (Rsp - 72#64) (Rsp.toNat - (Rsp - 72#64).toNat)) ∗ putFrameW K F S B x φ R) := by
  rw [pre_putX K F S B x lim φ e fx hov R hR hlim Rsp hR72]
  unfold putFrameX putFrameW
  ac_rfl

theorem wputK_of_meets {W : ConLecheX86.F2.Prove.F7.KView}
    (K : KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (F : FreshEnv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) K)
    (L : PutLaws (ConLecheX86.F2.Prove.F7.KView.withEnv W)) {np : Nat} (hn : 72 ≤ np)
    (h : ConLecheX86.F2.Prove.Kept.WcorePut.wcorePutC.Meets 72 (Kraken.Labels.label! "kr_wcore_put")) :
    (ConLecheX86.F2.Prove.F7.WhnfCore.wputC W L2 np).Meets 0 (Kraken.Labels.label! "kr_wcore_put") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨⟨hdi, hsi', hla, hlv⟩, hfv⟩, hrep, -, -, hslack, hneed⟩ := hargs
  obtain ⟨hsok, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hfo, hname⟩ := F.ok hsok htok henv
  obtain ⟨hfl0, hfl1⟩ := F.litOK hsok hkept
  obtain ⟨hne0, hlen3, hcap, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hla
  obtain ⟨hvne0, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hlv
  obtain ⟨⟨hSA, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hwm, ⟨hwr, -⟩, -, -, hwl, -, hs2⟩ := K.acc hka
  have hkr := K.krel hkept
  have hside : T2OK (K.t2m y.x.kept) := ⟨hkr.t12.side2.ok, hkr.t12.sh2⟩
  have hneed' : y.lo.toNat + np ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hR72 : y.lo.toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat := by lia
  let fx : FArgs := ⟨y.σ.store, y.x.img, y.fe, F.ovl y.x.tv y.x.env, F.lit y.x.kept, y.lim, y.lo, y.a.h⟩
  have hfok : ConLecheX86.F2.Prove.Kept.TypePut.FreshOK fx :=
    ⟨hsok, ConLecheX86.Link.decodeE_isSome_of_view hsok.wf2.toWF (Option.get_mem hla), hfo, hfl0, hfl1,
      fun h0 => (envV_ovl_nil h0) ▸ hname, by show y.lo.toNat + 16 ≤ y.lim.toNat; unfold cStackSlack at hslack; lia⟩
  have hl2 : (y.a.h : Nat) + 2 < y.x.img.us.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen3
  let xa : ConLecheX86.F2.Prove.Kept.WcorePut.Args :=
    ⟨fx, K.xi y.x.kept, y.e, y.a.h, y.a.v, K.li y.x.kept, K.t2m y.x.kept⟩
  have hargsC : ConLecheX86.F2.Prove.Kept.WcorePut.wcorePutC.args xa t.noMem :=
    ⟨hdi, rfl, hl2, hcap, by rw [hsi']; exact Nat.mod_eq_of_lt hv32, hfok, hkr.x.ok, (K.lrel hkept).ok, hside, hR72⟩
  refine ⟨(xa, t.noMem.regs.rsp.toBitVec - 72#64), putFrameW K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept), ?_,
    ⟨hargsC, ?_⟩,
    ⟨⟨by rw [h15, h14]; exact hSA, StackArea.below hstk hR72, hwm, hwr, hwl,
      by show WrOK (K.t2m y.x.kept).base (8 * (K.t2m y.x.kept).slots.length); rw [hside.len]; exact hs2⟩,
      stackArea_top hstk hR72⟩, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (((fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx fx.img (t.noMem.regs.rsp.toBitVec - 56#64) ∗
        (XCells t.noMem.regs.r14.toBitVec (K.xi y.x.kept) ∗
          ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
            (LCells t.noMem.regs.r14.toBitVec (K.li y.x.kept) ∗
              ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li y.x.kept).gen)))) ∗
          T2MCells t.noMem.regs.r14.toBitVec (K.t2m y.x.kept)) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameW K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept)
    rw [h14, h15, pre_putW K F y.S y.B y.x y.lim y.φ y.e fx rfl _ (F.litCells y.S y.B y.x.kept) rfl _ hR72]
    exact SepProp.entails_refl _
  · show (t.noMem.regs.rsp.toBitVec - 72#64).toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat
    generalize t.noMem.regs.rsp.toBitVec = R at hR72 ⊢
    have hr := R.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  · intro s
    show ((∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜ConLecheX86.F2.Prove.Kept.WcorePut.Post xa st' img'⌝ ∗
        ((fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx img' (t.noMem.regs.rsp.toBitVec - 56#64) ∗
          (XCells t.noMem.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.WcorePut.tAfter xa img') ∗
            ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
              (LCells t.noMem.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.WcorePut.lAfter xa img') ∗
                ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li y.x.kept).gen)))) ∗
          T2MCells t.noMem.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.WcorePut.mAfter xa img'))) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameW K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept) ⊢ _
    rw [h14, h15]
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hpost => ?_
    obtain ⟨hsp, hsok'⟩ := wcorePost_store (x := xa) hsok (live_isE hla) hpost
    obtain ⟨s1, hf1, hst', hkr', hput⟩ :=
      ConLecheX86.F2.Prove.Kept.link_wcore_put (x := xa) hkr rfl hfok rfl ha32 hfv hvne0 hv32 hpost
    have hput' : s1.putUF2 L2 y.fe y.e .whnfCore y.a.h y.a.v =
        if nres img'.us y.a.h = true then
          (if F.ovl y.x.tv y.x.env ≠ 0#64 then s1.putLRaw (Slot.whnfCore.sid y.e) y.a.h y.a.v else s1)
        else s1.putURaw2 L2 y.e .whnfCore y.a.h y.a.v := hput
    have hlaf : ConLecheX86.F2.Prove.Kept.WcorePut.lAfter xa img' =
        if nres img'.us y.a.h = true then
          (if F.ovl y.x.tv y.x.env ≠ 0#64 then
            (K.li y.x.kept).put (Slot.whnfCore.sid y.e) y.a.h (BitVec.ofNat 64 y.a.v) else K.li y.x.kept)
        else K.li y.x.kept := lAfter_cases xa img'
    have hs1 := freshFor_shape hf1
    have hst1 : s1.store = st' := by rw [← hst', putU_store]
    have hsp' : StorePut y.σ.store (s1.putUF2 L2 y.fe y.e .whnfCore y.a.h y.a.v).store y.x.img img' := by
      rw [hst']; exact hsp
    have hext : y.σ.store.Ext s1.store := by rw [hst1]; exact ext_of_res hsp.1
    have hlive' := memoLive_put (L := L2) (K.live hkept) hf1 hext hlv y.e .whnfCore
    have hshape : PutShape y.σ (s1.putUF2 L2 y.fe y.e .whnfCore y.a.h y.a.v) := by
      have := putU_shape L2 y.σ s1.store y.fe y.e .whnfCore y.a.h y.a.v
      rwa [← hs1] at this
    obtain ⟨g12, g2, g3, g4⟩ := tAfter_geom xa img'
    obtain ⟨gl1, gl2, gl3⟩ := wlAfter_geom xa img'
    obtain ⟨gm1, gm2⟩ := mAfter_geom xa img'
    have hlocS1 : LocRel s1 (K.li y.x.kept) :=
      LocRel.of_eq (K.lrel hkept) (by rw [hs1]) (by rw [hs1]) (by rw [hs1])
    have hllS1 : LocLive s1 := LocLive.of_loc (K.llive hkept) (by rw [hs1]) hext
    have hqv : X86WP.Heap.fld (BitVec.ofNat 64 (y.a.v : Nat)).toNat 0 32 = y.a.v := by
      show (BitVec.ofNat 64 (y.a.v : Nat)).toNat / 2 ^ 0 % 2 ^ 32 = y.a.v
      rw [Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide)),
        Nat.mod_eq_of_lt hv32]
    have hlrel' : LocRel (s1.putUF2 L2 y.fe y.e .whnfCore y.a.h y.a.v)
        (ConLecheX86.F2.Prove.Kept.WcorePut.lAfter xa img') := by
      rw [hput', hlaf]
      by_cases hn : nres img'.us y.a.h = true
      · rw [if_pos hn, if_pos hn]
        by_cases hz : F.ovl y.x.tv y.x.env = 0#64
        · rw [if_neg (show ¬(F.ovl y.x.tv y.x.env ≠ 0#64) from fun h => h hz),
            if_neg (show ¬(F.ovl y.x.tv y.x.env ≠ 0#64) from fun h => h hz)]
          exact hlocS1
        · rw [if_pos hz, if_pos hz]
          exact putL hlocS1 ha32 (sid_lt y.e .whnfCore) hqv
      · rw [if_neg hn, if_neg hn]
        obtain ⟨e1, e2, e3⟩ := putURaw_loc L2 s1 y.e .whnfCore y.a.h y.a.v
        exact LocRel.of_eq hlocS1 e1 e2 e3
    have hllive' : LocLive (s1.putUF2 L2 y.fe y.e .whnfCore y.a.h y.a.v) := by
      rw [hput']
      by_cases hn : nres img'.us y.a.h = true
      · rw [if_pos hn]
        by_cases hz : F.ovl y.x.tv y.x.env = 0#64
        · rw [if_neg (show ¬(F.ovl y.x.tv y.x.env ≠ 0#64) from fun h => h hz)]
          exact hllS1
        · rw [if_pos hz]
          exact LocLive.putL hllS1 (LiveE.ext hext hlv)
      · rw [if_neg hn]
        obtain ⟨e1, -, -⟩ := putURaw_loc L2 s1 y.e .whnfCore y.a.h y.a.v
        exact LocLive.of_loc hllS1 e1 (by rw [ConLecheX86.F2.Prove.Kept.M.putURaw2_store]; exact ext_refl _)
    obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
      K.back hkept hsok ⟨hsp', hshape⟩ hkr' hlrel' hlive' hllive'
        (by rw [putU_store]; exact ConLecheX86.Prove.View.RBase.freshFor hsok.wf2.toWF (K.rbase hkept) rfl rfl
              hfok.2.1 hf1)
        g12 g2 g3 g4 rfl rfl rfl rfl (K.hbound hkept).1 gl1 gl2 rfl rfl gm1 gm2
    have hsok'' : StoreImgOK2 (s1.putUF2 L2 y.fe y.e .whnfCore y.a.h y.a.v).store img' := by
      rw [hst']; exact hsok'
    have hext' : y.σ.store.Ext (s1.putUF2 L2 y.fe y.e .whnfCore y.a.h y.a.v).store := by
      rw [putU_store]; exact hext
    refine Entails.sepExists_right () (Entails.sepExists_right (s1.putUF2 L2 y.fe y.e .whnfCore y.a.h y.a.v)
      (Entails.sepExists_right ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨?_, trivial,
      ⟨hsok'', L.t_put htok hsok hsok'' hsp', L.env_put henv hsok hsok'' hsp',
        (ConLecheX86.F2.Prove.F7.KView.withEnv W).h_step hhok hext', hk'ok⟩,
      ⟨geom_of_put hsp, (ConLecheX86.F2.Prove.F7.KView.withEnv W).tGeom_refl _, rfl, rfl, hgeom⟩, hext',
      Nat.le_refl _, ConLecheX86.F2.Compose.Bridge.Kept.storePut_pads hsp'⟩ ?_
    · show putUMF2 L2 y.fe y.e .whnfCore y.a.h y.a.v y.σ = .ok ((), s1.putUF2 L2 y.fe y.e .whnfCore y.a.h y.a.v)
      rw [putUMF2_runK]
      have : y.σ.freshFor y.fe y.a.h = some s1 := hf1
      rw [this]
    · rw [pre_putW K F y.S y.B ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ y.lim y.φ y.e fx rfl _
        ((hrest y.S y.B).trans (F.litCells y.S y.B y.x.kept)) rfl _ hR72]
      unfold putFrameW
      dsimp only
      rw [hxi, hpi, hhi, hli, ht1, ht2, gl3]
      exact Entails.of_eq (by ac_rfl)

/-! ## With the native theorems discharged -/

end ConLecheX86.F2.Compose.Bridge.Kept
