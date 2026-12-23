import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DgenModel
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## 1. The store grows: every liveness fact of the precondition is kept -/

section Ext

variable {st st' : Store}

theorem gm_LiveNm_ext (hx : st.Ext st') {h : Handle} (hl : Leaf.LiveNm st h) : Leaf.LiveNm st' h :=
  ConLecheX86.Link.isSome_decodeN_ext hx hl

theorem gm_decodeLs_ext (hx : st.Ext st') {h : Handle} (hl : (st.decodeLs h).isSome) :
    (st'.decodeLs h).isSome :=
  ConLecheX86.Link.isSome_decodeLs_ext hx hl

theorem gm_decodeL_ext (hx : st.Ext st') {h : Handle} (hl : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome :=
  ConLecheX86.Link.isSome_decodeL_ext hx hl

theorem gm_LiveN_ext (hx : st.Ext st') {h : Handle} (hl : LiveN st h) : LiveN st' h := by
  unfold LiveN at hl ⊢
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.nodes h e he]; rfl

theorem gm_LiveL_ext (hx : st.Ext st') {h : Handle} (hl : Leaf.LiveL st h) : Leaf.LiveL st' h := by
  unfold Leaf.LiveL at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.viewL? hv]; rfl

theorem gm_NameNode_ext (hx : st.Ext st') {h : Handle} (hl : G4T.FSpec.NameNode st h) :
    G4T.FSpec.NameNode st' h := by
  obtain ⟨v, hv⟩ := hl; exact ⟨v, hx.node? hv⟩

theorem gm_LsNode_ext (hx : st.Ext st') {h : Handle} (hl : G4T.FSpec.LsNode st h) : G4T.FSpec.LsNode st' h := by
  obtain ⟨v, hv⟩ := hl; exact ⟨v, hx.viewLs? hv⟩

theorem gm_ParamLvlsAt_ext (hx : st.Ext st') {lps : List Handle} {lv : Handle}
    (hl : G4T.ParamLvlsAt st lps lv) : G4T.ParamLvlsAt st' lps lv := by
  obtain ⟨us, hn, hq, hv⟩ := hl
  exact ⟨us, hn, fun q hm => hx.node? (hq q hm), hx.node? hv⟩

theorem gm_CVLive_ext (hx : st.Ext st') {cv : CValH} (hl : CVLive st cv) : CVLive st' cv :=
  ⟨gm_LiveN_ext hx hl.1, LiveE.ext hx hl.2⟩

theorem gm_CVLiveN_ext (hx : st.Ext st') {cv : CValH} (hl : G2.CVLiveN st cv) : G2.CVLiveN st' cv :=
  ⟨gm_CVLive_ext hx hl.1, gm_LiveNm_ext hx hl.2.1, fun n hn => gm_LiveNm_ext hx (hl.2.2 n hn)⟩

theorem gm_ShapeLive_ext (hx : st.Ext st') {p : BlockShape} (hl : G2.ShapeLive st p) : G2.ShapeLive st' p := by
  obtain ⟨hm, hr, hn⟩ := hl
  refine ⟨fun ms hms => ?_, gm_LiveL_ext hx hr, fun n hm => gm_LiveNm_ext hx (hn n hm)⟩
  obtain ⟨h1, h2, h3⟩ := hm ms hms
  exact ⟨gm_CVLiveN_ext hx h1, LiveE.ext hx h2, fun c hc => gm_CVLiveN_ext hx (h3 c hc)⟩

theorem gm_NfLive_ext (hx : st.Ext st') {e : NestCtorNf} (hl : NfLive st e) : NfLive st' e :=
  ⟨gm_LiveNm_ext hx hl.1, gm_decodeLs_ext hx hl.2.1, LiveE.ext hx hl.2.2.1,
    fun h hm => LiveE.ext hx (hl.2.2.2 h hm)⟩

theorem gm_TmLiveG_ext (hx : st.Ext st') {M : TargetMajor} (hl : TmLiveG st M) : TmLiveG st' M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hl
  exact ⟨gm_LiveNm_ext hx h1, gm_decodeLs_ext hx h2,
    fun hn => ⟨gm_NameNode_ext hx (h3 hn).1, gm_LsNode_ext hx (h3 hn).2⟩,
    fun h hm => LiveE.ext hx (h4 h hm), fun h hm => LiveE.ext hx (h5 h hm),
    fun c hc => gm_CVLiveN_ext hx (h6 c hc), fun e he => gm_NfLive_ext hx (h7 e he)⟩

/-- **`genRecC`'s store facts hold at every later store** (each callee's contract hands back `Ext`). -/
theorem gm_GenLive_ext (hx : st.Ext st') {x : GenA} (hl : GenLive st x) : GenLive st' x := by
  obtain ⟨hs, hr, hrc, he, hpl, hpa, ht, hms, hsl⟩ := hl
  refine ⟨gm_ShapeLive_ext hx hs, gm_decodeL_ext hx hr, fun rc hm => ?_, gm_LiveNm_ext hx he,
    gm_ParamLvlsAt_ext hx hpl, fun h hm => LiveE.ext hx (hpa h hm), fun e hm => gm_NfLive_ext hx (ht e hm),
    fun M hm => gm_TmLiveG_ext hx (hms M hm), fun sl hm => ?_⟩
  · obtain ⟨h1, h2⟩ := hrc rc hm
    exact ⟨gm_CVLiveN_ext hx h1, fun r hr => ⟨LiveE.ext hx (h2 r hr).1, gm_LiveNm_ext hx (h2 r hr).2⟩⟩
  · have h := hsl sl hm
    cases sl with
    | motive k => exact ⟨gm_LiveNm_ext hx h.1, gm_decodeLs_ext hx h.2.1, fun g hg => LiveE.ext hx (h.2.2 g hg)⟩
    | minor c cn ihs => exact gm_LiveNm_ext hx h

end Ext

/-! ## 2. What the model makes from its arguments -/

/-- A class's handles as P2 (`ib_class_prefix_binders`, `ib_class_rec_tys_ok`, `ib_class_rules_ok`) asks them:
`TmLiveG` has them. -/
theorem gm_TmLiveD_of {st : Store} {M : TargetMajor} (hl : TmLiveG st M) : G4.P2.TmLiveD st M :=
  ⟨⟨hl.1, hl.2.1⟩, hl.2.2.2.1⟩

section Model

variable {σ : Type} {I : IndCtx σ}

/-- **`targetMajorNfs` keeps entries of the table** (a sublist: an entry is kept or dropped). -/
theorem gm_tmNfs_mem (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts pfvs : List Handle)
    (us : Handle) (ds : List Handle) (ctors : List (CValH × Nat)) :
    ∀ (es : List NestCtorNf) {r : List NestCtorNf} {s s' : σ},
      @targetMajorNfsF2 σ I mode fe p fts pfvs us ds ctors es s = .ok (r, s') → ∀ e ∈ r, e ∈ es
  | [], r, s, s', h => by
    simp only [targetMajorNfsF2] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro e he; cases he
  | e0 :: es, r, s, s', h => by
    simp only [targetMajorNfsF2] at h
    obtain ⟨rest, s₁, hr, h⟩ := gm_bind_ok h
    have ih := gm_tmNfs_mem mode fe p fts pfvs us ds ctors es hr
    split at h
    · obtain ⟨b, s₂, -, h⟩ := gm_bind_ok h
      cases b with
      | true =>
        obtain ⟨rfl, -⟩ := gm_pure_ok h
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih e he)
      | false =>
        obtain ⟨rfl, -⟩ := gm_pure_ok h
        exact fun e he => List.mem_cons_of_mem _ (ih e he)
    · obtain ⟨rfl, -⟩ := gm_pure_ok h
      exact fun e he => List.mem_cons_of_mem _ (ih e he)

/-- **The table entries of `ms2`'s classes are entries of the table.** -/
theorem gm_nfs_tbl (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (tbl : List NestCtorNf) :
    ∀ (ms : List TargetMajor) {ms2 : List TargetMajor} {s s' : σ},
      @classesNfsF2 σ I mode fe p fts tbl ms s = .ok (ms2, s') → ∀ M2 ∈ ms2, ∀ e ∈ M2.nfs, e ∈ tbl
  | [], ms2, s, s', h => by
    simp only [classesNfsF2] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro M2 hm; cases hm
  | M :: ms, ms2, s, s', h => by
    simp only [classesNfsF2] at h
    obtain ⟨es, s₁, hes, h⟩ := gm_bind_ok h
    obtain ⟨rest, s₂, hr, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro M2 hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact gm_tmNfs_mem mode fe p fts M.pfvs M.lvls M.ds M.ctors tbl hes
    · exact gm_nfs_tbl mode fe p fts tbl ms hr M2 hm

/-- **`ms2`'s classes are live as `ms`'s are**, their entries as the table's (`TmLiveG`, the whole class). -/
theorem gm_cls_TmLiveG {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {ms ms2 : List TargetMajor} {s s' : σ} {st : Store}
    (h : @classesNfsF2 σ I mode fe p fts tbl ms s = .ok (ms2, s')) (hms : ∀ M ∈ ms, TmLiveG st M)
    (htbl : ∀ e ∈ tbl, NfLive st e) : ∀ M2 ∈ ms2, TmLiveG st M2 := by
  intro M2 hm
  have hn : ∀ e ∈ M2.nfs, NfLive st e := fun e he => htbl e (gm_nfs_tbl mode fe p fts tbl ms h M2 hm e he)
  obtain ⟨M, hM, he⟩ := gm_nfs_mem h M2 hm
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hms M hM
  rw [he]
  exact ⟨h1, h2, h3, h4, h5, h6, hn⟩

end Model

end ConLecheX86.F2.Prove.F11.Dgen
