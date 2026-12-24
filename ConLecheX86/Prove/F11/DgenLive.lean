import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.DgenModel
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.G4.P6Spec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dgen

open ConLecheX86.Prove.F11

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

end Ext

/-! ## 2. What the model makes from its arguments -/

section Model

variable {σ : Type} {I : IndCtx σ}

end Model

end ConLecheX86.Prove.F11.Dgen
