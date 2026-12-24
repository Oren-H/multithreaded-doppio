-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M4b.Link
public import ConLecheX86.M4b.Proof.Decl
public import ConLecheX86.M2.Ext

@[expose] public section

namespace ConLecheX86.Link.Ind

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

theorem checkIndDelta_link {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}
    {ccv : EnvV → CValH → Bool → Bool → Bool → WM C.CS Unit} (H : IndHyp C KOK ccv)
    {P : Env} {s s' : C.CS} {V : EnvV} {block : List CInfoH} {b : List ConstantInfo} {nP : Nat}
    {L : List CInfoH} {Q : List ProjTableH}
    (pins : List NatOpPinSet)
    (hK : KOK P P V s) (hwf : EnvWF P) (hst : Kept.StoredFactsT P) (_hV : V.ovl = [])
    (hb : block.mapM (C.store s).decCI = some b)
    (h : @checkIndDelta C.CS (IndCtx.ofCore C ccv) V block nP s = .ok ((L, Q), s')) :
    (C.store s).Ext (C.store s') ∧ KOK P P V s' ∧
      ∃ (Ld : List ConstantInfo) (Qd : List ProjTable),
        L.mapM (C.store s').decCI = some Ld ∧ Q.mapM (C.store s').decPT = some Qd ∧
        checkDeclKind (pureOps .verified) pins P (.indDecl b nP) = .ok (P.pushDelta Ld Qd) ∧
        (∀ c ∈ Ld, P.find? c.name = none) ∧ (Ld.map (·.name)).Nodup ∧
        (∀ c ∈ Ld, Kept.ConstResT (P.pushDelta Ld Qd) c) ∧
        ∀ t ∈ Qd, ∀ b ∈ t.bodies, ResT (P.pushDelta Ld Qd) b := by
  letI : IndCtx C.CS := IndCtx.ofCore C ccv
  letI : IndLaw C.CS := H.law
  have hok : FoldOK P P V s :=
    ⟨⟨⟨H.core.wf hK, H.core.ctx hK⟩, hK, Kept.envExt_refl hst⟩, hwf, trivial⟩
  have hb' : denoteCIList (C.store s) block = some b := by rw [denoteCIList_eq_mapM]; exact hb
  have hout := checkIndDelta_bridge (σ := C.CS) (Pf := P) (pinsP := pins) hok hb' h
  obtain ⟨LP, QP, hpure, hL, hQ, hnd, hfr, hRL, hRQ⟩ := hout.run
  refine ⟨hout.ext, hout.kok, LP, QP, ?_, ?_, hpure, hfr, hnd, hRL, hRQ⟩
  · rw [← denoteCIList_eq_mapM]; exact hL
  · rw [← denoteProjTableList_eq_mapM]; exact hQ

theorem checkIndRoute_link {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}
    {ccv : EnvV → CValH → Bool → Bool → Bool → WM C.CS Unit} (H : IndHyp C KOK ccv)
    {P : Env} {s s' : C.CS} {V V' : EnvV} {block : List CInfoH} {b : List ConstantInfo} {nP : Nat}
    (pins : List NatOpPinSet)
    (hK : KOK P P V s) (hwf : EnvWF P) (hst : Kept.StoredFactsT P) (_hV : V.ovl = [])
    (hb : block.mapM (C.store s).decCI = some b)
    (h : @checkIndRoute C.CS (IndCtx.ofCore C ccv) V block nP s = .ok (V', s')) :
    (C.store s).Ext (C.store s') ∧ KOK P P V s' ∧ V'.base.consts = V.base.consts ∧
      ∃ env', checkDeclKind (pureOps .verified) pins P (.indDecl b nP) = .ok env' ∧
        EnvOKV (C.store s') V' env' := by
  letI : IndCtx C.CS := IndCtx.ofCore C ccv
  letI : IndLaw C.CS := H.law
  have hrun := h
  simp only [checkIndRoute] at hrun
  obtain ⟨⟨L, Q⟩, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  obtain ⟨hx, hk, Ld, Qd, hL, hQ, hpure, -⟩ := checkIndDelta_link H pins hK hwf hst _hV hb h1
  refine ⟨hx, hk, EnvV.pushDelta_base_consts V L Q, P.pushDelta Ld Qd, hpure, ?_⟩
  exact EnvOKV.pushDelta (H.core.wf hk) (H.core.view hk) hL hQ

end ConLecheX86.Link.Ind
