import ConLecheX86.F2.Prove.F9.CrBothText
import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F9.UcLinkWhole
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Prove.F9.CrHrunR
import ConLecheX86.Hand.F2.Prove.F9.ResolveUcR
import ConLecheX86.Hand.F2.Compose.Bridge.KeptMark
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.F9.CrNames
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Compose.Bridge.IrTailNum
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept
open ConLecheX86.F2.Prove.View (KeptW WholeLaws)

namespace ConLecheX86.F2.Prove.F9.Uc

variable [XHost]

/-! ## The literal word at the whole view -/

/-! ## The literal word at the map's whole view -/

open ConLecheX86.F2.Compose.Bridge.IrTailNum (irTailD) in
omit [XHost] in
def restVM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S _B : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailD S k

omit [XHost] in
theorem restVM_num (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : KeptW) :
    ConLecheX86.F2.Prove.F9.UcM.restLWM M S B k = (restVM M S B k ∗ (ConLecheX86.F2.Prove.Walk.Wn.NumCells S (ConLecheX86.F2.Compose.Bridge.KeptNum.numOf k) ∗ memRegion (S + 3920#64) 8)) := by
  unfold ConLecheX86.F2.Prove.F9.UcM.restLWM restVM
  rw [ConLecheX86.F2.Compose.Bridge.IrTailNum.irTail_num, ConLecheX86.F2.Compose.Bridge.IrTailNum.irTail0_slot]
  generalize ConLecheX86.F2.Prove.Walk.Wn.NumCells S _ = N
  simp only [sepConj_assoc]
  rw [sepConj_comm N]

open ConLecheX86.F2.Compose.Bridge.KeptNum in
def cvLinkOfWholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) :
    CvLink (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  toUcLink := ConLecheX86.F2.Prove.F9.UcM.ucLinkOfWholeM M L
  num := numOf
  num_ok := numOK
  restN := restVM M
  rest_num := restVM_num M
  putN := setNum
  putN_restN := fun _ _ _ _ _ _ _ => rfl
  putN_num := fun _ _ _ => rfl
  putN_lit := fun _ _ _ => rfl
  putN_wb := fun _ _ _ => rfl
  putN_gen := fun _ _ _ => rfl
  putN_walk := fun _ _ _ => rfl
  accN := fun _ _ _ h => numAcc_of h
  putN_ok := fun _ _ _ _ c h hk => keptOK_setNum hk c h
  putN_geom := fun _ _ _ _ h => h

/-! ## The representation after a marking walk at the map's view -/

/-- `KeptMark.wholeRepM_mark` in the knot's form (`KRep` at `WholeM.wholeKView M L`, a live handle). -/
theorem krep_markM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState) (h : Handle) (st' : Store) (img' : StoreImg2),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.F7.LiveE σ.store h →
      resMarkH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some (true, st') →
      StoreImgOK2 st' img' →
      ConLecheX86.F2.Prove.Kept.Fresh.FreshWords σ.store x.img img' →
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe { x with img := img' }
        { σ with store := st' } := by
  intro fe x σ h st' img' hk hlv hr hok' hfw
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlv
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hk.1.wf hv
  exact ConLecheX86.F2.Compose.Bridge.KeptMark.wholeRepM_mark M L
    (x := ⟨x.img, x.tv, x.env, x.kept, x.hs⟩) hk hd hr hok' hfw

end ConLecheX86.F2.Prove.F9.Uc

/-! ## `cv_resolve` meets `cvResolveDCR` at the whole views -/

namespace ConLecheX86.F2.Prove.F9.CrHrun

variable [X86WP.XHost]

end ConLecheX86.F2.Prove.F9.CrHrun

namespace ConLecheX86.F2.Prove.F9.CrHrunM

variable [X86WP.XHost]

theorem cv_resolve_meets_viewMR_of (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (T : ConLecheX86.F2.Prove.F11.TierI)
    {k nd : Nat} (hnd : 112 ≤ nd)
    {L2 : ConLecheX86.Model.Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (hk : X86WP.XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hC : ConLecheX86.F2.Prove.F9.Cr.crTopBoth.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hW : ConLecheX86.F2.Prove.Kept.Fresh.resMarkX.Meets 0 (Kraken.Labels.label! "res_mark"))
    (hU : ConLecheX86.F2.Prove.F9.Un.ucTopN.Meets 0 (Kraken.Labels.label! "unres_walk")) :
    (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR T nd).Meets 0 (Kraken.Labels.label! "cv_resolve") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  exact ConLecheX86.F2.Prove.F9.Resolve.cv_resolve_meetsR ⟨_, K, I, I_eq, cn⟩
    (ConLecheX86.F2.Prove.F9.Uc.cvLinkOfWholeM M LW) hnd
    (hrun_of_viewM M ⟨_, K, I, I_eq, cn⟩ LW rfl
      (fun _ _ _ hrep => ConLecheX86.F2.Prove.F9.CrHrun.rBitsOK_of_rbase hrep.1.wf hrep.2.2.2.2.2.res))
    (ConLecheX86.F2.Prove.F9.Uc.krep_markM M LW) (fun _ _ _ hrep => hrep.2.2.2.2.2.res) hk hC hW hU

theorem cv_resolve_meets_viewMR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (T : ConLecheX86.F2.Prove.F11.TierI)
    {k kc kb k' nd : Nat} (hnd : 112 ≤ nd)
    {L2 : ConLecheX86.Model.Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (hk : X86WP.XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hkc : X86WP.XInfixAt ConLecheX86.Text.Version37.fn.consts_resolve kc)
    (hkb : X86WP.XInfixAt ConLecheX86.F2.Prove.F9.CrBCode.code kb)
    (hke : X86WP.XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hU : ConLecheX86.F2.Prove.F9.Un.ucTopN.Meets 0 (Kraken.Labels.label! "unres_walk"))
    (hW : ConLecheX86.F2.Prove.Kept.Fresh.resMarkX.Meets 0 (Kraken.Labels.label! "res_mark"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) (hcl : ConLecheX86.F2.Prove.Walk.Wn.clearC.Meets 16 (Kraken.Labels.label! "wk_clear"))
    (hleaf : ∃ kl, X86WP.XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) :
    (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR T nd).Meets 0 (Kraken.Labels.label! "cv_resolve") :=
  cv_resolve_meets_viewMR_of M T hnd LW hV hk
    (ConLecheX86.F2.Prove.F9.Cr.consts_resolve_both hkc hke hkb hl hw look hcl hleaf) hW hU

end ConLecheX86.F2.Prove.F9.CrHrunM
