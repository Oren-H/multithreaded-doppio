import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F9.UcLinkWhole
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Prove.F9.CrHrunR
import ConLecheX86.Hand.F2.Prove.F9.ResolveUcR
import ConLecheX86.Hand.F2.Compose.Bridge.KeptMark
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.F9.CrNames
import ConLecheX86.F2.Prove.Env.EnvFindX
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

/-- **`cv_resolve` meets `cvResolveDCR`** (the marking form) at the map's whole view: the same composition over
`ucLinkOfWholeM`, `hrun_of_viewM` and `krep_markM`. -/
theorem cv_resolve_meets_viewMR_of (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (T : ConLecheX86.F2.Prove.F11.TierI)
    {k nd : Nat} (hnd : 96 ≤ nd)
    {L2 : ConLecheX86.Model.Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (hk : X86WP.XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hC : ConLecheX86.F2.Prove.F9.Uc.CrForm.crTopXE.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (hW : ConLecheX86.F2.Prove.Kept.Fresh.resMarkX.Meets 0 (Kraken.Labels.label! "res_mark"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR T nd).Meets 0 (Kraken.Labels.label! "cv_resolve") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  exact ConLecheX86.F2.Prove.F9.Resolve.cv_resolve_meetsR ⟨_, K, I, I_eq, cn⟩
    (ConLecheX86.F2.Prove.F9.UcM.ucLinkOfWholeM M LW) hnd
    (hrun_of_viewM M ⟨_, K, I, I_eq, cn⟩ LW rfl
      (fun _ _ _ hrep => ConLecheX86.F2.Prove.F9.CrHrun.rBitsOK_of_rbase hrep.1.wf hrep.2.2.2.2.2.res))
    (ConLecheX86.F2.Prove.F9.Uc.krep_markM M LW) (fun _ _ _ hrep => hrep.2.2.2.2.2.res) hk hC hL hW hw

theorem cv_resolve_meets_viewMR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (T : ConLecheX86.F2.Prove.F11.TierI)
    {k kc k' nd : Nat} (hnd : 96 ≤ nd)
    {L2 : ConLecheX86.Model.Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (hk : X86WP.XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hkc : X86WP.XInfixAt ConLecheX86.Text.Version30.fn.consts_resolve kc)
    (hke : X86WP.XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (hW : ConLecheX86.F2.Prove.Kept.Fresh.resMarkX.Meets 0 (Kraken.Labels.label! "res_mark"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR T nd).Meets 0 (Kraken.Labels.label! "cv_resolve") :=
  cv_resolve_meets_viewMR_of M T hnd LW hV hk
    (ConLecheX86.F2.Prove.F9.Cr.consts_resolve_meetsX_text hkc hke hl hw) hL hW hw

end ConLecheX86.F2.Prove.F9.CrHrunM
