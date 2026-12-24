import ConLecheX86.Hand.F2.Prove.F9.UcBridgeR
import ConLecheX86.Hand.F2.Prove.F9.UcCvR
import ConLecheX86.Hand.F2.Prove.F9.R2.UcTop
import ConLecheX86.Hand.F2.Prove.F9.R2.UcGoMeets
import ConLecheX86.Hand.F2.Prove.Kept.ResMarkX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F9.Resolve

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

/-- **`cv_resolve` meets `cvResolveDCR`** at every placement `k` of `UcCodeR.code`, relative to the contracts of
`consts_resolve`, `lit_ok`, `res_mark` and `walk_wrap`, given the bridge's `hrun` and `hmark`. -/
theorem cv_resolve_meetsR {k nd : Nat} (L : ConLecheX86.F2.Prove.F9.Uc.UcLink T.V) (hnd : 96 ≤ nd)
    (hrun : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState)
      (h : ConLecheX86.Model.Handle) (b : Bool),
      ConLecheX86.F2.Prove.F7.KRep T.V fe x σ → ConLecheX86.Prove.F7.LiveE σ.store h →
      constsResolveH σ.store fe (ConLecheX86.Model.natLitH σ.store fe fe.wk)
        (litFlagsH σ.store fe fe.wk) h = some b →
      @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I fe h σ = .ok (b, σ))
    (hmark : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState) (h : ConLecheX86.Model.Handle)
      (st' : Store) (img' : StoreImg2),
      ConLecheX86.F2.Prove.F7.KRep T.V fe x σ → ConLecheX86.Prove.F7.LiveE σ.store h →
      resMarkH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some (true, st') →
      StoreImgOK2 st' img' →
      ConLecheX86.F2.Prove.Kept.Fresh.FreshWords σ.store x.img img' →
      ConLecheX86.F2.Prove.F7.KRep T.V fe { x with img := img' } { σ with store := st' })
    (hres : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState), ConLecheX86.F2.Prove.F7.KRep T.V fe x σ → ConLecheX86.Prove.View.RBase σ.store fe)
    (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hC : ConLecheX86.F2.Prove.F9.Uc.CrForm.crTopXE.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (hW : ConLecheX86.F2.Prove.Kept.Fresh.resMarkX.Meets 0 (Kraken.Labels.label! "res_mark"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (cvResolveDCR T nd).Meets 0 (Kraken.Labels.label! "cv_resolve") :=
  ConLecheX86.F2.Prove.F9.Uc.cvResolveDCR_of_cvCR T L hnd hrun hmark hres
    (ConLecheX86.F2.Prove.F9.Uc.CvR.cv_resolve_meetsR hk hC hW
      (ConLecheX86.F2.Prove.F9.Uc.R2.unres_class_meets_of hk hL hw
        (fun ans => ConLecheX86.F2.Prove.F9.Uc.R2.uc_go_meets_of_six hk ans)))

end ConLecheX86.F2.Prove.F9.Resolve
