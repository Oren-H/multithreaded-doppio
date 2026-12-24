import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Prove.F9.ResolveStated

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.Prove.View (hOKW)
open ConLecheX86.F2.Prove.View (KeptW WholeLaws)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.Uc.CrForm (HNames HWk)
open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F9.CrHrunM

open_if_ns ConLecheX86.Prove.F9.CrHrunM
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.WalkPureAux
open ConLecheX86.F2.Prove.F9.CrHrun (RBitsOK hrun_core rBitsOK_of_rbase)
variable [X86WP.XHost]

theorem consts_resolve_meets_viewM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (T : ConLecheX86.F2.Prove.F11.TierI) {k k' nd : Nat}
    (L : ConLecheX86.F2.Prove.F9.Uc.UcLink T.V) (hnd : 32 ≤ nd)
    {L2 : ConLecheX86.Model.Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (hR : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW) fe x σ →
        ConLecheX86.Prove.View.RBase σ.store fe)
    (hk : X86WP.XInfixAt ConLecheX86.Text.Version30.fn.consts_resolve k)
    (hke : X86WP.XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC T nd).Meets 0
      (Kraken.Labels.label! "consts_resolve") :=
  ConLecheX86.F2.Prove.F9.Resolve.consts_resolve_meets T L hnd
    (hrun_of_viewM M T LW hV fun fe x σ hrep => rBitsOK_of_rbase hrep.1.wf (hR fe x σ hrep)) (rbase_of_viewM M T LW hV hR) hk hke hl hw

theorem consts_resolve_meets_resKM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (T : ConLecheX86.F2.Prove.F11.TierI) {k k' nd : Nat}
    (L : ConLecheX86.F2.Prove.F9.Uc.UcLink T.V) (hnd : 32 ≤ nd)
    {L2 : ConLecheX86.Model.Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (hk : X86WP.XInfixAt ConLecheX86.Text.Version30.fn.consts_resolve k)
    (hke : X86WP.XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC T nd).Meets 0
      (Kraken.Labels.label! "consts_resolve") :=
  consts_resolve_meets_viewM M T L hnd LW hV
    (fun _ _ _ hrep => hrep.2.2.2.2.2.res) hk hke hl hw

end ConLecheX86.F2.Prove.F9.CrHrunM
