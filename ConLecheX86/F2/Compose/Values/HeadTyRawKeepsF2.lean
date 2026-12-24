import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.F2.Compose.Values.HeadTyRawKeeps
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepM3a
open ConLecheX86.Prove.F11.KnotKeepM3aShared
open ConLecheX86.Prove.F11.KnotKeepPropPW
open ConLecheX86.Prove.F11.KnotKeepIota
open ConLecheX86.Prove.F11.KnotKeepWhnfCore
open ConLecheX86.Prove.F11.KnotKeepDefeq

namespace ConLecheX86.F2.Compose.Values.HeadKeepsF2

open ConLecheX86.F2.Compose.Values.KeepsU5

theorem kDeclKeep_inferSpineRH {lr : H → Array H → RM H} {mt : H → Array H → H → RM Bool} {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit}
    {bodyW : Nat → H → H → RM (H × Bool)} (hl : ∀ t acc, KDeclKeep (lr t acc)) (hm : ∀ dom acc ta, KDeclKeep (mt dom acc ta))
    (hp : ∀ a, KDeclKeep (probe a)) (hq : ∀ a t, KDeclKeep (put a t)) (hb : ∀ d W a, KDeclKeep (bodyW d W a))
    {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), KDeclKeep (inferSpineRHF2 lr mt on probe put bodyW K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineRH_nilF2]; exact hl _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineRH_consF2]
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (by split <;> first | exact kDeclKeep_lamArgH hp _ _ | exact kDeclKeep_pure _) (fun w => ?_)
      split
      · refine kDeclKeep_bind (hl _ _) (fun dom' => ?_)
        refine kDeclKeep_bind (hb depth dom' a) (fun r => ?_)
        split
        · split
          · exact ih _ _
          · exact kDeclKeep_bind (hq _ _) (fun _ => ih _ _)
        · refine kDeclKeep_bind (hq _ _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a _ dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
      · refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kDeclKeep_bind (hm _ _ _) (fun m => ?_)
        split
        · exact ih _ _
        · refine kDeclKeep_bind (hl _ _) (fun dom' => ?_)
          refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
    · refine kDeclKeep_bind (hl _ _) (fun ty' => ?_)
      refine kDeclKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (by unfold noVarH; exact kStateSame_get_pure _)) (fun c => ?_)
        split
        case isFalse => exact kDeclKeep_inferSpineEHF2 hK fe depth (a :: rest) _ _
        refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta _) (fun b => ?_)
        have hw : ∀ ty, KDeclKeep (inferSpineWHF2 on probe put bodyW K fe depth ty #[a] rest) := fun ty => kDeclKeep_inferSpineWHF2 hp hq hb hK fe depth rest ty _
        split
        · exact hw _
        · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => hw _)
      · exact kDeclKeep_failE _

theorem kDeclKeep_inferBodyRH (L : Lim2) {F : RawFns} (hF : RawKeep F) (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsHF2 ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeeps K) (d : Nat) (e : H) : KDeclKeep (inferBodyRHF2 L F eager K fe d e) := by
  unfold inferBodyRHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kDeclKeep_bind (kDeclKeep_rawHeadH hF.first eager fe e hd _) (fun o => ?_)
    split
    · refine kDeclKeep_bind (hF.mark hd) (fun _ => ?_)
      exact kDeclKeep_inferSpineRH (hF.lr fe hd) (hF.mt fe hd) (kDeclKeep_keptTypeH false)
        (fun a t => kDeclKeep_putUMF2 L fe false .infer a t) (fun d W a => kDeclKeep_inferLamKH (fun d W a => kDeclKeep_inferLamWHF2 (kStateSame_probeU _ _ _) hK d W a) d W a) hK fe d _ _ _
    · refine kDeclKeep_bind (hK.infer d hd) (fun tf => ?_)
      exact kDeclKeep_inferSpineAHF2 (kDeclKeep_keptTypeH eager)
        (fun a t => kDeclKeep_putUMF2 L fe eager .infer a t) (fun d W a => kDeclKeep_inferLamKH (fun d W a => kDeclKeep_inferLamWHF2 (kStateSame_probeU _ _ _) hK d W a) d W a) hK fe d _ _ _
  · exact kDeclKeep_inferLetHF2 hK d _ _ _
  · exact kDeclKeep_inferBodySHF2 (kStateSame_probeU _ _ _) hK fe hinst d e

end ConLecheX86.F2.Compose.Values.HeadKeepsF2
