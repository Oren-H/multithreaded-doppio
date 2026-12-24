import ConLecheX86.F2.Prove.F11.ExtKeep.BodiesU5
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.M3c
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.M3c

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Infer
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Infer
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

structure RawKeepX (F : RawFns) : Prop where
  first : ∀ fe h, KExtKeep (F.first fe h)
  mark : ∀ h, KExtKeep (F.mark h)
  lr : ∀ fe h t acc, KExtKeep (F.lr fe h t acc)
  mt : ∀ fe h dom acc ta, KExtKeep (F.mt fe h dom acc ta)

theorem kExtKeep_keptTypeH (eager : Bool) (a : H) : KExtKeep (keptTypeH eager a) :=
  kExtKeep_of_stateSame (by unfold keptTypeH; exact kStateSame_get_pure _)

theorem kExtKeep_rawHeadH {first : EnvV → H → RM Bool} (hf : ∀ fe h, KExtKeep (first fe h)) (eager : Bool) (fe : EnvV) (e h : H) (n : Nat) :
    KExtKeep (rawHeadH first eager fe e h n) := by
  unfold rawHeadH
  split
  · exact kExtKeep_pure _
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · unfold rawTyH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE h)) (fun v => ?_)
    split
    · refine kExtKeep_bind (hf fe h) (fun b => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_keptTypeH false h) (fun o => ?_)
        split
        · exact kExtKeep_pure _
        · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
          split <;> exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_inferSpineRH {lr : H → Array H → RM H} {mt : H → Array H → H → RM Bool} {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit}
    {bodyW : Nat → H → H → RM (H × Bool)} (hl : ∀ t acc, KExtKeep (lr t acc)) (hm : ∀ dom acc ta, KExtKeep (mt dom acc ta))
    (hp : ∀ a, KExtKeep (probe a)) (hq : ∀ a t, KExtKeep (put a t)) (hb : ∀ d W a, KExtKeep (bodyW d W a))
    {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), KExtKeep (inferSpineRHF2 lr mt on probe put bodyW K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineRH_nilF2]; exact hl _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineRH_consF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kExtKeep_bind (by split <;> first | exact kExtKeep_lamArgH hp _ _ | exact kExtKeep_pure _) (fun w => ?_)
      split
      · refine kExtKeep_bind (hl _ _) (fun dom' => ?_)
        refine kExtKeep_bind (hb depth dom' a) (fun r => ?_)
        split
        · split
          · exact ih _ _
          · exact kExtKeep_bind (hq _ _) (fun _ => ih _ _)
        · refine kExtKeep_bind (hq _ _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a _ dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
      · refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kExtKeep_bind (hm _ _ _) (fun m => ?_)
        split
        · exact ih _ _
        · refine kExtKeep_bind (hl _ _) (fun dom' => ?_)
          refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
    · refine kExtKeep_bind (hl _ _) (fun ty' => ?_)
      refine kExtKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_of_stateSame (by unfold noVarH; exact kStateSame_get_pure _)) (fun c => ?_)
        split
        case isFalse => exact kExtKeep_inferSpineEH hK fe depth (a :: rest) _ _
        refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta _) (fun b => ?_)
        have hw : ∀ ty, KExtKeep (inferSpineWHF2 on probe put bodyW K fe depth ty #[a] rest) := fun ty => kExtKeep_inferSpineWH hp hq hb hK fe depth rest ty _
        split
        · exact hw _
        · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => hw _)
      · exact kExtKeep_failE _

theorem kExtKeep_inferBodyRH (L : Lim2) {F : RawFns} (hF : RawKeepX F) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeepsX K) (d : Nat) (e : H) : KExtKeep (inferBodyRHF2 L F eager K fe d e) := by
  unfold inferBodyRHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kExtKeep_bind (kExtKeep_rawHeadH hF.first eager fe e hd _) (fun o => ?_)
    split
    · refine kExtKeep_bind (hF.mark hd) (fun _ => ?_)
      exact kExtKeep_inferSpineRH (hF.lr fe hd) (hF.mt fe hd) (kExtKeep_keptTypeH false)
        (fun a t => kExtKeep_putUM L fe false .infer a t) (fun d W a => kExtKeep_inferLamKH (fun d W a => kExtKeep_inferLamWH (kStateSame_probeU _ _ _) hK d W a) d W a) hK fe d _ _ _
    · refine kExtKeep_bind (hK.infer d hd) (fun tf => ?_)
      exact kExtKeep_inferSpineAH (kExtKeep_keptTypeH eager)
        (fun a t => kExtKeep_putUM L fe eager .infer a t) (fun d W a => kExtKeep_inferLamKH (fun d W a => kExtKeep_inferLamWH (kStateSame_probeU _ _ _) hK d W a) d W a) hK fe d _ _ _
  · exact kExtKeep_inferLetH hK d _ _ _
  · exact kExtKeep_inferBodySH (kStateSame_probeU _ _ _) hK fe hinst d e

end ConLecheX86.F2.Prove.F11.ExtKeep.Infer
