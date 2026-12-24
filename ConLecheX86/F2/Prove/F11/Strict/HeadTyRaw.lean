import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.UnfoldLim

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F11.Strict.M3c

namespace ConLecheX86.F2.Prove.F11.Strict.Infer

variable {dd : Nat}

open ConLecheX86.F2.Prove.F11.Strict.Infer

structure StRaw (F : RawFns) : Prop where
  first : ∀ {dp : Nat} fe h, St dp (F.first fe h)
  mark : ∀ {dp : Nat} h, St dp (F.mark h)
  lr : ∀ {dp : Nat} fe h t acc, St dp (F.lr fe h t acc)
  mt : ∀ {dp : Nat} fe h dom acc ta, St dp (F.mt fe h dom acc ta)

theorem st_keptTypeH (eager : Bool) (a : H) : St dd (keptTypeH eager a) :=
  (by unfold keptTypeH; exact st_get_pure (fun _ => rfl))

theorem st_rawHeadH {first : EnvV → H → RM Bool} (hf : ∀ {dp : Nat} fe h, St dp (first fe h)) (eager : Bool) (fe : EnvV) (e h : H) (n : Nat) :
    St dd (rawHeadH first eager fe e h n) := by
  unfold rawHeadH
  split
  · exact st_pure _
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  split
  · unfold rawTyH
    refine st_bind (rd_viewE h) (fun v => ?_)
    split
    · refine st_bind (hf fe h) (fun b => ?_)
      split
      · refine st_bind (st_keptTypeH false h) (fun o => ?_)
        split
        · exact st_pure _
        · refine st_get_bind (fun _ => rfl) (fun s => ?_)
          split <;> exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_inferSpineRH {lr : H → Array H → RM H} {mt : H → Array H → H → RM Bool} {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit}
    {bodyW : Nat → H → H → RM (H × Bool)} (hl : ∀ {dp : Nat} t acc, St dp (lr t acc)) (hm : ∀ {dp : Nat} dom acc ta, St dp (mt dom acc ta))
    (hp : ∀ {dp : Nat} a, St dp (probe a)) (hq : ∀ {dp : Nat} a t, St dp (put a t)) (hb : ∀ d W a, St d (bodyW d W a))
    {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), St depth (inferSpineRHF2 lr mt on probe put bodyW K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineRH_nilF2]; exact hl _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineRH_consF2]
    refine st_bind (rd_viewE ty) (fun v => ?_)
    split
    · refine st_bind (by split <;> first | exact st_lamArgH hp _ _ | exact st_pure _) (fun w => ?_)
      split
      · refine st_bind (hl _ _) (fun dom' => ?_)
        refine st_bind (hb depth dom' a) (fun r => ?_)
        split
        · split
          · exact ih _ _
          · exact st_bind (hq _ _) (fun _ => ih _ _)
        · refine st_bind (hq _ _) (fun _ => ?_)
          refine st_bind (st_defeqArgH hK fe depth a _ dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact st_bind (st_failE _) (fun _ => ih _ _)
      · refine st_bind (hK.infer depth a) (fun ta => ?_)
        refine st_bind (hm _ _ _) (fun m => ?_)
        split
        · exact ih _ _
        · refine st_bind (hl _ _) (fun dom' => ?_)
          refine st_bind (st_defeqArgH hK fe depth a ta dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact st_bind (st_failE _) (fun _ => ih _ _)
    · refine st_bind (hl _ _) (fun ty' => ?_)
      refine st_bind (hK.whnf depth ty') (fun w => ?_)
      refine st_bind (rd_viewE w) (fun v2 => ?_)
      split
      · refine st_bind ((by unfold noVarH; exact st_get_pure (fun _ => rfl))) (fun c => ?_)
        split
        case isFalse => exact st_inferSpineEH hK fe depth (a :: rest) _ _
        refine st_bind (hK.infer depth a) (fun ta => ?_)
        refine st_bind (st_defeqArgH hK fe depth a ta _) (fun b => ?_)
        have hw : ∀ ty, St depth (inferSpineWHF2 on probe put bodyW K fe depth ty #[a] rest) := fun ty => st_inferSpineWH hp hq hb hK fe depth rest ty _
        split
        · exact hw _
        · exact st_bind (st_failE _) (fun _ => hw _)
      · exact st_failE _

theorem st_inferBodyRH (L : Lim2) {F : RawFns} (hF : StRaw F) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (eager : Bool) {K : KnotH}
    (hK : StKnot K) (d : Nat) (e : H) : St d (inferBodyRHF2 L F eager K fe d e) := by
  unfold inferBodyRHF2
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · refine st_bind (rd_getAppFnH e) (fun hd => ?_)
    refine st_bind (rd_getAppArgsH e) (fun args => ?_)
    refine st_bind (st_rawHeadH hF.first eager fe e hd _) (fun o => ?_)
    split
    · refine st_bind (hF.mark hd) (fun _ => ?_)
      exact st_inferSpineRH (hF.lr fe hd) (hF.mt fe hd) (st_keptTypeH false)
        (fun a t => Knot.st_putUM L fe false .infer a t) (fun d W a => st_inferLamKH (fun d W a => st_inferLamWH (st_probeU _ _ _) hK d W a) d W a) hK fe d _ _ _
    · refine st_bind (hK.infer d hd) (fun tf => ?_)
      exact st_inferSpineAH (st_keptTypeH eager)
        (fun a t => Knot.st_putUM L fe eager .infer a t) (fun d W a => st_inferLamKH (fun d W a => st_inferLamWH (st_probeU _ _ _) hK d W a) d W a) hK fe d _ _ _
  · exact st_inferLetH hK d _ _ _
  · exact st_inferBodySH (st_probeU _ _ _) hK fe hinst d e

end ConLecheX86.F2.Prove.F11.Strict.Infer
