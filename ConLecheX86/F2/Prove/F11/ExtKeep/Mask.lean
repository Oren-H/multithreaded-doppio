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

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.ExtKeep.Infer
open ConLecheX86.Prove.F11.ExtKeep.M3a
open ConLecheX86.Prove.F11.ExtKeep.M3aShared
open ConLecheX86.Prove.F11.ExtKeep.PropPW
open ConLecheX86.Prove.F11.ExtKeep.Iota

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
open ConLecheX86.Link.Head

/-! ## Reads -/

theorem kExtKeep_projFnGo : ∀ (fuel n : Nat) (v : H), KExtKeep (projFnGo fuel n v)
  | 0, _, _ => by unfold projFnGo; exact kExtKeep_throw _
  | fuel + 1, n, v => by
    unfold projFnGo
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE v)) (fun w => ?_)
    split
    · exact kExtKeep_projFnGo fuel _ _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun w' => ?_)
      split <;> exact kExtKeep_pure _
    · exact kExtKeep_pure _

theorem kExtKeep_maskLbr (h : Handle) : KExtKeep (lbrM h) := by
  unfold lbrM; exact kExtKeep_of_stateSame (kStateSame_get_pure _)

theorem kExtKeep_maskView (h : Handle) : KExtKeep (viewE h) := kExtKeep_of_stateSame (kStateSame_viewE h)

theorem kExtKeep_maskArg (a : Handle) (V : List MV) : KExtKeep (maskArg a V) := by
  unfold maskArg
  refine kExtKeep_bind (kExtKeep_maskLbr a) (fun r => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_maskView a) (fun v => ?_)
    split <;> exact kExtKeep_pure _

theorem kExtKeep_maskBeta : ∀ (n : Nat) (t : Handle) (V A : List MV), KExtKeep (maskBeta n t V A)
  | 0, _, _, _ => by unfold maskBeta; exact kExtKeep_pure _
  | _ + 1, _, _, [] => by unfold maskBeta; exact kExtKeep_pure _
  | n + 1, t, V, v :: r => by
    unfold maskBeta
    refine kExtKeep_bind (kExtKeep_maskView t) (fun x => ?_)
    split
    · exact kExtKeep_maskBeta n _ _ _
    · exact kExtKeep_pure _

theorem kExtKeep_maskHead : ∀ (n : Nat) (t : Handle) (V : List MV), KExtKeep (maskHead n t V)
  | 0, _, _ => by unfold maskHead; exact kExtKeep_throw _
  | n + 1, t, V => by
    unfold maskHead
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn t)) (fun h => ?_)
    refine kExtKeep_bind (kExtKeep_maskView h) (fun x => ?_)
    split
    · split
      · refine kExtKeep_bind (kExtKeep_maskView _) (fun y => ?_)
        split
        · exact kExtKeep_maskHead n _ _
        · exact kExtKeep_pure _
        · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _

theorem kExtKeep_maskKnown (fe : EnvV) (t : Handle) : KExtKeep (maskKnownF2 fe t) := by
  unfold maskKnownF2
  exact kExtKeep_bind (PropPW.kExtKeep_proofPWLH fe t) (fun _ => kExtKeep_pure _)

theorem kExtKeep_maskStands (fe : EnvV) (n : Nat) (t : Handle) (V : List MV) : KExtKeep (maskStandsF2 fe n t V) := by
  unfold maskStandsF2
  refine kExtKeep_bind (kExtKeep_maskView t) (fun x => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_maskHead n t V) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_maskView _) (fun y => ?_)
      split <;> first | exact kExtKeep_maskKnown fe _ | exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_maskAsk {go : Handle → List MV → MW → RM (Bool × MW)} (hg : ∀ t V w, KExtKeep (go t V w)) :
    ∀ (A : List MV) (w : MW), KExtKeep (maskAsk go A w)
  | [], _ => by unfold maskAsk; exact kExtKeep_pure _
  | .hole j :: r, w => by
    unfold maskAsk
    split
    · exact kExtKeep_maskAsk hg r w
    · split
      · exact kExtKeep_pure _
      · exact kExtKeep_maskAsk hg r _
  | .clo _ _ false :: r, w => by unfold maskAsk; exact kExtKeep_maskAsk hg r w
  | .clo t V true :: r, w => by
    unfold maskAsk
    refine kExtKeep_bind (hg t V w) (fun p => ?_)
    split
    split
    · exact kExtKeep_maskAsk hg r _
    · exact kExtKeep_pure _

theorem kExtKeep_maskMeet (fe : EnvV) (t : Handle) (p : MF) : KExtKeep (maskMeetF2 fe t p) := by
  cases p
  · exact kExtKeep_pure _
  · exact kExtKeep_maskKnown fe t
  · refine kExtKeep_bind (kExtKeep_maskKnown fe t) (fun o => ?_)
    split <;> exact kExtKeep_pure _

theorem kExtKeep_maskStuck (fe : EnvV) (t : Handle) (A : List MV) (p : MF) (w : MW) : KExtKeep (maskStuckF2 fe t A p w) := by
  unfold maskStuckF2
  split
  · refine kExtKeep_bind (kExtKeep_maskMeet fe t p) (fun o => ?_)
    split <;> exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_maskClosed (r : Handle) (A : List MV) (p : MF) (w : MW) : KExtKeep (maskClosed r A p w) := by
  unfold maskClosed
  refine kExtKeep_bind (kExtKeep_maskLbr r) (fun n => ?_)
  split <;> exact kExtKeep_pure _

theorem kExtKeep_maskField (fe : EnvV) (u : Handle) (A : List MV) (p : MF) (w : MW) : KExtKeep (maskFieldF2 fe u A p w) := by
  unfold maskFieldF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kExtKeep_pure _
  · split
    · exact kExtKeep_maskStuck fe _ A p w
    · exact kExtKeep_maskClosed _ _ _ _

theorem kExtKeep_maskOther (t : Handle) (V A : List MV) (w : MW) : KExtKeep (maskOther t V A w) := by
  unfold maskOther
  refine kExtKeep_bind (kExtKeep_maskLbr t) (fun n => ?_)
  split <;> exact kExtKeep_pure _

theorem kExtKeep_maskStruct (e : Handle) (V : List MV) : KExtKeep (maskStruct e V) := by
  unfold maskStruct
  refine kExtKeep_bind (kExtKeep_maskLbr e) (fun n => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_maskView e) (fun x => ?_)
    split
    · split
      · refine kExtKeep_bind (kExtKeep_maskLbr _) (fun n => ?_)
        split <;> exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _

/-! ## The walk -/

theorem kExtKeep_maskDefn (fe : EnvV) (t us : Handle) (cv : CValH) (v : Handle) (hint : ConLeche.ReducibilityHint) (A : List MV) (w : MW) :
    KExtKeep (maskDefnF2 fe t us cv v hint A w) := by
  unfold maskDefnF2 projFnH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsLen us)) (fun n => ?_)
  split
  · exact kExtKeep_pure _
  · split
    · exact kExtKeep_pure _
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_projFnGo _ _ _) (fun o => ?_)
      split
      · split
        · split
          · exact kExtKeep_pure _
          · refine kExtKeep_bind (kExtKeep_maskLbr _) (fun n => ?_)
            split
            · exact kExtKeep_bind (kExtKeep_mkProjH _ _ _) (fun u => kExtKeep_maskField fe u _ _ w)
            · exact kExtKeep_pure _
        · exact kExtKeep_pure _
      · refine kExtKeep_bind (by unfold keptVal; exact kExtKeep_of_stateSame (kStateSame_probeConstVal _)) (fun o => ?_)
        split
        · exact kExtKeep_maskClosed _ _ _ _
        · exact kExtKeep_pure _

theorem kExtKeep_maskConst (fe : EnvV) (t c us : Handle) (A : List MV) (p : MF) (w : MW) : KExtKeep (maskConstF2 fe t c us A p w) := by
  unfold maskConstF2
  refine kExtKeep_bind (by unfold linkC; exact kExtKeep_of_stateSame (kStateSame_get_pure _)) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_pure _
  · split
    · exact kExtKeep_pure _
    · split
      · exact kExtKeep_pure _
      · refine kExtKeep_bind (kExtKeep_maskMeet fe t p) (fun o => ?_)
        split
        · exact kExtKeep_pure _
        · exact kExtKeep_pure _
        · split
          · exact kExtKeep_maskDefn fe t us _ _ _ A w
          · exact kExtKeep_pure _

/-- **One turn of the dispatcher.** -/
theorem kExtKeep_maskStep (fe : EnvV) (t : Handle) (V A : List MV) (p : MF) (w : MW) : KExtKeep (maskStepF2 fe t V A p w) := by
  unfold maskStepF2
  refine kExtKeep_bind (kExtKeep_maskView t) (fun x => ?_)
  split
  · split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_maskArg _ V) (fun o => ?_)
      split <;> exact kExtKeep_pure _
  · split <;> exact kExtKeep_pure _
  · split
    · exact kExtKeep_maskOther t V A w
    · refine kExtKeep_bind (kExtKeep_maskLbr t) (fun r => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_bind (kExtKeep_maskBeta _ _ _ _) (fun _ => kExtKeep_pure _)
  · exact kExtKeep_maskStuck fe t A p w
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_maskLbr t) (fun r => ?_)
    split
    · exact kExtKeep_maskField fe t A p w
    · refine kExtKeep_bind (kExtKeep_maskStruct _ V) (fun o => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_bind (kExtKeep_mkProjH _ _ _) (fun u => kExtKeep_maskField fe u A p w)
  · exact kExtKeep_maskConst fe t _ _ A p w
  · exact kExtKeep_maskOther t V A w

theorem kExtKeep_maskDisp (fe : EnvV) {go : Handle → List MV → MW → RM (Bool × MW)} (hg : ∀ t V w, KExtKeep (go t V w)) :
    ∀ (n : Nat) (t : Handle) (V A : List MV) (p : MF) (w : MW), KExtKeep (maskDispF2 fe go n t V A p w)
  | 0, _, _, _, _, _ => by unfold maskDispF2; exact kExtKeep_pure _
  | n + 1, t, V, A, p, w => by
    unfold maskDispF2
    refine kExtKeep_bind (kExtKeep_maskStep fe t V A p _) (fun x => ?_)
    split
    · exact kExtKeep_maskDisp fe hg n _ _ _ _ _
    · exact kExtKeep_maskAsk hg _ _
    · exact kExtKeep_pure _

theorem kExtKeep_maskPlace (fe : EnvV) : ∀ (lv : Nat) (t : Handle) (V : List MV) (w : MW), KExtKeep (maskPlaceF2 fe lv t V w)
  | 0, _, _, _ => by unfold maskPlaceF2; exact kExtKeep_pure _
  | lv + 1, t, V, w => by
    unfold maskPlaceF2
    refine kExtKeep_bind (kExtKeep_maskStands fe _ t V) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_pure _
    · exact kExtKeep_maskDisp fe (kExtKeep_maskPlace fe lv) _ _ _ _ _ _

/-- **`proj_mask`.** -/
theorem kExtKeep_projMaskH (fe : EnvV) (W : Handle) (m : Nat) : KExtKeep (projMaskHF2 fe W m) := by
  unfold projMaskHF2 maskWalkHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
  dsimp only
  split
  · exact kExtKeep_pure _
  refine kExtKeep_bind (kExtKeep_maskLbr W) (fun r => ?_)
  split
  · exact kExtKeep_pure _
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kExtKeep_pure _
  refine kExtKeep_bind (kExtKeep_modify (fun s => ExtTop.refl _)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_maskDisp fe (kExtKeep_maskPlace fe _) _ _ _ _ _ _) (fun x => ?_)
  obtain ⟨b, w⟩ := x
  dsimp only
  refine kExtKeep_bind (kExtKeep_modify (fun s => ExtTop.refl _)) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_bind (kExtKeep_modify (fun s => by split <;> exact ExtTop.refl _)) (fun _ => kExtKeep_pure _)

end ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
