import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.F2.Compose.Values.HeadKeeps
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

open ConLecheX86.Link.Head

/-! ## Reads -/

theorem kDeclKeep_projFnGo : ∀ (fuel n : Nat) (v : H), KDeclKeep (projFnGo fuel n v)
  | 0, _, _ => by unfold projFnGo; exact kDeclKeep_throw _
  | fuel + 1, n, v => by
    unfold projFnGo
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE v)) (fun w => ?_)
    split
    · exact kDeclKeep_projFnGo fuel _ _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun w' => ?_)
      split <;> exact kDeclKeep_pure _
    · exact kDeclKeep_pure _

theorem kDeclKeep_maskLbr (h : Handle) : KDeclKeep (lbrM h) := by
  unfold lbrM; exact kDeclKeep_of_stateSame (kStateSame_get_pure _)

theorem kDeclKeep_maskView (h : Handle) : KDeclKeep (viewE h) := kDeclKeep_of_stateSame (kStateSame_viewE h)

theorem kDeclKeep_maskArg (a : Handle) (V : List MV) : KDeclKeep (maskArg a V) := by
  unfold maskArg
  refine kDeclKeep_bind (kDeclKeep_maskLbr a) (fun r => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_maskView a) (fun v => ?_)
    split <;> exact kDeclKeep_pure _

theorem kDeclKeep_maskBeta : ∀ (n : Nat) (t : Handle) (V A : List MV), KDeclKeep (maskBeta n t V A)
  | 0, _, _, _ => by unfold maskBeta; exact kDeclKeep_pure _
  | _ + 1, _, _, [] => by unfold maskBeta; exact kDeclKeep_pure _
  | n + 1, t, V, v :: r => by
    unfold maskBeta
    refine kDeclKeep_bind (kDeclKeep_maskView t) (fun x => ?_)
    split
    · exact kDeclKeep_maskBeta n _ _ _
    · exact kDeclKeep_pure _

theorem kDeclKeep_maskHead : ∀ (n : Nat) (t : Handle) (V : List MV), KDeclKeep (maskHead n t V)
  | 0, _, _ => by unfold maskHead; exact kDeclKeep_throw _
  | n + 1, t, V => by
    unfold maskHead
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn t)) (fun h => ?_)
    refine kDeclKeep_bind (kDeclKeep_maskView h) (fun x => ?_)
    split
    · split
      · refine kDeclKeep_bind (kDeclKeep_maskView _) (fun y => ?_)
        split
        · exact kDeclKeep_maskHead n _ _
        · exact kDeclKeep_pure _
        · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _

theorem kDeclKeep_maskKnown (fe : EnvV) (t : Handle) : KDeclKeep (maskKnownF2 fe t) := by
  unfold maskKnownF2
  exact kDeclKeep_bind (kDeclKeep_proofPWLHF2 fe t) (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_maskStands (fe : EnvV) (n : Nat) (t : Handle) (V : List MV) : KDeclKeep (maskStandsF2 fe n t V) := by
  unfold maskStandsF2
  refine kDeclKeep_bind (kDeclKeep_maskView t) (fun x => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_maskHead n t V) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_maskView _) (fun y => ?_)
      split <;> first | exact kDeclKeep_maskKnown fe _ | exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_maskAsk {go : Handle → List MV → MW → RM (Bool × MW)} (hg : ∀ t V w, KDeclKeep (go t V w)) :
    ∀ (A : List MV) (w : MW), KDeclKeep (maskAsk go A w)
  | [], _ => by unfold maskAsk; exact kDeclKeep_pure _
  | .hole j :: r, w => by
    unfold maskAsk
    split
    · exact kDeclKeep_maskAsk hg r w
    · split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_maskAsk hg r _
  | .clo _ _ false :: r, w => by unfold maskAsk; exact kDeclKeep_maskAsk hg r w
  | .clo t V true :: r, w => by
    unfold maskAsk
    refine kDeclKeep_bind (hg t V w) (fun p => ?_)
    split
    split
    · exact kDeclKeep_maskAsk hg r _
    · exact kDeclKeep_pure _

theorem kDeclKeep_maskMeet (fe : EnvV) (t : Handle) (p : MF) : KDeclKeep (maskMeetF2 fe t p) := by
  cases p
  · exact kDeclKeep_pure _
  · exact kDeclKeep_maskKnown fe t
  · refine kDeclKeep_bind (kDeclKeep_maskKnown fe t) (fun o => ?_)
    split <;> exact kDeclKeep_pure _

theorem kDeclKeep_maskStuck (fe : EnvV) (t : Handle) (A : List MV) (p : MF) (w : MW) : KDeclKeep (maskStuckF2 fe t A p w) := by
  unfold maskStuckF2
  split
  · refine kDeclKeep_bind (kDeclKeep_maskMeet fe t p) (fun o => ?_)
    split <;> exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_maskClosed (r : Handle) (A : List MV) (p : MF) (w : MW) : KDeclKeep (maskClosed r A p w) := by
  unfold maskClosed
  refine kDeclKeep_bind (kDeclKeep_maskLbr r) (fun n => ?_)
  split <;> exact kDeclKeep_pure _

theorem kDeclKeep_maskField (fe : EnvV) (u : Handle) (A : List MV) (p : MF) (w : MW) : KDeclKeep (maskFieldF2 fe u A p w) := by
  unfold maskFieldF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kDeclKeep_pure _
  · split
    · exact kDeclKeep_maskStuck fe _ A p w
    · exact kDeclKeep_maskClosed _ _ _ _

theorem kDeclKeep_maskOther (t : Handle) (V A : List MV) (w : MW) : KDeclKeep (maskOther t V A w) := by
  unfold maskOther
  refine kDeclKeep_bind (kDeclKeep_maskLbr t) (fun n => ?_)
  split <;> exact kDeclKeep_pure _

theorem kDeclKeep_maskStruct (e : Handle) (V : List MV) : KDeclKeep (maskStruct e V) := by
  unfold maskStruct
  refine kDeclKeep_bind (kDeclKeep_maskLbr e) (fun n => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_maskView e) (fun x => ?_)
    split
    · split
      · refine kDeclKeep_bind (kDeclKeep_maskLbr _) (fun n => ?_)
        split <;> exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _

/-! ## The walk -/

theorem kDeclKeep_maskDefn (fe : EnvV) (t us : Handle) (cv : CValH) (v : Handle) (hint : ConLeche.ReducibilityHint) (A : List MV) (w : MW) :
    KDeclKeep (maskDefnF2 fe t us cv v hint A w) := by
  unfold maskDefnF2 projFnH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsLen us)) (fun n => ?_)
  split
  · exact kDeclKeep_pure _
  · split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_projFnGo _ _ _) (fun o => ?_)
      split
      · split
        · split
          · exact kDeclKeep_pure _
          · refine kDeclKeep_bind (kDeclKeep_maskLbr _) (fun n => ?_)
            split
            · exact kDeclKeep_bind (kDeclKeep_mkProjHF2 _ _ _) (fun u => kDeclKeep_maskField fe u _ _ w)
            · exact kDeclKeep_pure _
        · exact kDeclKeep_pure _
      · refine kDeclKeep_bind (by unfold keptVal; exact kDeclKeep_of_stateSame (kStateSame_probeConstVal _)) (fun o => ?_)
        split
        · exact kDeclKeep_maskClosed _ _ _ _
        · exact kDeclKeep_pure _

theorem kDeclKeep_maskConst (fe : EnvV) (t c us : Handle) (A : List MV) (p : MF) (w : MW) : KDeclKeep (maskConstF2 fe t c us A p w) := by
  unfold maskConstF2
  refine kDeclKeep_bind (by unfold linkC; exact kDeclKeep_of_stateSame (kStateSame_get_pure _)) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _
  · split
    · exact kDeclKeep_pure _
    · split
      · exact kDeclKeep_pure _
      · refine kDeclKeep_bind (kDeclKeep_maskMeet fe t p) (fun o => ?_)
        split
        · exact kDeclKeep_pure _
        · exact kDeclKeep_pure _
        · split
          · exact kDeclKeep_maskDefn fe t us _ _ _ A w
          · exact kDeclKeep_pure _

/-- **One turn of the dispatcher.** -/
theorem kDeclKeep_maskStep (fe : EnvV) (t : Handle) (V A : List MV) (p : MF) (w : MW) : KDeclKeep (maskStepF2 fe t V A p w) := by
  unfold maskStepF2
  refine kDeclKeep_bind (kDeclKeep_maskView t) (fun x => ?_)
  split
  · split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_maskArg _ V) (fun o => ?_)
      split <;> exact kDeclKeep_pure _
  · split <;> exact kDeclKeep_pure _
  · split
    · exact kDeclKeep_maskOther t V A w
    · refine kDeclKeep_bind (kDeclKeep_maskLbr t) (fun r => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_bind (kDeclKeep_maskBeta _ _ _ _) (fun _ => kDeclKeep_pure _)
  · exact kDeclKeep_maskStuck fe t A p w
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_maskLbr t) (fun r => ?_)
    split
    · exact kDeclKeep_maskField fe t A p w
    · refine kDeclKeep_bind (kDeclKeep_maskStruct _ V) (fun o => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_bind (kDeclKeep_mkProjHF2 _ _ _) (fun u => kDeclKeep_maskField fe u A p w)
  · exact kDeclKeep_maskConst fe t _ _ A p w
  · exact kDeclKeep_maskOther t V A w

theorem kDeclKeep_maskDisp (fe : EnvV) {go : Handle → List MV → MW → RM (Bool × MW)} (hg : ∀ t V w, KDeclKeep (go t V w)) :
    ∀ (n : Nat) (t : Handle) (V A : List MV) (p : MF) (w : MW), KDeclKeep (maskDispF2 fe go n t V A p w)
  | 0, _, _, _, _, _ => by unfold maskDispF2; exact kDeclKeep_pure _
  | n + 1, t, V, A, p, w => by
    unfold maskDispF2
    refine kDeclKeep_bind (kDeclKeep_maskStep fe t V A p _) (fun x => ?_)
    split
    · exact kDeclKeep_maskDisp fe hg n _ _ _ _ _
    · exact kDeclKeep_maskAsk hg _ _
    · exact kDeclKeep_pure _

theorem kDeclKeep_maskPlace (fe : EnvV) : ∀ (lv : Nat) (t : Handle) (V : List MV) (w : MW), KDeclKeep (maskPlaceF2 fe lv t V w)
  | 0, _, _, _ => by unfold maskPlaceF2; exact kDeclKeep_pure _
  | lv + 1, t, V, w => by
    unfold maskPlaceF2
    refine kDeclKeep_bind (kDeclKeep_maskStands fe _ t V) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
    · exact kDeclKeep_maskDisp fe (kDeclKeep_maskPlace fe lv) _ _ _ _ _ _

/-- **`proj_mask`.** -/
theorem kDeclKeep_projMaskH (fe : EnvV) (W : Handle) (m : Nat) : KDeclKeep (projMaskHF2 fe W m) := by
  unfold projMaskHF2 maskWalkHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => ?_)
  dsimp only
  split
  · exact kDeclKeep_pure _
  refine kDeclKeep_bind (kDeclKeep_maskLbr W) (fun r => ?_)
  split
  · exact kDeclKeep_pure _
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kDeclKeep_pure _
  refine kDeclKeep_bind (kDeclKeep_modify (fun s => rfl)) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_maskDisp fe (kDeclKeep_maskPlace fe _) _ _ _ _ _ _) (fun x => ?_)
  obtain ⟨b, w⟩ := x
  dsimp only
  refine kDeclKeep_bind (kDeclKeep_modify (fun s => rfl)) (fun _ => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_bind (kDeclKeep_modify (fun s => by split <;> exact rfl)) (fun _ => kDeclKeep_pure _)

end ConLecheX86.F2.Compose.Values.HeadKeepsF2
