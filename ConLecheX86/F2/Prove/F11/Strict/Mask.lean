import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.BodiesU5

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F11.Strict.M3c
open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.F2.Prove.F11.Strict.Infer
open ConLecheX86.F2.Prove.F11.Strict.M3a
open ConLecheX86.F2.Prove.F11.Strict.M3aShared
open ConLecheX86.F2.Prove.F11.Strict.PropPW
open ConLecheX86.F2.Prove.F11.Strict.Iota
open ConLecheX86.F2.Prove.F11.Strict.WhnfCore

namespace ConLecheX86.F2.Prove.F11.Strict.Defeq

variable {dd : Nat}

open ConLecheX86.F2.Prove.F11.Strict.Defeq
open ConLecheX86.Link.Head

theorem st_projFnGo : ∀ (fuel n : Nat) (v : H), St dd (projFnGo fuel n v)
  | 0, _, _ => by unfold projFnGo; exact st_throw _
  | fuel + 1, n, v => by
    unfold projFnGo
    refine st_bind (rd_viewE v) (fun w => ?_)
    split
    · exact st_projFnGo fuel _ _
    · refine st_bind (rd_viewE _) (fun w' => ?_)
      split <;> exact st_pure _
    · exact st_pure _

theorem st_maskLbr (h : Handle) : St dd (lbrM h) := by
  unfold lbrM; exact st_get_pure (fun _ => rfl)

theorem st_maskView (h : Handle) : St dd (viewE h) := rd_viewE h

theorem st_maskArg (a : Handle) (V : List MV) : St dd (maskArg a V) := by
  unfold maskArg
  refine st_bind (st_maskLbr a) (fun r => ?_)
  split
  · exact st_pure _
  · refine st_bind (st_maskView a) (fun v => ?_)
    split <;> exact st_pure _

theorem st_maskBeta : ∀ (n : Nat) (t : Handle) (V A : List MV), St dd (maskBeta n t V A)
  | 0, _, _, _ => by unfold maskBeta; exact st_pure _
  | _ + 1, _, _, [] => by unfold maskBeta; exact st_pure _
  | n + 1, t, V, v :: r => by
    unfold maskBeta
    refine st_bind (st_maskView t) (fun x => ?_)
    split
    · exact st_maskBeta n _ _ _
    · exact st_pure _

theorem st_maskHead : ∀ (n : Nat) (t : Handle) (V : List MV), St dd (maskHead n t V)
  | 0, _, _ => by unfold maskHead; exact st_throw _
  | n + 1, t, V => by
    unfold maskHead
    refine st_bind (rd_Red_appFn t) (fun h => ?_)
    refine st_bind (st_maskView h) (fun x => ?_)
    split
    · split
      · refine st_bind (st_maskView _) (fun y => ?_)
        split
        · exact st_maskHead n _ _
        · exact st_pure _
        · exact st_pure _
      · exact st_pure _
    · exact st_pure _

theorem st_maskKnown (fe : EnvV) (t : Handle) : St dd (maskKnownF2 fe t) := by
  unfold maskKnownF2
  exact st_bind (PropPW.st_proofPWLH fe t) (fun _ => st_pure _)

theorem st_maskStands (fe : EnvV) (n : Nat) (t : Handle) (V : List MV) : St dd (maskStandsF2 fe n t V) := by
  unfold maskStandsF2
  refine st_bind (st_maskView t) (fun x => ?_)
  split
  · refine st_bind (st_maskHead n t V) (fun o => ?_)
    split
    · exact st_pure _
    · refine st_bind (st_maskView _) (fun y => ?_)
      split <;> first | exact st_maskKnown fe _ | exact st_pure _
  · exact st_pure _

theorem st_maskAsk {go : Handle → List MV → MW → RM (Bool × MW)} (hg : ∀ t V w, St dd (go t V w)) :
    ∀ (A : List MV) (w : MW), St dd (maskAsk go A w)
  | [], _ => by unfold maskAsk; exact st_pure _
  | .hole j :: r, w => by
    unfold maskAsk
    split
    · exact st_maskAsk hg r w
    · split
      · exact st_pure _
      · exact st_maskAsk hg r _
  | .clo _ _ false :: r, w => by unfold maskAsk; exact st_maskAsk hg r w
  | .clo t V true :: r, w => by
    unfold maskAsk
    refine st_bind (hg t V w) (fun p => ?_)
    split
    split
    · exact st_maskAsk hg r _
    · exact st_pure _

theorem st_maskMeet (fe : EnvV) (t : Handle) (p : MF) : St dd (maskMeetF2 fe t p) := by
  cases p
  · exact st_pure _
  · exact st_maskKnown fe t
  · refine st_bind (st_maskKnown fe t) (fun o => ?_)
    split <;> exact st_pure _

theorem st_maskStuck (fe : EnvV) (t : Handle) (A : List MV) (p : MF) (w : MW) : St dd (maskStuckF2 fe t A p w) := by
  unfold maskStuckF2
  split
  · refine st_bind (st_maskMeet fe t p) (fun o => ?_)
    split <;> exact st_pure _
  · exact st_pure _

theorem st_maskClosed (r : Handle) (A : List MV) (p : MF) (w : MW) : St dd (maskClosed r A p w) := by
  unfold maskClosed
  refine st_bind (st_maskLbr r) (fun n => ?_)
  split <;> exact st_pure _

theorem st_maskField (fe : EnvV) (u : Handle) (A : List MV) (p : MF) (w : MW) : St dd (maskFieldF2 fe u A p w) := by
  unfold maskFieldF2
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  split
  · exact st_pure _
  · split
    · exact st_maskStuck fe _ A p w
    · exact st_maskClosed _ _ _ _

theorem st_maskOther (t : Handle) (V A : List MV) (w : MW) : St dd (maskOther t V A w) := by
  unfold maskOther
  refine st_bind (st_maskLbr t) (fun n => ?_)
  split <;> exact st_pure _

theorem st_maskStruct (e : Handle) (V : List MV) : St dd (maskStruct e V) := by
  unfold maskStruct
  refine st_bind (st_maskLbr e) (fun n => ?_)
  split
  · exact st_pure _
  · refine st_bind (st_maskView e) (fun x => ?_)
    split
    · split
      · refine st_bind (st_maskLbr _) (fun n => ?_)
        split <;> exact st_pure _
      · exact st_pure _
    · exact st_pure _

theorem st_maskDefn (fe : EnvV) (t us : Handle) (cv : CValH) (v : Handle) (hint : ConLeche.ReducibilityHint) (A : List MV) (w : MW) :
    St dd (maskDefnF2 fe t us cv v hint A w) := by
  unfold maskDefnF2 projFnH
  refine st_bind (rd_Red_lsLen us) (fun n => ?_)
  split
  · exact st_pure _
  · split
    · exact st_pure _
    · exact st_pure _
    · refine st_bind (st_projFnGo _ _ _) (fun o => ?_)
      split
      · split
        · split
          · exact st_pure _
          · refine st_bind (st_maskLbr _) (fun n => ?_)
            split
            · exact st_bind (st_mkProjH _ _ _) (fun u => st_maskField fe u _ _ w)
            · exact st_pure _
        · exact st_pure _
      · refine st_bind (by unfold keptVal; exact st_probeConstVal _) (fun o => ?_)
        split
        · exact st_maskClosed _ _ _ _
        · exact st_pure _

theorem st_maskConst (fe : EnvV) (t c us : Handle) (A : List MV) (p : MF) (w : MW) : St dd (maskConstF2 fe t c us A p w) := by
  unfold maskConstF2
  refine st_bind (by unfold linkC; exact st_get_pure (fun _ => rfl)) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_pure _
  · split
    · exact st_pure _
    · split
      · exact st_pure _
      · refine st_bind (st_maskMeet fe t p) (fun o => ?_)
        split
        · exact st_pure _
        · exact st_pure _
        · split
          · exact st_maskDefn fe t us _ _ _ A w
          · exact st_pure _

theorem st_maskStep (fe : EnvV) (t : Handle) (V A : List MV) (p : MF) (w : MW) : St dd (maskStepF2 fe t V A p w) := by
  unfold maskStepF2
  refine st_bind (st_maskView t) (fun x => ?_)
  split
  · split
    · exact st_pure _
    · refine st_bind (st_maskArg _ V) (fun o => ?_)
      split <;> exact st_pure _
  · split <;> exact st_pure _
  · split
    · exact st_maskOther t V A w
    · refine st_bind (st_maskLbr t) (fun r => ?_)
      split
      · exact st_pure _
      · exact st_bind (st_maskBeta _ _ _ _) (fun _ => st_pure _)
  · exact st_maskStuck fe t A p w
  · exact st_pure _
  · refine st_bind (st_maskLbr t) (fun r => ?_)
    split
    · exact st_maskField fe t A p w
    · refine st_bind (st_maskStruct _ V) (fun o => ?_)
      split
      · exact st_pure _
      · exact st_bind (st_mkProjH _ _ _) (fun u => st_maskField fe u A p w)
  · exact st_maskConst fe t _ _ A p w
  · exact st_maskOther t V A w

theorem st_maskDisp (fe : EnvV) {go : Handle → List MV → MW → RM (Bool × MW)} (hg : ∀ t V w, St dd (go t V w)) :
    ∀ (n : Nat) (t : Handle) (V A : List MV) (p : MF) (w : MW), St dd (maskDispF2 fe go n t V A p w)
  | 0, _, _, _, _, _ => by unfold maskDispF2; exact st_pure _
  | n + 1, t, V, A, p, w => by
    unfold maskDispF2
    refine st_bind (st_maskStep fe t V A p _) (fun x => ?_)
    split
    · exact st_maskDisp fe hg n _ _ _ _ _
    · exact st_maskAsk hg _ _
    · exact st_pure _

theorem st_maskPlace (fe : EnvV) : ∀ (lv : Nat) (t : Handle) (V : List MV) (w : MW), St dd (maskPlaceF2 fe lv t V w)
  | 0, _, _, _ => by unfold maskPlaceF2; exact st_pure _
  | lv + 1, t, V, w => by
    unfold maskPlaceF2
    refine st_bind (st_maskStands fe _ t V) (fun o => ?_)
    split
    · exact st_pure _
    · exact st_pure _
    · exact st_maskDisp fe (st_maskPlace fe lv) _ _ _ _ _ _

theorem st_projMaskH (fe : EnvV) (W : Handle) (m : Nat) : St dd (projMaskHF2 fe W m) := by
  unfold projMaskHF2 maskWalkHF2
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  dsimp only
  split
  · exact st_pure _
  refine st_bind (st_maskLbr W) (fun r => ?_)
  split
  · exact st_pure _
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  split
  · exact st_pure _
  refine st_bind (st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun _ => ?_)
  refine st_bind (st_maskDisp fe (st_maskPlace fe _) _ _ _ _ _ _) (fun x => ?_)
  obtain ⟨b, w⟩ := x
  dsimp only
  refine st_bind (st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun _ => ?_)
  split
  · exact st_pure _
  · exact st_bind (st_pass (Pass.ite (fun _ => Iff.rfl) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ Pass.id)) (fun _ => st_pure _)

end ConLecheX86.F2.Prove.F11.Strict.Defeq
