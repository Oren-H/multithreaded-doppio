import ConLecheX86.F2.Prove.Head.HotHeadLaws
import ConLecheX86.F2.Compose.Values.HeadKeeps
import ConLecheX86.F2.Compose.Values.UnfoldLimKeepsF2
import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.F2.Prove.Head.Fns

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Values.KeepsU5

section

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Head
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

theorem kDeclKeep_headTake (W : Handle) (bs : List Handle) : KDeclKeep (headTakeHF2 W bs) := by
  unfold headTakeHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  exact kDeclKeep_bind (kDeclKeep_instListRevHF2 _ _ _) (fun _ => kDeclKeep_Red_mkAppRangeF2 _ _ _ _)

theorem kDeclKeep_headLams : ∀ (ts : List Handle) (b : Handle), KDeclKeep (headLamsHF2 ts b)
  | [], b => kDeclKeep_pure b
  | ty :: ts, b => by
    rw [headLams_eq]
    exact kDeclKeep_bind (kDeclKeep_headLams ts b) (fun _ => kDeclKeep_mkLamHF2 _ _)

theorem kDeclKeep_headFormOf (R : Handle) (ts : List Handle) (c : Handle) : KDeclKeep (headFormOfF2 R ts c) := by
  unfold headFormOfF2
  refine kDeclKeep_bind (kDeclKeep_headLams ts c) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _)

theorem kDeclKeep_headEnd (d : Nat) (R : Handle) (ts vs : List Handle) (o : Option Handle) : KDeclKeep (headEndHF2 d R ts vs o) := by
  cases o with
  | none => exact kDeclKeep_pure _
  | some E =>
    unfold headEndHF2
    exact kDeclKeep_bind (ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.kDeclKeep_closeHF2 _ _ _ _) (fun _ => kDeclKeep_headFormOf _ _ _)

/-- The steps, the questions at the depth `D`. -/
theorem kDeclKeep_headLoop {k : KnotH} (hK : KnotKeeps k) (fe : EnvV) (num : Handle → Nat) (D : Nat) : ∀ (n : Nat) (E : Handle), KDeclKeep (headLoopHF2 fe num k D n E)
  | 0, E => by
    rw [headLoop_zero]
    exact kDeclKeep_bind (ConLecheX86.F2.Compose.Values.HeadKeepsF2.kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _))
  | n + 1, E => by
    rw [headLoop_succ]
    refine kDeclKeep_bind (ConLecheX86.F2.Compose.Values.HeadKeepsF2.kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_constValHF2 _ kDeclKeep_instLevelParamsHF2 _) (fun _ => kDeclKeep_bind (ConLecheX86.F2.Compose.Values.HeadKeepsF2.kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_))
      refine kDeclKeep_bind (kDeclKeep_Red_mkAppRangeF2 _ _ _ _) (fun _ => kDeclKeep_bind (hK.whnfCore _ _ _) (fun _ => kDeclKeep_bind (ConLecheX86.F2.Compose.Values.HeadKeepsF2.kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)))
      exact kDeclKeep_bind (kDeclKeep_headTake _ _) (fun _ => kDeclKeep_headLoop hK fe num D n _)

theorem kDeclKeep_headBody {k : KnotH} (hK : KnotKeeps k) (fe : EnvV) (num : Handle → Nat) (d : Nat) (R b : Handle) (ts vs : List Handle) :
    KDeclKeep (headBodyHF2 fe num k d R b ts vs) := by
  unfold headBodyHF2
  refine kDeclKeep_bind (kDeclKeep_instListRevHF2 _ _ _) (fun _ => ?_)
  exact kDeclKeep_bind (kDeclKeep_headLoop hK fe num _ 8 _) (fun _ => kDeclKeep_headEnd _ _ _ _ _)

/-- The binders: at most `n` more, under those of `vs`. -/
theorem kDeclKeep_headOpen {k : KnotH} (hK : KnotKeeps k) (fe : EnvV) (num : Handle → Nat) (d : Nat) (R : Handle) :
    ∀ (n : Nat) (b : Handle) (ts vs : List Handle), KDeclKeep (headOpenHF2 fe num k d R n b ts vs)
  | 0, b, ts, vs =>
    kDeclKeep_headBody hK fe num d R b ts vs
  | n + 1, b, ts, vs => by
    rw [headOpen_succ]
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_instListRevHF2 _ _ _) (fun _ => ?_)
      refine ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.kDeclKeep_withOpenF2 (fun v => ?_)
      have h := kDeclKeep_headOpen hK fe num d R n
      exact h _ _ _
    · exact kDeclKeep_headBody hK fe num d R b ts vs

theorem kDeclKeep_headForm {k : KnotH} (hK : KnotKeeps k) (fe : EnvV) (num : Handle → Nat) (d : Nat) (P : Handle) (nk : Nat) : KDeclKeep (headFormHF2 fe num k d P nk) := by
  unfold headFormHF2
  refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  dsimp only
  split
  · exact kDeclKeep_ite (kDeclKeep_headOpen hK fe num d _ _ _ [] []) (kDeclKeep_pure _)
  · exact kDeclKeep_pure _

theorem kDeclKeep_headOnM (v : BitVec 64) : KDeclKeep (headOnM v) := kDeclKeep_modify (fun _ => rfl)

/-- **The head form of a closed application**, as it is made. -/
theorem kDeclKeep_wmHead {k : KnotH} (hK : KnotKeeps k) (fe : EnvV) (num : Handle → Nat) (P : Handle) (d nk : Nat) : KDeclKeep (wmHeadHF2 fe num k P d nk) := by
  unfold wmHeadHF2
  exact kDeclKeep_bind (kDeclKeep_headOnM 1) fun _ => kDeclKeep_bind (kDeclKeep_headForm hK fe num d P nk) fun _ => kDeclKeep_bind (kDeclKeep_headOnM 0) fun _ => kDeclKeep_pure _

end

end ConLecheX86.F2.Compose.Values.KeepsU5
