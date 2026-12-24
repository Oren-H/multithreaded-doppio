import ConLecheX86.F2.Prove.F11.ExtKeep.UnfoldLim
import ConLecheX86.F2.Prove.F11.ExtKeep.WfBack
import ConLecheX86.F2.Prove.F11.Strict.UnfoldLim
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.Head.NameFacts

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.Head

/-! ## The recursions, one step each -/

theorem headLams_eq (ty : Handle) (ts : List Handle) (b : Handle) : headLamsHF2 (ty :: ts) b = (headLamsHF2 ts b >>= fun b' => mkLamHF2 ty b') := rfl

theorem headLoop_zero (fe : EnvV) (num : Handle → Nat) (k : KnotH) (D : Nat) (E : Handle) :
    headLoopHF2 fe num k D 0 E = (do if (← lbrM E) ≠ 0 then pure none else pure (some E)) := rfl

theorem headLoop_succ (fe : EnvV) (num : Handle → Nat) (k : KnotH) (D n : Nat) (E : Handle) :
    headLoopHF2 fe num k D (n + 1) E = (do
      if (← lbrM E) ≠ 0 then pure none
      else
      match headPiece fe num (← get).store E with
      | none => pure (some E)
      | some (c, as, bs) => do
        let v ← constValHF2 fe c
        if (← lbrM v) ≠ 0 then pure (some E)
        else do
          let C ← Red.mkAppRangeF2 v as.toArray 0 as.length
          let W ← k.whnfCore false D C
          if (← lbrM W) ≠ 0 then pure (some E)
          else do
            let E' ← headTakeHF2 W bs
            headLoopHF2 fe num k D n E') := rfl

theorem headOpen_succ (fe : EnvV) (num : Handle → Nat) (k : KnotH) (d : Nat) (R : Handle) (n : Nat) (b : Handle) (ts vs : List Handle) :
    headOpenHF2 fe num k d R (n + 1) b ts vs = (do
      match (← get).store.viewE? b with
      | some (.lam ty body) => do
        let tyo ← instListRevHF2 ty vs.toArray
        withOpenF2 (d + vs.length) tyo (fun v => headOpenHF2 fe num k d R n body (ts ++ [ty]) (vs ++ [v])) (first := vs.isEmpty)
      | _ => headBodyHF2 fe num k d R b ts vs) := rfl

end ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Prove.Head

section

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Head
open ConLecheX86.Prove.F11.EnvKeepRead ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.F2.Prove.F11.ExtKeep ConLecheX86.F2.Prove.F11.ExtKeep.M3c ConLecheX86.F2.Prove.F11.ExtKeep.M3a ConLecheX86.F2.Prove.F11.ExtKeep.PropPW
open ConLecheX86.F2.Prove.F11.ExtKeep.Infer ConLecheX86.F2.Prove.F11.ExtKeep.Defeq ConLecheX86.F2.Prove.F11.ExtKeep.Knot ConLecheX86.Prove.F11.ExtKeep.PropPW

theorem kExtKeep_headTake (W : Handle) (bs : List Handle) : KExtKeep (headTakeHF2 W bs) := by
  unfold headTakeHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  exact kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.Infer.kExtKeep_instListRevH _ _ _) (fun _ => ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_Red_mkAppRange _ _ _ _)

theorem kExtKeep_headLams : ∀ (ts : List Handle) (b : Handle), KExtKeep (headLamsHF2 ts b)
  | [], b => kExtKeep_pure b
  | ty :: ts, b => by
    rw [headLams_eq]
    exact kExtKeep_bind (kExtKeep_headLams ts b) (fun _ => ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_mkLamH _ _)

theorem kExtKeep_headFormOf (R : Handle) (ts : List Handle) (c : Handle) : KExtKeep (headFormOfF2 R ts c) := by
  unfold headFormOfF2
  refine kExtKeep_bind (kExtKeep_headLams ts c) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _)

theorem kExtKeep_headEnd (d : Nat) (R : Handle) (ts vs : List Handle) (o : Option Handle) : KExtKeep (headEndHF2 d R ts vs o) := by
  cases o with
  | none => exact kExtKeep_pure _
  | some E =>
    unfold headEndHF2
    exact kExtKeep_bind (kExtKeep_closeHF2 _ _ _ _) (fun _ => kExtKeep_headFormOf _ _ _)

/-- The steps, the questions at the depth `D`. -/
theorem kExtKeep_headLoop {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (num : Handle → Nat) (D : Nat) : ∀ (n : Nat) (E : Handle), KExtKeep (headLoopHF2 fe num k D n E)
  | 0, E => by
    rw [headLoop_zero]
    exact kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _))
  | n + 1, E => by
    rw [headLoop_succ]
    refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.M3c.kExtKeep_constValH _ ConLecheX86.F2.Prove.F11.ExtKeep.PropPW.kExtKeep_instLevelParamsH _) (fun _ => kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_))
      refine kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_Red_mkAppRange _ _ _ _) (fun _ => kExtKeep_bind (hK.whnfCore _ _ _) (fun _ => kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)))
      exact kExtKeep_bind (kExtKeep_headTake _ _) (fun _ => kExtKeep_headLoop hK fe num D n _)

theorem kExtKeep_headBody {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (num : Handle → Nat) (d : Nat) (R b : Handle) (ts vs : List Handle) :
    KExtKeep (headBodyHF2 fe num k d R b ts vs) := by
  unfold headBodyHF2
  refine kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.Infer.kExtKeep_instListRevH _ _ _) (fun _ => ?_)
  exact kExtKeep_bind (kExtKeep_headLoop hK fe num _ 8 _) (fun _ => kExtKeep_headEnd _ _ _ _ _)

/-- The binders: at most `n` more, under those of `vs`. -/
theorem kExtKeep_headOpen {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (num : Handle → Nat) (d : Nat) (R : Handle) :
    ∀ (n : Nat) (b : Handle) (ts vs : List Handle), KExtKeep (headOpenHF2 fe num k d R n b ts vs)
  | 0, b, ts, vs =>
    kExtKeep_headBody hK fe num d R b ts vs
  | n + 1, b, ts, vs => by
    rw [headOpen_succ]
    refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    split
    · refine kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.Infer.kExtKeep_instListRevH _ _ _) (fun _ => ?_)
      refine kExtKeep_withOpenF2 (fun v => ?_)
      have h := kExtKeep_headOpen hK fe num d R n
      exact h _ _ _
    · exact kExtKeep_headBody hK fe num d R b ts vs

theorem kExtKeep_headForm {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (num : Handle → Nat) (d : Nat) (P : Handle) (nk : Nat) : KExtKeep (headFormHF2 fe num k d P nk) := by
  unfold headFormHF2
  refine kExtKeep_bind (hK.whnfCore _ _ _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  dsimp only
  split
  · exact kExtKeep_ite (kExtKeep_headOpen hK fe num d _ _ _ [] []) (kExtKeep_pure _)
  · exact kExtKeep_pure _

theorem kExtKeep_headOnM (v : BitVec 64) : KExtKeep (headOnM v) := kExtKeep_modify (fun s => ExtTop.refl _)

/-- **The head form of a closed application**, as it is made. -/
theorem kExtKeep_wmHead {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (num : Handle → Nat) (P : Handle) (d nk : Nat) : KExtKeep (wmHeadHF2 fe num k P d nk) := by
  unfold wmHeadHF2
  exact kExtKeep_bind (kExtKeep_headOnM 1) fun _ => kExtKeep_bind (kExtKeep_headForm hK fe num d P nk) fun _ => kExtKeep_bind (kExtKeep_headOnM 0) fun _ => kExtKeep_pure _

end

end ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Prove.F11.Strict.Fns

section

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Head
open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.F2.Prove.F11.Strict.M3c ConLecheX86.F2.Prove.F11.Strict.M3a ConLecheX86.F2.Prove.F11.Strict.PropPW ConLecheX86.F2.Prove.F11.Strict.Iota
open ConLecheX86.F2.Prove.F11.Strict.Infer ConLecheX86.F2.Prove.F11.Strict.Defeq

variable {dd : Nat}

theorem st_headTake (W : Handle) (bs : List Handle) : St dd (headTakeHF2 W bs) := by
  unfold headTakeHF2
  refine st_get_bind (fun _ => rfl) (fun _ => ?_)
  exact st_bind (ConLecheX86.F2.Prove.F11.Strict.Infer.st_instListRevH _ _ _) (fun _ => ConLecheX86.F2.Prove.F11.Strict.M3a.st_Red_mkAppRange _ _ _ _)

theorem st_headLams : ∀ (ts : List Handle) (b : Handle), St dd (headLamsHF2 ts b)
  | [], b => st_pure b
  | ty :: ts, b => by
    rw [headLams_eq]
    exact st_bind (st_headLams ts b) (fun _ => ConLecheX86.F2.Prove.F11.Strict.Defeq.st_mkLamH _ _)

theorem st_headFormOf (R : Handle) (ts : List Handle) (c : Handle) : St dd (headFormOfF2 R ts c) := by
  unfold headFormOfF2
  refine st_bind (st_headLams ts c) (fun _ => ?_)
  refine st_get_bind (fun _ => rfl) (fun _ => ?_)
  exact st_ite (st_pure _) (st_pure _)

theorem st_headEnd (d : Nat) (R : Handle) (ts vs : List Handle) (o : Option Handle) : St dd (headEndHF2 d R ts vs o) := by
  cases o with
  | none => exact st_pure _
  | some E =>
    unfold headEndHF2
    exact st_bind (ConLecheX86.F2.Prove.F11.Strict.Knot.st_closeH _ _ _ _) (fun _ => st_headFormOf _ _ _)

/-- The steps, the questions at the depth `D`. -/
theorem st_headLoop {k : KnotH} (hK : StKnot k) (fe : EnvV) (num : Handle → Nat) (D : Nat) : ∀ (n : Nat) (E : Handle), St D (headLoopHF2 fe num k D n E)
  | 0, E => by
    rw [headLoop_zero]
    exact st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) (st_pure _))
  | n + 1, E => by
    rw [headLoop_succ]
    refine st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) ?_)
    refine st_get_bind (fun _ => rfl) (fun _ => ?_)
    split
    · exact st_pure _
    · refine st_bind (ConLecheX86.F2.Prove.F11.Strict.M3c.st_constValH _ ConLecheX86.F2.Prove.F11.Strict.PropPW.st_instLevelParamsH _) (fun _ => st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) ?_))
      refine st_bind (ConLecheX86.F2.Prove.F11.Strict.M3a.st_Red_mkAppRange _ _ _ _) (fun _ => st_bind (hK.whnfCore _ _ _) (fun _ => st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) ?_)))
      exact st_bind (st_headTake _ _) (fun _ => st_headLoop hK fe num D n _)

theorem st_headBody {k : KnotH} (hK : StKnot k) (fe : EnvV) (num : Handle → Nat) (d : Nat) (R b : Handle) (ts vs : List Handle) :
    St (d + vs.length) (headBodyHF2 fe num k d R b ts vs) := by
  unfold headBodyHF2
  refine st_bind (ConLecheX86.F2.Prove.F11.Strict.Infer.st_instListRevH _ _ _) (fun _ => ?_)
  exact st_bind (st_headLoop hK fe num _ 8 _) (fun _ => st_headEnd _ _ _ _ _)

/-- The binders: at most `n` more, under those of `vs`. -/
theorem st_headOpen {k : KnotH} (hK : StKnot k) (fe : EnvV) (num : Handle → Nat) (d : Nat) (R : Handle) :
    ∀ (n : Nat) (b : Handle) (ts vs : List Handle), St (d + vs.length) (headOpenHF2 fe num k d R n b ts vs)
  | 0, b, ts, vs =>
    st_headBody hK fe num d R b ts vs
  | n + 1, b, ts, vs => by
    rw [headOpen_succ]
    refine st_get_bind (fun _ => rfl) (fun _ => ?_)
    split
    · refine st_bind (ConLecheX86.F2.Prove.F11.Strict.Infer.st_instListRevH _ _ _) (fun _ => ?_)
      refine ConLecheX86.F2.Prove.F11.Strict.Knot.st_withOpen (fun v => ?_)
      rename_i ty body _ _
      have h := st_headOpen hK fe num d R n body (ts ++ [ty]) (vs ++ [v])
      rwa [List.length_append, List.length_singleton, ← Nat.add_assoc] at h
    · exact st_headBody hK fe num d R b ts vs

theorem st_headForm {k : KnotH} (hK : StKnot k) (fe : EnvV) (num : Handle → Nat) (d : Nat) (P : Handle) (nk : Nat) : St d (headFormHF2 fe num k d P nk) := by
  unfold headFormHF2
  refine st_bind (hK.whnfCore _ _ _) (fun _ => ?_)
  refine st_get_bind (fun _ => rfl) (fun _ => ?_)
  dsimp only
  split
  · exact st_ite (st_headOpen hK fe num d _ _ _ [] []) (st_pure _)
  · exact st_pure _

theorem st_headOnM {dp : Nat} (v : BitVec 64) : St dp (headOnM v) := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **The head form of a closed application**, as it is made. -/
theorem st_wmHead {k : KnotH} (hK : StKnot k) (fe : EnvV) (num : Handle → Nat) (P : Handle) (d nk : Nat) : St d (wmHeadHF2 fe num k P d nk) := by
  unfold wmHeadHF2
  exact st_bind (st_headOnM 1) fun _ => st_bind (st_headForm hK fe num d P nk) fun _ => st_bind (st_headOnM 0) fun _ => st_pure _

end

end ConLecheX86.F2.Prove.F11.Strict.Fns
