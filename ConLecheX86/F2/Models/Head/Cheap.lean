module

public import ConLecheX86.F2.Models.Head.Field
import ConLeche.Verify.Shift

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche Lean.Order

/-- Every projection table's constructor is a constructor of the environment and no operation. -/
def TabOp (env : Env) : Prop := ∀ sn i e, env.findProj? sn i = some e → (∃ cv nP nF T, env.find? e.ctor = some (.ctorInfo cv nP nF T)) ∧ NoOp e.ctor

variable {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat}

/-- **What the cheap mode says of `e` where the full mode's answer is `v`.** -/
def Cheap (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (e v : Expr) : Prop :=
  ∃ w, whnfCore mode eager env d e true = .ok w ∧ whnfCore mode eager env d w false = .ok v ∧
    (w = v ∨ ∃ sn i S xs, w = Expr.mkAppN (.proj sn i S) xs ∧ whnfCore mode eager env d (.proj sn i S) true = .ok (.proj sn i S))

/-- A structure that gives its field: a literal, or the table's constructor with its arguments. -/
theorem field_shape (hT : TabOp env) {sn : Name} {i : Nat} {s m : Expr} (h : reduceProjCore mode env sn i s = some m) :
    (∃ l, s = .lit l) ∨ ∃ K us, s.getAppFn = .const K us ∧ (∃ cv nP nF T, env.find? K = some (.ctorInfo cv nP nF T)) ∧ NoOp K := by
  unfold reduceProjCore at h
  split at h
  · rename_i e he
    left
    unfold litProj? at he
    split at he
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · cases he
  split at h
  · rename_i entry hen
    split at h
    · rename_i k us hk
      dsimp only at h
      split at h
      · rename_i hc
        obtain ⟨g1, g2⟩ := hT _ _ _ hen
        exact .inr ⟨k, us, hk, hc.1 ▸ g1, hc.1 ▸ g2⟩
      · cases h
    · cases h
  · cases h

/-- Such a structure stands still for `whnfCore`, for the operations and for the unfolding. -/
theorem field_still (hT : TabOp env) {sn : Name} {i : Nat} {s m : Expr} (h : reduceProjCore mode env sn i s = some m) :
    whnfCore mode eager env d s false = .ok s ∧ reduceNat (pureFns mode eager env) env d s = .ok none ∧ unfoldDefinition env s = none := by
  rcases field_shape hT h with ⟨l, rfl⟩ | ⟨K, us, hK, ⟨cv, nP, nF, T, hf⟩, hN⟩
  · exact ⟨whnfCore_lit l, rfl, rfl⟩
  · have e : s = Expr.mkAppN (.const K us) s.getAppArgs := by rw [← hK, Expr.mkAppN_getApp]
    rw [e]
    refine ⟨whnfCore_const _ (fun cv mI rP isK rules h' => by rw [hf] at h'; cases h'), reduceNat_const hN.1 hN.2.1 hN.2.2 _, ?_⟩
    unfold unfoldDefinition
    rw [getAppFn_const]
    simp only [hf]

/-- **The cheap mode beside the full mode.** -/
theorem cheap_full (hT : TabOp env) {e v : Expr} (h : whnfCore mode eager env d e false = .ok v) : Cheap mode eager env d e v := by
  have H := knot_induct_le mode env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → c = false → Cheap mode eager env d e v)
    (fun eager wh => ∀ d e s, wh d e = .ok s → ∃ v, Cheap mode eager env d e v ∧
      (reduceNat (pureFns mode eager env) env d v = .ok none → unfoldDefinition env v = none → s = v))
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun eager => CheckM.admissible_runs3 (fun d e c v => c = false → Cheap mode eager env d e v))
    (fun eager => CheckM.admissible_runs2 (fun d e s => ∃ v, Cheap mode eager env d e v ∧
      (reduceNat (pureFns mode eager env) env d v = .ok none → unfoldDefinition env v = none → s = v)))
    (fun _ => admissible_const_true) (fun _ => admissible_const_true) (fun _ => admissible_const_true)
    (fun wc io dq inf wh hwc _ _ _ hwh hle eager d e c v h hc => by
      subst hc
      have hv : whnfCore mode eager env d e false = .ok v := by
        rw [whnfCore_unfold]
        exact CheckM.ok_of_le (whnfCoreBody.record_monotone _ mode id monotone_id env false d e _ _ (hle eager)) h
      cases e with
      | bvar i => exact nomatch h
      | app f a =>
        have hv0 := hv
        simp only [body_app] at h
        obtain ⟨u, hu, h⟩ := bind_ok h
        obtain ⟨wf, h1, h2, alt⟩ := hwc eager d f false u hu rfl
        have hstuck : (∃ sn i S xs, wf = Expr.mkAppN (.proj sn i S) xs ∧ whnfCore mode eager env d (.proj sn i S) true = .ok (.proj sn i S)) →
            Cheap mode eager env d (.app f a) v := by
          rintro ⟨sn, i, S, xs, rfl, hp⟩
          refine ⟨.app (Expr.mkAppN (.proj sn i S) xs) a, ?_, ?_, .inr ⟨sn, i, S, xs ++ [a], (mkAppN_snoc _ _ _).symm, hp⟩⟩
          · have := whnfCore_stuck_head hp (fun _ _ h => nomatch h) (proj_head sn i S) (xs ++ [a])
            rw [mkAppN_snoc] at this
            exact ((Up.of_ok h1).app a _).mp this
          · rw [whnfCore_unfold, body_app] at hv0 ⊢
            obtain ⟨u', hu', hr⟩ := bind_ok hv0
            have hu2 : whnfCore mode eager env d f false = .ok u := CheckM.ok_of_le ((hle eager).1 false d f) hu
            have hu3 : whnfCore mode eager env d f false = .ok u' := hu'
            rw [hu2] at hu3; cases hu3
            show (whnfCore mode eager env d _ false >>= _) = _
            rw [h2]
            exact hr
        rcases alt with rfl | hp
        case inr => exact hstuck hp
        have hup : ∀ {x w : Expr}, whnfCore mode eager env d x true = .ok w →
            appArm mode (pureFns mode eager env) env d ((pureFns mode eager env).whnfCore true d) wf a = whnfCore mode eager env d x true →
            whnfCore mode eager env d (.app f a) true = .ok w := fun hx hb => by
          rw [whnfCore_unfold, body_app]
          show (whnfCore mode eager env d f true >>= _) = _
          rw [h1]
          exact hb.trans hx
        rcases appArm_inv h with ⟨ty, b, rfl, hk⟩ | ⟨hl, ⟨e', hi, hk⟩ | ⟨hi, rfl⟩⟩
        · obtain ⟨w, g1, g2, g3⟩ := hwc eager d _ false v hk rfl
          exact ⟨w, hup g1 rfl, g2, g3⟩
        · obtain ⟨w, g1, g2, g3⟩ := hwc eager d _ false v hk rfl
          have hi' : iotaRec mode (pureFns mode eager env) env d (.app wf a) = .ok (some e') :=
            CheckM.ok_of_le (iotaRec.record_monotone _ mode id monotone_id env d (.app wf a) _ _ (hle eager)) hi
          exact ⟨w, hup g1 (appArm_iota hl hi'), g2, g3⟩
        · have hi' : iotaRec mode (pureFns mode eager env) env d (.app wf a) = .ok none :=
            CheckM.ok_of_le (iotaRec.record_monotone _ mode id monotone_id env d (.app wf a) _ _ (hle eager)) hi
          refine ⟨.app wf a, ?_, whnfCore_idem hv, .inl rfl⟩
          rw [whnfCore_unfold, body_app]
          show (whnfCore mode eager env d f true >>= _) = _
          rw [h1]
          exact appArm_stuck hl hi'
      | proj sn i pe =>
        simp only [whnfCoreBody_proj, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s, hs, h⟩ := bind_ok h
        obtain ⟨u, ⟨w1, h1, h2, -⟩, hmv⟩ := hwh eager d pe s hs
        cases hr : reduceProjCore mode env sn i w1 with
        | some m =>
          obtain ⟨g1, g2, g3⟩ := field_still (eager := eager) (d := d) hT hr
          rw [g1] at h2; cases h2
          have hsw := hmv g2 g3
          subst hsw
          rw [hr] at h
          obtain ⟨w, k1, k2, k3⟩ := hwc eager d m false v h rfl
          exact ⟨w, (Up.proj (c := true) (by simpa using h1) hr w).mp k1, k2, k3⟩
        | none =>
          have hp : whnfCore mode eager env d (.proj sn i pe) true = .ok (.proj sn i pe) := whnfCore_proj_none (by simpa using h1) hr
          exact ⟨_, hp, hv, .inr ⟨sn, i, pe, [], rfl, hp⟩⟩
      | letE t x b =>
        obtain ⟨w, g1, g2, g3⟩ := hwc eager d _ false v h rfl
        refine ⟨w, ?_, g2, g3⟩
        rw [whnfCore_unfold]; exact g1
      | _ => cases h; exact ⟨_, by rw [whnfCore_unfold]; rfl, by rw [whnfCore_unfold]; rfl, .inl rfl⟩)
    (fun wc io dq inf wh hwc _ _ _ _ hle eager d e s h => by
      unfold whnfBody at h
      generalize whnfLoopFuel = N at h
      cases N with
      | zero => exact nomatch h
      | succ n =>
        unfold whnfLoop whnfStep at h
        obtain ⟨v, hv, h⟩ := bind_ok h
        refine ⟨v, hwc eager d e false v hv rfl, fun hn hu => ?_⟩
        obtain ⟨o, ho, h⟩ := bind_ok h
        have ho' : reduceNat (pureFns mode eager env) env d v = .ok o :=
          CheckM.ok_of_le (reduceNat.record_monotone _ id monotone_id env d v _ _ (hle eager)) ho
        rw [hn] at ho'; cases ho'
        dsimp only at h
        rw [hu] at h
        cases h; rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) eager
  exact H.1 d e false v h rfl

end ConLecheX86.Link.Head
