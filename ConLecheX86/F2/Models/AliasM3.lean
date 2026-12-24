-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.F2.Models.AliasMk
public import ConLecheX86.M3c.Link.Whnf
public import ConLecheX86.M3c.DefeqRead

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model

/-- M3b's `mkE` through the alias. -/
@[inline] def mkEMk (v : NodeE) : RM H := liftW (·.internEMk v)

end ConLecheX86.Model

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

/-- `mkNatLitH` through the alias. -/
@[inline] def mkNatLitHMk (n : Nat) : RM H := mkEMk (.natLit n)

def natModZero : NatBinOp → Nat → Bool
  | .mod, 0 => true
  | _, _ => false

/-- `reduceNatH` with the literal makers through the alias: `Nat.succ` of a literal, or one of the fourteen binary
operations on two literals; the FIRST argument's whnf first, the second only behind a literal; the size
refusals before and after computing, as CoreC. -/
def reduceNatHMk (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM (Option H) := do
  match ← viewE e with
  | .app f₁ b =>
    match ← viewE f₁ with
    | .const c us =>
      if !(← levelsNilQH us) then pure none else
      if wkIs fe c .natSuccName then
        if ← natLitV fe then do
          let w ← k.whnf depth b
          match ← rawNatLitH? fe w with
          | some n => do
            let maxNatSize ← maxNatSizeH
            if natSizeBytes (n + 1) > maxNatSize then failE natNumeralTooBig
            let r ← mkNatLitHMk (n + 1)
            pure (some r)
          | none => pure none
        else pure none
      else reduceByteH k fe depth e
    | .app f₂ a =>
      match ← viewE f₂ with
      | .const c us =>
        if !(← levelsNilQH us) then pure none else
        match natBinOpOfH? fe c with
        | some op => do
          let w₁ ← k.whnf depth a
          match ← rawNatLitH? fe w₁ with
          | some n₁ => do
            let w₂ ← k.whnf depth b
            match ← rawNatLitH? fe w₂ with
            | some n₂ => do
              let maxNatSize ← maxNatSizeH
              match natOpRefusal maxNatSize op n₁ n₂ with
              | some err => failE err
              | none =>
                match natBinOpValue op n₁ n₂ with
                | .inl x =>
                  if natResultRefused maxNatSize op (.lit (.natVal x)) then
                    failE natNumeralTooBig
                  let r ← (if natModZero op n₂ then mkNatLitH x else mkNatLitHMk x)
                  pure (some r)
                | .inr t =>
                  let r ← mkConstWk fe (if t then .boolTrueName else .boolFalseName) (← lsNil)
                  pure (some r)
            | none => pure none
          | none => pure none
        | none => reduceByteH k fe depth e
      | _ => pure none
    | _ => pure none
  | _ => pure none

/-- `natPredH?` with the predecessor literal through the alias. -/
def natPredH?Mk (fe : EnvV) (e : H) : RM (Option H) := do
  match ← viewE e with
  | .natLit (n + 1) => do
    let r ← mkNatLitHMk n
    pure (some r)
  | .app f x =>
    match ← viewE f with
    | .const c us =>
      if ← levelsNilQH us then
        if wkIs fe c .natSuccName then pure (some x) else pure none
      else pure none
    | _ => pure none
  | _ => pure none

end ConLecheX86.Model.M3c

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

namespace WhnfL

/-- `WhnfL.mkNatLit_runs` at the alias. -/
theorem mkNatLitMk_runs (n : Nat) (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (mkNatLitHMk n) (fun st h => st.decodeE h = some (.lit (.natVal n))) := by
  intro r s' hr
  unfold mkNatLitHMk mkEMk at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hX, hd⟩ := mkNatLitMk_spec hs.wf hi
  exact ⟨hs.grow (internMk_spec (v := .e (.natLit n)) hs.wf trivial hi).1
    (Kept.internMk_grows (v := .e (.natLit n)) hs.wf trivial hi), hX, hd⟩

/-- The binary operation's literal: the plain form or the alias, by the text's `x % 0` case (new, two cases). -/
theorem mkNatLitSel_runs (c : Bool) (n : Nat) (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (if c then mkNatLitH n else mkNatLitHMk n)
      (fun st h => st.decodeE h = some (.lit (.natVal n))) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact mkNatLitMk_runs n hs
  · simp only [↓reduceIte]; exact mkNatLit_runs n hs

end WhnfL

open WhnfL

/-- `reduceNatH_spec` at the alias. -/
theorem reduceNatHMk_spec (hk : KnotSpec P env fe eager k) {d : Nat} {e : H} {E : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    Step P env fe s₀ (reduceNatHMk k fe d e) (fun o st =>
      ∃ o', reduceNat (R eager env) env d E = .ok o' ∧ OptSim d st o o') := by
  apply step_of_runs
  have hwf := hs.wf
  obtain ⟨v, hv⟩ := view_some he
  unfold reduceNatHMk
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i f₁ b
    obtain ⟨F, B, rfl, hF, hB⟩ := view_app hwf hv he
    obtain ⟨v₂, hv₂⟩ := view_some hF
    refine bind_det (viewE_ok.mpr ⟨hv₂, rfl⟩) ?_
    split
    · rename_i c us
      obtain ⟨C, US, rfl, hC, hUS⟩ := view_const hwf hv₂ hF
      refine bind_det (levelsNil_run us s₀) ?_
      rw [levelsNil_iff hUS]
      cases US with
      | cons u us' =>
        exact Runs.pure' hs ⟨none, rn_const_lv _ _, rfl⟩
      | nil =>
        have hwB : Expr.WScoped d B := (ws_app hw).2
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [wkIs, nameIs_iff hwf hs.view.wk hC]
        by_cases hsucc : C = natSuccName
        case neg =>
          rw [ite_eq_right (by simpa [WkN.name] using hsucc)]
          exact runs_of_step (reduceByteH_spec hk hs he hw
            (fun B' h => absurd (Expr.const.inj (Expr.app.inj h).1).1 hsucc) (fun op A' B' h => by cases h))
        rw [ite_eq_left (by simpa [WkN.name] using hsucc)]
        refine bind_det (natLitV_run s₀) ?_
        rw [natLitH_eq hwf hs.view.wk hs.view]
        by_cases hcond : C = natSuccName ∧ natLitStored env = true
        · rw [ite_eq_left hcond.2]
          refine Runs.bind (hk.whnf_runs hs hB hwB) fun w s₁ _ hs₁ hx₁ ⟨W, hW, hwW, hwhnf⟩ => ?_
          refine Runs.bind (runs_of_step (rawNatLitH?_spec hs₁ hW)) fun o s₂ _ hs₂ hx₂ ho => ?_
          have hwhnf' : (R eager env).whnf d B = .ok W := hwhnf
          cases o with
          | none =>
            refine Runs.pure' hs₂ ⟨none, ?_, rfl⟩
            rw [rn_succ, ite_eq_left hcond, hwhnf']
            simp only [bind, Except.bind]
            rw [← rawNatLitC_eq, ← ho]; rfl
          | some n =>
            refine bind_det (maxNat_run s₂) ?_
            split
            · exact failE_bind
            · refine Runs.bind (mkNatLitMk_runs (n + 1) hs₂) fun r s₃ _ hs₃ hx₃ hr => ?_
              refine Runs.pure' hs₃ ⟨some (.lit (.natVal (n + 1))), ?_, ⟨_, hr, rfl, ws_lit⟩⟩
              rw [rn_succ, ite_eq_left hcond, hwhnf']
              simp only [bind, Except.bind]
              rw [← rawNatLitC_eq, ← ho]; rfl
        · rw [ite_eq_right (fun h => hcond ⟨hsucc, h⟩)]
          exact Runs.pure' hs ⟨none, by
            rw [rn_succ, ite_eq_right hcond, ite_eq_right (by rw [hsucc]; decide)]; rfl, rfl⟩
    · rename_i f₂ a
      obtain ⟨F₂, A, rfl, hF₂, hA⟩ := view_app hwf hv₂ hF
      obtain ⟨v₃, hv₃⟩ := view_some hF₂
      refine bind_det (viewE_ok.mpr ⟨hv₃, rfl⟩) ?_
      split
      · rename_i c us
        obtain ⟨C, US, rfl, hC, hUS⟩ := view_const hwf hv₃ hF₂
        refine bind_det (levelsNil_run us s₀) ?_
        rw [levelsNil_iff hUS]
        cases US with
        | cons u us' =>
          exact Runs.pure' hs ⟨none, rn_app2_lv _ _, rfl⟩
        | nil =>
          have hwA : Expr.WScoped d A := (ws_app (ws_app hw).1).2
          have hwB : Expr.WScoped d B := (ws_app hw).2
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [natBinOpOfH_eq hs.toKOK hC]
          split
          · rename_i op hop
            have hCop := ofName_some hop
            subst hCop
            refine Runs.bind (hk.whnf_runs hs hA hwA) fun w₁ s₁ _ hs₁ hx₁ ⟨W₁, hW₁, hwW₁, hwhnf₁⟩ => ?_
            refine Runs.bind (runs_of_step (rawNatLitH?_spec hs₁ hW₁)) fun o₁ s₂ _ hs₂ hx₂ ho₁ => ?_
            have hwhnf₁' : (R eager env).whnf d A = .ok W₁ := hwhnf₁
            cases o₁ with
            | none =>
              refine Runs.pure' hs₂ ⟨none, ?_, rfl⟩
              rw [rn_bin, ite_eq_left (name_disj op), hwhnf₁']
              simp only [bind, Except.bind]
              rw [← rawNatLitC_eq, ← ho₁]; rfl
            | some n₁ =>
              have hB₂ := decodeE_ext (hx₁.trans hx₂) hB
              refine Runs.bind (hk.whnf_runs hs₂ hB₂ hwB) fun w₂ s₃ _ hs₃ hx₃ ⟨W₂, hW₂, hwW₂, hwhnf₂⟩ => ?_
              refine Runs.bind (runs_of_step (rawNatLitH?_spec hs₃ hW₂)) fun o₂ s₄ _ hs₄ hx₄ ho₂ => ?_
              have hwhnf₂' : (R eager env).whnf d B = .ok W₂ := hwhnf₂
              cases o₂ with
              | none =>
                refine Runs.pure' hs₄ ⟨none, ?_, rfl⟩
                rw [rn_bin, ite_eq_left (name_disj op), hwhnf₁']
                simp only [bind, Except.bind]
                rw [← rawNatLitC_eq, ← ho₁]
                simp only
                rw [hwhnf₂']
                simp only
                rw [← rawNatLitC_eq, ← ho₂]; rfl
              | some n₂ =>
                have hpure : reduceNat (R eager env) env d (.app (.app (.const op.name []) A) B) =
                    .ok (some (op.result n₁ n₂)) := by
                  rw [rn_bin, ite_eq_left (name_disj op), hwhnf₁']
                  simp only [bind, Except.bind]
                  rw [← rawNatLitC_eq, ← ho₁]
                  simp only
                  rw [hwhnf₂']
                  simp only
                  rw [← rawNatLitC_eq, ← ho₂]
                  simp only [natOpResult_name]; rfl
                refine bind_det (maxNat_run s₄) ?_
                split
                · exact Runs.failE'
                · split
                  · rename_i x hx
                    split
                    · exact failE_bind
                    · refine Runs.bind (mkNatLitSel_runs _ x hs₄) fun r s₅ _ hs₅ hx₅ hr => ?_
                      refine Runs.pure' hs₅ ⟨_, hpure, ⟨_, hr, by rw [nbv_inl hx], ws_lit⟩⟩
                  · rename_i t ht
                    refine Runs.bind (lsNil_runs hs₄) fun l s₅ _ hs₅ hx₅ hl => ?_
                    have hn := hs₅.view.wk (if t then .boolTrueName else .boolFalseName)
                    refine Runs.bind (mkConst_runs hs₅ hn hl) fun r s₆ _ hs₆ hx₆ hr => ?_
                    refine Runs.pure' hs₆ ⟨_, hpure, ⟨_, hr, ?_, ws_const⟩⟩
                    rw [nbv_inr ht]; cases t <;> rfl
          · rename_i hop
            exact runs_of_step (reduceByteH_spec hk hs he hw (fun B' h => by cases h)
              (fun op A' B' h => absurd (Expr.const.inj (Expr.app.inj (Expr.app.inj h).1).1).1 (ofName_none hop op)))
      · rename_i hnc
        exact Runs.pure' hs ⟨none, rn_app2_other _ _ (view_not_const hv₃ hF₂ hnc), rfl⟩
    · rename_i hnc hna
      exact Runs.pure' hs ⟨none, rn_app_other _ _ (view_not_app hv₂ hF hna) (view_not_const hv₂ hF hnc), rfl⟩
  · rename_i hna
    exact Runs.pure' hs ⟨none, rn_not_app _ _ (view_not_app hv he hna), rfl⟩

/-- `rd_mkNatLit` at the alias. -/
theorem rd_mkNatLitMk {n : Nat} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (mkNatLitHMk n) (fun st r => st.decodeE r = some (.lit (.natVal n))) :=
  mkNatLitMk_runs n hs

/-- `natPredH?_spec` at the alias. -/
theorem natPredH?Mk_spec {d : Nat} {e : H} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    Step P env fe s₀ (natPredH?Mk fe e) (fun o st => OptSim d st o E.natPred?) := by
  apply step_of_runs; unfold natPredH?Mk
  cases E with
  | lit l =>
    cases l with
    | natVal n =>
      rd_inv he hX
      refine rd_bind_view hX ?_
      cases n with
      | zero => exact Runs.pure' hs rfl
      | succ m =>
        refine Runs.bind (rd_mkNatLitMk hs) fun r s₁ _ hs₁ _ hr => ?_
        exact Runs.pure' hs₁ ⟨_, hr, rfl, by simp [Expr.WScoped]⟩
    | strVal _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)
    | byteArrayVal _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)
  | app F A =>
    obtain ⟨f, x, hX, -, -, hF, hA⟩ := decodeE_app_inv he
    refine rd_bind_view hX ?_
    obtain ⟨Y, hY⟩ := rd_view_some hF
    refine rd_bind_view hY ?_
    have sF := rd_shape hY hF
    cases Y with
    | const c us =>
      obtain ⟨N, US, hN, hUS, rfl⟩ := sF
      refine Runs.bind_read (fun _ _ h => (rd_levelsNilQH_ok.mp h).2) fun b hb => ?_
      obtain ⟨rfl, -⟩ := rd_levelsNilQH_ok.mp hb
      rw [rd_levelsNil hUS]
      have hz : wkIs fe c .natSuccName = (N == natSuccName) := nameIs_iff hs.wf hs.view.wk hN _
      cases US with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, hz]
        cases hc : (N == natSuccName) with
        | true =>
          have hNe : N = natSuccName := beq_iff_eq.mp hc
          simp only [↓reduceIte]
          have hwA : Expr.WScoped d A := by simp only [Expr.WScoped] at hw; exact hw.2
          exact Runs.pure' hs ⟨A, hA, by simp [Expr.natPred?, hNe], hwA⟩
        | false =>
          have hNe : N ≠ natSuccName := fun h' => by simp [h'] at hc
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Runs.pure' hs (by simp [OptSim, Expr.natPred?, hNe])
      | cons u us' => exact Runs.pure' hs rfl
    | _ => simp only at sF; rd_dest sF; exact Runs.pure' hs rfl
  | _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)

end ConLecheX86.Link.M3c
