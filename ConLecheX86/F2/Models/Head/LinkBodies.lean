module

public import ConLecheX86.F2.Models.Head.LinkCore
public import ConLecheX86.F2.Models.Head.UnfoldLink
public import ConLecheX86.F2.Models.HeadTyRawLink
public import ConLecheX86.F2.Models.Head.Bodies14
public import ConLecheX86.F2.Models.FusedLink
public import ConLecheX86.F2.Models.Head.MovedLink

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Model.WhnfCoreH
open ConLecheX86.Hand.Model.ProjLazy ConLecheX86.Hand.Link.ProjLazy

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {C : EnvV → Bool → KnotH → WmFns}

/-- The projection's step from the structure's normal form. -/
theorem stepW_proj_some {d i : Nat} {SN : Name} {PE V M : Expr} (hV : whnf .verified eager env d PE = .ok V) (hr : reduceProjCore .verified env SN i V = some M) :
    ConLeche.whnfCoreStepW .verified (pureFns .verified eager env) env false d (.proj SN i PE) = .ok (.cont M) := by
  rw [stepW_proj (c := false) hV hr]

/-- **The step**: con-leche's, a field in the full mode by `wm_proj`. -/
theorem whnfCoreStepW_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hF : ∀ d, FnsLink P env (wmPm C fe eager k d)) (hι : IotaOK P env fe eager k) (cheap : Bool) {s₀ : RState} {d : Nat} {h e : Handle} {E : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hh : s₀.store.decodeE h = some E.getAppFn) (hw : Expr.WScoped d E) :
    RunsA P env fe s₀ (Head.whnfCoreStepW C fe eager k d cheap h e)
      (StepAns d (ConLeche.whnfCoreStepW .verified (pureFns .verified eager env) env cheap d E)) := by
  unfold Head.whnfCoreStepW
  refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
  intro v hvr
  have hv := (Red.view_ok.mp hvr).1
  have hval : easyN v = true →
      RunsA P env fe s₀ (pure (WhnfStepH.done e))
        (StepAns d (ConLeche.whnfCoreStepW .verified (pureFns .verified eager env) env cheap d E)) := by
    intro heasy
    exact RunsA.pure' hs ⟨.done E, stepW_of_val (val_of_easy hv heasy he) d cheap, he, hw⟩
  cases v with
  | sort u => exact hval rfl
  | fvar idx ty => exact hval rfl
  | forallE t b => exact hval rfl
  | lam t b => exact hval rfl
  | const n us => exact hval rfl
  | natLit x => exact hval rfl
  | strLit x => exact hval rfl
  | bvar i => exact RunsA.throw'
  | app f a =>
    obtain ⟨F, A, rfl, hF, hA⟩ := decodeE_app_of_view hv he
    refine RunsA.bind_read (fun a s₁ h => by obtain ⟨_, _, _, h'⟩ := Red.isStuckHead_ok.mp h; exact h') ?_
    intro b hbr
    obtain ⟨vh, hvh, rfl, -⟩ := Red.isStuckHead_ok.mp hbr
    have hwH : Expr.WScoped d (Expr.app F A).getAppFn := Expr.WScoped.getAppFn hw
    split
    ·
      rename_i hsb
      have hst := isStuckHeadC_of_view hvh hsb hh
      refine RunsA.mono (whnfStuckH_runs hι hs he hh hst hw) ?_
      intro st r _ ⟨R, hR, hrel⟩
      refine ⟨R, ?_, hrel⟩
      rw [stepW_app (whnfCore_of_stuckHead hst d cheap)]
      exact hR
    · refine RunsA.bind (Red.appArgsArr_runs hs he) ?_
      intro args s₁ _ hs₁ hx₁ ⟨As, hAs, hAsL⟩
      refine RunsA.bind (triple_iff_run.mp
        (hk.whnfCore cheap s₁ d h _ hs₁ (decodeE_ext hx₁ hh) hwH)) ?_
      intro w s₂ _ hs₂ hx₂ ⟨V, hV, hwV, hop⟩
      have hwAs : ∀ x ∈ As.toList, Expr.WScoped d x := by
        rw [hAsL]; exact Expr.WScoped.getAppArgs hw
      refine RunsA.mono (whnfAppH_runs hι _ rfl (Nat.zero_le _) hs₂ hV hwV (hAs.ext hx₂) hwAs) ?_
      intro st r _ ⟨R, hR, hrel⟩
      refine ⟨R, ?_, hrel⟩
      rw [stepW_app hop, ← hAsL]
      simpa using hR
  | proj sn i pe =>
    obtain ⟨SN, PE, rfl, hSN, hPE⟩ := decodeE_proj_of_view hv he
    have hwPE : Expr.WScoped d PE := by simpa [Expr.WScoped] using hw
    have hcont : ∀ (s₁ : RState), KOKL P env fe s₁ → s₀.store.Ext s₁.store → ∀ (scr : RM Handle),
        RunsA P env fe s₁ scr (EAns d (if cheap then whnfCore .verified eager env d PE true
          else whnf .verified eager env d PE)) →
        RunsA P env fe s₁ (scr >>= fun c => reduceProjCoreH fe sn i c >>= fun o =>
            match o with
            | some m' => pure (WhnfStepH.cont m')
            | none => pure (WhnfStepH.done e))
          (StepAns d (ConLeche.whnfCoreStepW .verified (pureFns .verified eager env) env cheap d
            (.proj SN i PE))) := by
      intro s₁' hs₁' hx₀ scr hscr
      refine RunsA.bind hscr ?_
      intro c s₁ _ hs₁ hx₁ ⟨C, hC, hwC, hopC⟩
      refine RunsA.bind (reduceProjCoreH_runs henv hs₁ (decodeN_ext (hx₀.trans hx₁) hSN) hC hwC) ?_
      intro o s₂ _ hs₂ hx₂ ⟨O, hO, hrel⟩
      have hstep := stepW_proj hopC (Except.ok.inj hO)
      cases o with
      | some m' =>
        cases O with
        | none => exact absurd hrel id
        | some M =>
          exact RunsA.pure' hs₂ ⟨.cont M, by rw [hstep], hrel⟩
      | none =>
        cases O with
        | some _ => exact absurd hrel id
        | none =>
          exact RunsA.pure' hs₂ ⟨.done (.proj SN i PE), by rw [hstep],
            decodeE_ext (hx₀.trans (hx₁.trans hx₂)) he, hw⟩
    cases cheap
    ·
      refine RunsA.bind (Q := PjAns (wmPm C fe eager k d) env SN PE i) (wmProjH_link (hF d) hs hSN hPE hwPE) ?_
      intro o s₁ _ hs₁ hx₁ ⟨V, hV, hpl⟩
      cases o with
      | some f =>
        obtain ⟨M, hM, hr, hwM⟩ := hpl
        exact RunsA.pure' hs₁ ⟨.cont M, stepW_proj_some hV hr, hM, hwM⟩
      | none =>
        exact hcont s₁ hs₁ hx₁ _ (triple_iff_run.mp (hk.whnf s₁ d pe PE hs₁ (decodeE_ext hx₁ hPE) hwPE))
    ·
      refine RunsA.bind (Q := fun _ o => o = (none : Option Handle)) (RunsA.pure' hs rfl) ?_
      intro o s₁ _ hs₁ hx₁ ho
      subst ho
      exact hcont s₁ hs₁ hx₁ _
        (triple_iff_run.mp (hk.whnfCore true s₁ d pe PE hs₁ (decodeE_ext hx₁ hPE) hwPE))
  | letE t x b =>
    obtain ⟨T, V, B, rfl, hT, hV, hB⟩ := decodeE_letE_of_view hv he
    have hw' : Expr.WScoped d T ∧ Expr.WScoped d V ∧ Expr.WScoped d B := by
      simpa [Expr.WScoped] using hw
    refine RunsA.bind (RunsA.asks (Red.inst1_runs hs.asked hB hV)) ?_
    intro e' s₁ _ hs₁ _ hd'
    exact RunsA.pure' hs₁ ⟨.cont (B.instantiate1 V), rfl, hd',
      Expr.WScoped.instantiate1_gen hw'.2.1 0 hw'.2.2⟩

/-- A rank that no definition has: a chain of the machine is one question of `whnfCore`. -/
theorem chain_top {d j : Nat} {X W : Expr} (h : CoreChain .verified eager env true d (Above env (2 ^ 64 - 1)) j X W) : whnfCore .verified eager env d X true = .ok W := by
  cases h with
  | done h => exact h
  | next _ hP _ _ =>
    obtain ⟨K, us, cv, v, hint, xs, h1, h2, h3, h4, h5, h6⟩ := hP
    obtain ⟨r, h7, -⟩ := limWord_lt (lim := none) h6
    exact nomatch h7

/-- **What the head machine answers for the rest of a cheap question** is con-leche's `whnfCore`. -/
theorem coreAgainH_runs (hF : ∀ d, FnsLink P env (wmPm C fe eager k d)) {d : Nat} {s₀ : RState} {e : Handle} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    RunsA P env fe s₀ (coreAgainH C fe eager k d e) (fun st o => ∀ v, o = some v → SimE (fun d e => whnfCore .verified eager env d e true) d E st v) := by
  unfold coreAgainH
  refine RunsA.bind_read (fun a s₁ h => by rw [lbrM_at] at h; cases h; rfl) fun n hn => ?_
  rw [lbrM_at] at hn
  split
  · rename_i h0
    have h0 : s₀.store.lbr e = 0 := by cases hn; exact h0
    have hg := (gd0_of_lbr hs.wf he hw h0).1
    have ha : s₀.store.decodeList [e] = some [E] := by
      unfold Store.decodeList
      rw [List.mapM_cons, he]; rfl
    have hr := (wmCoreH_link (w := wmPt C fe eager k d) ((hF d).ranked (2 ^ 64 - 1)) hs rfl (Q := Above env (2 ^ 64 - 1)) (fun _ h => h) (args := [e]) (i := 1) (T := E) (T' := E)
      (As := [E]) he (.inl ⟨rfl, rfl⟩) ha (Nat.le_refl 1) (hg.mono (Nat.zero_le 1)) (fun a ha => by rw [List.mem_singleton.mp ha]; exact hg)
      (fun a ha => by rw [List.mem_singleton.mp ha]; exact h0)).mono
      (Q' := fun st o => ∀ v, o = some v → SimE (fun d e => whnfCore .verified eager env d e true) d E st v) fun st o _ h v hv => by
        obtain ⟨j, W, -, g2, g3, g4⟩ := h v hv
        have h1 := chain_top g2
        have h2 : Expr.mkAppN (E.instantiateList (List.take 1 [E]).reverse) (List.drop 1 [E]) = E := hg.closed _
        rw [h2] at h1
        exact ⟨W, g3, g4, h1⟩
    exact hr
  · exact RunsA.pure' hs fun _ h => nomatch h

/-- **The loop**: con-leche's `whnfCore`; every key it stored is backed. -/
theorem whnfCoreLoopW_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hF : ∀ d, FnsLink P env (wmPm C fe eager k d)) (hι : IotaOK P env fe eager k) (cheap : Bool) (d : Nat) :
    ∀ (n r : Nat) (s₀ : RState) (pend : List Handle) (e : Handle) (E : Expr),
      KOKL P env fe s₀ → s₀.store.decodeE e = some E → Expr.WScoped d E →
      PendH eager env cheap d s₀.store pend E →
      RunsA P env fe s₀ (whnfCoreLoopW C fe eager k d cheap n r pend e)
        (SimE (fun d e => whnfCore .verified eager env d e cheap) d E) := by
  intro n
  induction n with
  | zero =>
    intro r s₀ pend e E _ _ _ _
    unfold whnfCoreLoopW
    exact RunsA.throw'
  | succ n ih =>
    intro rl s₀ pend e E hs he hw hp
    unfold whnfCoreLoopW
    refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
    intro v hvr
    have hv := (Red.view_ok.mp hvr).1
    split
    ·
      rename_i heasy
      have hval := val_of_easy hv heasy he
      have hE := whnfCore_of_val (eager := eager) (env := env) hval d cheap
      refine RunsA.bind (storeChainFH_runs henv hs he hp hE) ?_
      intro _ s₁ _ hs₁ hx₁ _
      refine RunsA.pure' hs₁ ?_
      exact ⟨E, decodeE_ext hx₁ he, hw, hE⟩
    · refine RunsA.bind_read (fun a s₁ h => (Red.appFn_ok.mp h).2) ?_
      intro h hhr
      have hh := appFnS_decode he (Red.appFn_ok.mp hhr).1
      refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
      intro hv' _
      refine RunsA.bind_read (fun a s₁ h => (lookup_run h).1) ?_
      intro o hor
      have hlk := (lookup_run hor).2
      cases o with
      | some r =>
        obtain ⟨hcf, hl⟩ := hlk r rfl
        subst hcf
        obtain ⟨a, b, ha, hb, hop⟩ : UEntryOKV env ((Slot.whnfCore).op eager env) s₀.store e r := by
          rcases hl with hl | hT
          · obtain ⟨a, b, ha, hb, -, hop⟩ := (hs.memos eager).slotAt .whnfCore e r hl
            exact ⟨a, b, ha, hb, hop⟩
          · exact hs.lok.getL rfl hT
        rw [he] at ha; cases ha
        have hrun : whnfCore .verified eager env d E false = .ok b := hop d hw.to_wscopedB
        refine RunsA.bind (storeChainFH_runs henv hs hb hp hrun) ?_
        intro _ s₁ _ hs₁ hx₁ _
        refine RunsA.pure' hs₁ ?_
        exact ⟨b, decodeE_ext hx₁ hb, whnfCore_WScoped henv hrun hw, hrun⟩
      | none =>
        refine RunsA.bind (whnfCoreStepW_runs henv hk hF hι cheap hs he hh hw) ?_
        intro st s₁ _ hs₁ hx₁ ⟨R, hR, hrel⟩
        have he₁ := decodeE_ext hx₁ he
        cases st with
        | done r =>
          cases R with
          | cont _ => exact absurd hrel id
          | done x =>
            obtain ⟨hr, hwx⟩ := hrel
            have hE : whnfCore .verified eager env d E cheap = .ok x := whnfCore_of_stepW_done hR
            refine RunsA.bind (storeChainFH_runs henv hs₁ hr
              ((hp.ext hx₁).pushKey _ he₁ hw) hE) ?_
            intro _ s₂ _ hs₂ hx₂ _
            refine RunsA.pure' hs₂ ?_
            exact ⟨x, decodeE_ext hx₂ hr, hwx, hE⟩
        | cont e' =>
          cases R with
          | done _ => exact absurd hrel id
          | cont x =>
            obtain ⟨hr, hwx⟩ := hrel
            have go : ∀ {s₂ : RState}, KOKL P env fe s₂ → s₁.store.Ext s₂.store → ∀ (rl : Nat) (b : Bool), RunsA P env fe s₂ (whnfCoreLoopW C fe eager k d cheap n rl (pushKey b e pend) e')
                (SimE (fun d e => whnfCore .verified eager env d e cheap) d E) := fun {s₂} hs₂ hx₂ rl b =>
              RunsA.mono (ih rl s₂ _ e' x hs₂ (decodeE_ext hx₂ hr) hwx (((hp.ext (hx₁.trans hx₂)).pushKey _ (decodeE_ext hx₂ he₁) hw).cont hR)) fun st' r' _ ⟨v', hv', hwv', hop'⟩ =>
                ⟨v', hv', hwv', whnfCore_of_stepW_cont hR hop'⟩
            dsimp only
            split
            · rename_i hck
              obtain rfl : cheap = true := (Bool.and_eq_true_iff.mp hck).1
              split
              · refine RunsA.bind (coreAgainH_runs hF hs₁ hr hwx) fun o s₂ _ hs₂ hx₂ ho => ?_
                cases o with
                | some a =>
                  obtain ⟨W, h1, h2, h3⟩ := ho a rfl
                  exact RunsA.pure' hs₂ ⟨W, h1, h2, whnfCore_of_stepW_cont hR h3⟩
                | none => exact go hs₂ hx₂ _ _
              · exact go hs₁ (Store.Ext.refl _) _ _
            · exact go hs₁ (Store.Ext.refl _) _ _

/-- **`whnfCore`'s body** is con-leche's `whnfCore`. -/
theorem whnfCoreBodyW_spec (henv : EnvWF env) (hk : KnotSpec P env fe eager k) (hF : ∀ d, FnsLink P env (wmPm C fe eager k d)) (c : Bool) :
    BodySpec P env fe (whnfCoreBodyW C fe eager k c) (fun d e => whnfCore .verified eager env d e c) :=
  bodySpec_of_runsA fun s₀ d i e hs hd hw => by
    unfold whnfCoreBodyW
    exact RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) fun v _ => whnfCoreLoopW_runs henv hk hF (iotaOK_of_sim henv hk) c d _ _ s₀ [] i e hs hd hw PendH.nil

/-- **`whnf`'s body** is con-leche's `whnf`, and what it answers is counted. -/
theorem whnfBodyW_spec (henv : EnvWF env) (hk : KnotSpec P env fe eager k) (hF : ∀ d, FnsLink P env (wmPm C fe eager k d)) :
    BodySpecS P env fe eager .whnf (whnfBodyW C fe eager k) := by
  refine fun s₀ d i e hs hd hw => triple_iff_run.mpr ?_
  have loop : Runs P env fe s₀ (whnfLoopFH k fe d ConLecheX86.Link.RoundBudget.ownRounds i) (fun st r => SimE (whnf .verified eager env) d e st r ∧ SlotCount P env eager st .whnf e) :=
    triple_iff_run.mp (whnfBodyFH_spec henv eager k hk s₀ d i e hs hd hw)
  unfold whnfBodyW
  refine Runs.bind_read (fun a s₁ h => by rw [lbrM_at] at h; cases h; rfl) fun n hn => runs_ite (fun h0 => ?_) fun _ => loop
  have h0 : s₀.store.lbr i = 0 := by rw [lbrM_at] at hn; cases hn; exact h0
  refine Runs.bind (wmRunG_link (SN := .anonymous) (hF d) hs area_zero_wf hd hw h0 fun h => nomatch h) fun o s₁ _ hs₁ hx₁ ho => ?_
  cases o with
  | none => exact triple_iff_run.mp (whnfBodyFH_spec henv eager k hk s₁ d i e hs₁ (decodeE_ext hx₁ hd) hw)
  | some r =>
    obtain ⟨v, f⟩ := r
    have h := ho v f rfl
    cases f with
    | true => exact absurd (show false = true from h.1) (by decide)
    | false => exact Runs.pure' hs₁ h

/-- **The bodies with the head machine are con-leche's**, where those before are and the comparison's is. -/
theorem headBodies_ok {F : RawFns} {dq : Bool → KnotH → Nat → Handle → Handle → RM Bool} (henv : EnvWF env) (hB : BodiesOK P env fe (m3BodiesU5 fe))
    (hR : RawOK P env fe F)
    (hF : ∀ eager k, KnotSpec P env fe eager k → ∀ d, FnsLink P env (wmPm C fe eager k d))
    (hdq : ∀ eager k, KnotSpec P env fe eager k → BodySpecV P env fe (dq eager k) (isDefEqCore .verified eager env)) : BodiesOK P env fe (headBodies C fe F dq) where
  whnfCore := fun _ _ hk c => whnfCoreBodyW_spec henv hk (hF _ _ hk) c
  whnf := fun _ _ hk => whnfBodyW_spec henv hk (hF _ _ hk)
  infer := inferBodyRH_link hR henv
  inferIO := hB.inferIO
  defeq := fun eager k hk => Moved.movedBody_spec henv (hdq eager k hk)
  inferW := hB.inferW

end ConLecheX86.Link.Head
