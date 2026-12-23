module

public import ConLecheX86.F2.Models.LetNest
public import ConLecheX86.F2.Models.LamWantedLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH} {eager : Bool}

/-- The two checks of a let, as con-leche makes them, and the rest: what the runs of the nest and of the single let share. -/
theorem letChecks_runs (hk : RecSpec P env fe k (pureFns .verified eager env)) {d : Nat} {tyo : H} {TY V B : Expr} {s₀ : RState}
    (hs : KOKL P env fe s₀) (hty : s₀.store.decodeE tyo = some TY) (hwTY : Expr.WScoped d TY) (hwV : Expr.WScoped d V)
    {value : RM H} (hval : ∀ s, KOKL P env fe s → s₀.store.Ext s.store → Runs P env fe s value (fun st vo => st.decodeE vo = some V))
    {rest : H → RM H}
    (hrest : ∀ s vo, KOKL P env fe s → s₀.store.Ext s.store → s.store.decodeE vo = some V →
      Runs P env fe s (rest vo) (fun st res => ∃ T, st.decodeE res = some T ∧ Expr.WScoped d T ∧
        inferTypeCore .verified eager env d (B.instantiate1 V) = .ok T)) :
    Runs P env fe s₀ (do
        let tty ← k.infer d tyo
        let _ ← ensureSortH k d tty
        let vo ← value
        let tv ← k.infer d vo
        unless ← k.defeq d tv tyo do
          failE (.invalid "let value type mismatch")
        rest vo)
      (fun st res => ∃ T, st.decodeE res = some T ∧ Expr.WScoped d T ∧
        inferTypeCore .verified eager env d (.letE TY V B) = .ok T) := by
  refine Runs.bind (hk.infer s₀ d tyo TY hs hty hwTY) (fun tty s₁ _ hs₁ hx₁ hT => ?_)
  obtain ⟨TTY, hTTY, hwT, hopT⟩ := hT
  refine Runs.bind (ensureSortH_runs hk hs₁ hTTY hwT) (fun u s₂ _ hs₂ hx₂ hu => ?_)
  obtain ⟨U, -, hopU⟩ := hu
  have hx₀₂ := hx₁.trans hx₂
  refine Runs.bind (hval s₂ hs₂ hx₀₂) (fun vo s₃ _ hs₃ hx₃ hvo => ?_)
  have hx₀₃ := hx₀₂.trans hx₃
  refine Runs.bind (hk.infer s₃ d vo V hs₃ hvo hwV) (fun tv s₄ _ hs₄ hx₄ hTV => ?_)
  obtain ⟨TV, hTV, hwTV, hopTV⟩ := hTV
  have hx₀₄ := hx₀₃.trans hx₄
  refine Runs.bind (hk.defeq s₄ d tv tyo TV TY hs₄ hTV (decodeE_ext hx₀₄ hty) hwTV hwTY) (fun c s₅ _ hs₅ hx₅ hc => ?_)
  refine Runs.unless_jp (fun hct => ?_)
  have hx₀₅ := hx₀₄.trans hx₅
  refine (hrest s₅ vo hs₅ hx₀₅ (decodeE_ext (hx₄.trans hx₅) hvo)).mono (fun st res _ hres => ?_)
  obtain ⟨T, hd, hw, hop⟩ := hres
  have hc' : (pureFns .verified eager env).defeq d TV TY = .ok true := by
    have : SimV (pureFns .verified eager env).defeq d TV TY c := hc
    rw [SimV] at this; rw [this, hct]
  exact ⟨T, hd, hw, by rw [inferTypeCore_unfold]; exact inferBody_letE hopT hopU hopTV hc' hop⟩

/-- The end of the nest. -/
theorem inferLetsLeafH_runs (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env)) {d : Nat} {t : H}
    {vs : Array H} {s₀ : RState} {T : Expr} {VS : List Expr} (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE t = some T)
    (hvs : vs.toList.map s₀.store.decodeE = VS.map some) (hw : Expr.WScoped d (T.instantiateList VS.reverse)) :
    Runs P env fe s₀ (inferLetsLeafH k d t vs)
      (fun st res => ∃ R, st.decodeE res = some R ∧ Expr.WScoped d R ∧
        inferTypeCore .verified eager env d (T.instantiateList VS.reverse) = .ok R) := by
  unfold inferLetsLeafH
  refine Runs.bind (hI.instListRevH hs ht hvs) (fun ob s₁ _ hs₁ _ hob => ?_)
  exact hk.infer s₁ d ob _ hs₁ hob hw

/-- **The nest from any of its lets on.** -/
theorem inferLetsH_loop (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env)) {d : Nat} :
    ∀ (fuel : Nat) {t : H} {vs : Array H} {s₀ : RState} {T : Expr} {VS : List Expr}, KOKL P env fe s₀ →
      s₀.store.decodeE t = some T → vs.toList.map s₀.store.decodeE = VS.map some →
      Expr.WScoped d (T.instantiateList VS.reverse) →
      Runs P env fe s₀ (inferLetsH k d fuel t vs)
        (fun st res => ∃ R, st.decodeE res = some R ∧ Expr.WScoped d R ∧
          inferTypeCore .verified eager env d (T.instantiateList VS.reverse) = .ok R) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t vs s₀ T VS hs ht hvs hw
    rw [inferLetsH]
    exact inferLetsLeafH_runs hI hk hs ht hvs hw
  | succ fuel ih =>
    intro t vs s₀ T VS hs ht hvs hw
    rw [inferLetsH]
    refine Runs.viewE_bind (fun vt hvt => ?_)
    cases vt with
    | letE ty v b =>
      have hd := decodeE_of_view hs.wf hvt
      simp only at hd
      rw [ht] at hd
      obtain ⟨TY, V, B, hTY, hV, hB, rfl⟩ := opt3_eq_some.mp hd.symm
      have hl : (Expr.letE TY V B).instantiateList VS.reverse
          = Expr.letE (TY.instantiateList VS.reverse) (V.instantiateList VS.reverse) (B.instantiateList VS.reverse 1) := by
        rw [Expr.instantiateList]
      rw [hl] at hw ⊢
      rw [Expr.WScoped] at hw
      obtain ⟨hwTY, hwV, hwB⟩ := hw
      refine Runs.bind (hI.instListRevH hs hTY hvs) (fun tyo s₁ _ hs₁ hx₁ htyo => ?_)
      refine letChecks_runs hk hs₁ htyo hwTY hwV
        (fun s hs' hx => hI.instListRevH hs' (decodeE_ext (hx₁.trans hx) hV) (map_decodeE_ext (hx₁.trans hx) hvs))
        (rest := fun vo => inferLetsH k d fuel b (vs.push vo)) (fun s vo hs' hx hvo => ?_)
      have hx0 := hx₁.trans hx
      have hrev : (VS ++ [V.instantiateList VS.reverse]).reverse = V.instantiateList VS.reverse :: VS.reverse := by simp
      have := ih (t := b) (vs := vs.push vo) (T := B) (VS := VS ++ [V.instantiateList VS.reverse]) hs' (decodeE_ext hx0 hB)
        (by rw [Array.toList_push, List.map_append, List.map_append, map_decodeE_ext hx0 hvs]; simp [hvo])
        (by rw [hrev, Expr.instantiateList_cons]; exact Expr.WScoped.instantiate1_gen hwV 0 hwB)
      rw [hrev, Expr.instantiateList_cons] at this
      exact this
    | _ => exact inferLetsLeafH_runs hI hk hs ht hvs hw

/-- **`infer_body` at a let, against con-leche's inference of the let.** -/
theorem inferLetH_runs (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env)) {d : Nat} {ty v b : H}
    {TY V B : Expr} {s₀ : RState} (hs : KOKL P env fe s₀) (hTY : s₀.store.decodeE ty = some TY) (hV : s₀.store.decodeE v = some V)
    (hB : s₀.store.decodeE b = some B) (hw : Expr.WScoped d (.letE TY V B)) :
    Runs P env fe s₀ (inferLetH k d ty v b)
      (fun st res => ∃ R, st.decodeE res = some R ∧ Expr.WScoped d R ∧
        inferTypeCore .verified eager env d (.letE TY V B) = .ok R) := by
  rw [Expr.WScoped] at hw
  obtain ⟨hwTY, hwV, hwB⟩ := hw
  have hwB' : Expr.WScoped d (B.instantiate1 V) := Expr.WScoped.instantiate1_gen hwV 0 hwB
  unfold inferLetH
  have h := letChecks_runs (V := V) (B := B) hk hs hTY hwTY hwV (value := pure v)
    (fun s hs' hx => Runs.pure' hs' (decodeE_ext hx hV))
    (rest := fun v' => do
      match ← viewE b with
      | .letE _ _ _ => inferLetsH k d ConLeche.Cached.peelFuel b #[v']
      | _ => do
        let ob ← inst1H b v'
        k.infer d ob)
    (fun s vo hs' hx hvo => by
      refine Runs.viewE_bind (fun vb hvb => ?_)
      have hB' := decodeE_ext hx hB
      have one : Runs P env fe s (do let ob ← inst1H b vo; k.infer d ob)
          (fun st res => ∃ T, st.decodeE res = some T ∧ Expr.WScoped d T ∧
            inferTypeCore .verified eager env d (B.instantiate1 V) = .ok T) := by
        refine Runs.bind (hI.inst1H hs' hB' hvo) (fun ob s₅ _ hs₅ _ hob => ?_)
        exact hk.infer s₅ d ob _ hs₅ hob hwB'
      cases vb with
      | letE _ _ _ =>
        have := inferLetsH_loop hI hk (d := d) ConLeche.Cached.peelFuel (t := b) (vs := #[vo]) (T := B) (VS := [V]) hs' hB'
          (by simp [hvo]) (by rw [List.reverse_singleton, instList_single]; exact hwB')
        rw [List.reverse_singleton, instList_single] at this
        exact this
      | _ => exact one)
  simp only [pure_bind] at h
  exact h

end ConLecheX86.Link
