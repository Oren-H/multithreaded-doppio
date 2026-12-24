module

public import ConLecheX86.F2.Models.Head.LazyH
public import ConLecheX86.F2.Models.Head.FieldLink
public import ConLecheX86.F2.Models.DefeqGLink

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model.M3c

variable {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat}

/-- **What the limit asks of an answer that is unfolded again.** -/
def FromLimit (env : Env) (lim : Option Nat) (x : Expr) : Prop :=
  ∃ r K us cv v hint xs, lim = some r ∧ x = Expr.mkAppN (.const K us) xs ∧ xs ≠ [] ∧ env.find? K = some (.defnInfo cv v hint) ∧
    us.length = cv.levelParams.length ∧ NoOp K ∧ r < hintRank hint

/-- Above the rank of a hint that is no abbreviation there are only higher hints. -/
theorem hint_of_rank {h h' : ReducibilityHint} (ha : h ≠ .abbrev) (hr : hintRank h < hintRank h') : ReducibilityHint.lt h h' = true := by
  cases h <;> cases h' <;> simp_all [ReducibilityHint.lt, hintRank] <;> omega

/-- A hint that another one is above is no abbreviation. -/
theorem hint_lt_ne {h h' : ReducibilityHint} (hl : ReducibilityHint.lt h h' = true) : h ≠ .abbrev := by
  rintro rfl
  cases h' <;> cases hl

theorem FromLimit.again {b x : Expr} {r : Nat} (hr : unfoldableHead env b = true → headHint env b ≠ .abbrev ∧ hintRank (headHint env b) ≤ r)
    (h : FromLimit env (some r) x) : Again env b x := by
  obtain ⟨r', K, us, cv, v, hint, xs, e, rfl, hxs, hK, hl, hN, hle⟩ := h
  cases e
  exact ⟨K, us, cv, v, hint, xs, rfl, hxs, hK, hl, hN, fun hb => hint_of_rank (hr hb).1 (Nat.lt_of_le_of_lt (hr hb).2 hle)⟩

theorem CoreChain.imp {c : Bool} {P Q : Expr → Prop} (hPQ : ∀ x, P x → Q x) {j : Nat} {X W : Expr} (h : CoreChain mode eager env c d P j X W) :
    CoreChain mode eager env c d Q j X W := by
  induction h with
  | done h => exact .done h
  | next h hP hd _ ih => exact .next h (hPQ _ hP) hd ih

/-- Without a limit there is one unfolding. -/
theorem chain_none {j : Nat} {X W : Expr} (h : CoreChain mode eager env true d (FromLimit env none) j X W) :
    j = 0 ∧ whnfCore mode eager env d X true = .ok W := by
  cases h with
  | done h => exact ⟨rfl, h⟩
  | next _ hP _ _ => obtain ⟨_, _, _, _, _, _, _, e, _⟩ := hP; cases e

/-- An unfoldable head is a constant, so no projection. -/
theorem unfoldable_proj {r : CoreFns} {e : Expr} (h : unfoldableHead env e = true) : tryUnfoldProjApp r d e = .ok none := by
  have hp : e.headIsProj = false := by
    unfold unfoldableHead at h
    split at h
    · rename_i K us hf
      rw [← Expr.mkAppN_getApp e, headIsProj_mk (by rw [hf]; exact fun _ _ h => nomatch h), hf]; rfl
    · cases h
  unfold tryUnfoldProjApp
  rw [hp]; rfl

theorem unfoldable_levels {e : Expr} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} (h : unfoldableHead env e = true)
    (hf : e.getAppFn = .const K us) (hK : env.find? K = some (.defnInfo cv v hint)) : us.length = cv.levelParams.length ∧ headHint env e = hint := by
  unfold unfoldableHead at h; unfold headHint
  rw [hf] at h ⊢
  simp only [hK] at h ⊢
  exact ⟨by simpa using h, by simp⟩

end ConLecheX86.Link.Head

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.Head Std.WP

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

/-- **What is asked of `UW`** (`unfold_whnf_c` with a limit). -/
def UnfoldOK (P env : Env) (fe : EnvV) (eager : Bool) (UW : Nat → Option Nat → H → RM (Option (H × Nat))) : Prop :=
  ∀ {s₀ : RState} {d : Nat} {lim : Option Nat} {e : H} {E : Expr}, KOKL P env fe s₀ → s₀.store.decodeE e = some E → Expr.WScoped d E →
    Runs P env fe s₀ (UW d lim e) (fun st o => match o with
      | none => unfoldDefinition env E = none
      | some (w, j) => ∃ j' E₂ W, j' ≤ j ∧ unfoldDefinition env E = some E₂ ∧ CoreChain .verified eager env true d (FromLimit env lim) j' E₂ W ∧
          st.decodeE w = some W ∧ Expr.WScoped d W)

/-- **What is asked of `coded`**: it knows the operations of the literals. -/
def CodedOK (P env : Env) (fe : EnvV) (coded : H → Bool) : Prop :=
  ∀ {s : RState} {n : H} {N : Name}, KOKL P env fe s → s.store.decodeN n = some N → coded n = false → N ≠ byteArraySizeName ∧ N ∉ natBinNames

/-- **`codedH` knows them.** -/
theorem codedH_ok : CodedOK P env fe (codedH fe) := by
  intro s n N hs hN hc
  have h : ∀ w ∈ codedNames, N ≠ w.name := fun w hw e => by
    have h1 : wkIs fe n w = (N == w.name) := nameIs_iff hs.wf hs.view.wk hN w
    have h2 := List.any_eq_false.mp hc w hw
    rw [h1, e, beq_self_eq_true] at h2
    exact h2 rfl
  refine ⟨h .byteArraySizeName (by decide), ?_⟩
  simp only [natBinNames, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h .natAddName (by decide), h .natSubName (by decide), h .natMulName (by decide), h .natPowName (by decide), h .natBeqName (by decide),
    h .natBleName (by decide), h .natDivName (by decide), h .natModName (by decide), h .natGcdName (by decide), h .natLandName (by decide),
    h .natLorName (by decide), h .natXorName (by decide), h .natShiftLeftName (by decide), h .natShiftRightName (by decide), h .byteArrayGetAsNatName (by decide)⟩

/-- A definition whose name is not coded is no operation: `Nat.succ` is no definition. -/
theorem noOp_defn {coded : H → Bool} (hcd : CodedOK P env fe coded) (hnk : NatKinds env) {s : RState} {n : H} {N : Name} (hs : KOKL P env fe s)
    (hN : s.store.decodeN n = some N) (hc : coded n = false) {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hf : env.find? N = some (.defnInfo cv v hint)) : NoOp N := by
  obtain ⟨h1, h2⟩ := hcd hs hN hc
  refine ⟨?_, h1, h2⟩
  rintro rfl
  obtain ⟨_, _, _, _, h⟩ := hnk.2.2 _ hf
  cases h

/-- **What one step of the loop says about con-leche's loop** on `A`, `B` with `m` rounds behind the step's own, at least `j`: how many of the `j` con-leche needs is
not said. -/
def StepSim (eager : Bool) (env : Env) (d : Nat) (A B : Expr) (st : Store) : LazyStepH → Prop
  | .cont a' b' j => ∃ A' B', st.decodeE a' = some A' ∧ st.decodeE b' = some B' ∧ Expr.WScoped d A' ∧ Expr.WScoped d B' ∧
      ∀ m, j ≤ m → ∃ m', m - j ≤ m' ∧ rest .verified eager env d (m + 1) A B = rest .verified eager env d m' A' B'
  | .done v j => ∀ m, j ≤ m → rest .verified eager env d (m + 1) A B = .ok v
  | .unknown => ∀ m, rest .verified eager env d (m + 1) A B = tail .verified eager env d A B

theorem lazyQuickH_runs (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d j : Nat} {a b : H} {A B A' B' : Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decodeE a = some A') (hb : s₀.store.decodeE b = some B') (hwa : Expr.WScoped d A') (hwb : Expr.WScoped d B')
    (hr : ∀ m, j ≤ m → ∃ m', m - j ≤ m' ∧ rest .verified eager env d (m + 1) A B = quickRest .verified eager env d m' A' B') :
    Runs P env fe s₀ (lazyQuickH k d j a b) (StepSim eager env d A B) := by
  unfold lazyQuickH
  refine Runs.bind (runs_of_step (quickDefEqH_spec hk henv hs ha hb hwa hwb)) fun o s₁ _ hs₁ x₁ ho => ?_
  cases o with
  | some v => exact Runs.pure' hs₁ fun m hm => by obtain ⟨m', -, h⟩ := hr m hm; rw [h]; unfold quickRest; rw [ho]; rfl
  | none =>
    exact Runs.pure' hs₁ ⟨A', B', decodeE_ext x₁ ha, decodeE_ext x₁ hb, hwa, hwb, fun m hm => by
      obtain ⟨m', hm', h⟩ := hr m hm; exact ⟨m', hm', by rw [h]; unfold quickRest; rw [ho]; rfl⟩⟩

/-- **The limit**: it is given only where the other side waits. -/
theorem limitH_runs {coded : H → Bool} (hcd : CodedOK P env fe coded) {d r : Nat} {o : H} {O : Expr} (hs : KOKL P env fe s₀)
    (ho : s₀.store.decodeE o = some O) :
    Runs P env fe s₀ (limitH fe coded r o) (fun st l => st = s₀.store ∧ ∀ r', l = some r' → r' = r ∧
      (tryUnfoldProjApp (R eager env) d O = .ok none → Waits .verified eager env d O)) := by
  have hno : Runs P env fe s₀ (pure none) (fun st l => st = s₀.store ∧ ∀ r', l = some r' → r' = r ∧
      (tryUnfoldProjApp (R eager env) d O = .ok none → Waits .verified eager env d O)) := Runs.pure' hs ⟨rfl, fun _ h => nomatch h⟩
  unfold limitH
  obtain ⟨X, hX⟩ := rd_view_some ho
  refine rd_bind_view hX ?_
  have sO := rd_shape hX ho
  cases X with
  | app f x =>
    obtain ⟨F, X, -, -, hO⟩ := sO
    have hap : IsApp O := ⟨F, X, hO⟩
    refine rd_bind_headView ho fun g Y hg hY => ?_
    have sG := rd_shape hY hg
    have hhead : (∀ K us, O.getAppFn ≠ .const K us) → Runs P env fe s₀ (pure (some r)) (fun st l => st = s₀.store ∧ ∀ r', l = some r' → r' = r ∧
        (tryUnfoldProjApp (R eager env) d O = .ok none → Waits .verified eager env d O)) := fun hh =>
      Runs.pure' hs ⟨rfl, fun _ h => by
        cases h
        refine ⟨rfl, fun hp => ⟨hap, hp, fun K us h => absurd h (hh K us), ?_⟩⟩
        have := reduceNat_head (r := R eager env) (env := env) (d := d) (H := O.getAppFn) (by
          intro K us h
          have : O.getAppFn.getAppFn = O.getAppFn := by
            have h2 : (Expr.mkAppN O.getAppFn O.getAppArgs).getAppFn = O.getAppFn.getAppFn := Expr.getAppFn_mkAppN ..
            rw [Expr.mkAppN_getApp] at h2; exact h2.symm
          rw [this] at h; exact hh K us h) O.getAppArgs
        rwa [Expr.mkAppN_getApp] at this⟩
    cases Y with
    | const n us =>
      obtain ⟨N, US, hN, hUS, hOf⟩ := sG
      refine Runs.bind_read (fun _ _ h => (rd_levelsNilQH_ok.mp h).2) fun b hb => ?_
      · have hz : wkIs fe n .natSuccName = (N == natSuccName) := nameIs_iff hs.wf hs.view.wk hN _
        split
        · exact hno
        · rename_i hc
          rw [Bool.or_eq_true, not_or] at hc
          obtain ⟨hb0, hc0⟩ := hc
          obtain ⟨hn1, hn2⟩ := hcd hs hN (by simpa using hc0)
          have hsu : US = [] → N ≠ natSuccName := by
            rintro rfl rfl
            obtain ⟨rfl, -⟩ := rd_levelsNilQH_ok.mp hb
            rw [rd_levelsNil hUS, hz, beq_self_eq_true] at hb0
            exact hb0 rfl
          refine Runs.pure' hs ⟨rfl, fun _ h => ?_⟩
          cases h
          refine ⟨rfl, fun hp => ⟨hap, hp, fun K us h hu => ?_, ?_⟩⟩
          · rw [hOf] at h; cases h; exact hsu hu
          · refine reduceNat_none (fun K a h => ?_) (fun K a b h => ?_)
            · have h2 : O.getAppFn = .const K [] := by rw [h]; rfl
              rw [hOf] at h2; cases h2; exact ⟨hsu rfl, hn1⟩
            · have h2 : O.getAppFn = .const K [] := by rw [h]; rfl
              rw [hOf] at h2; cases h2; exact hn2
    | _ => exact hhead (lazy_notConst hY hg fun _ _ h => nomatch h)
  | _ => exact hno

/-- The first side is unfolded, up to the limit. -/
theorem lazyUnfoldA_runs {UW : Nat → Option Nat → H → RM (Option (H × Nat))} (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (hUW : UnfoldOK P env fe eager UW) {d : Nat}
    {lim : Option Nat} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) (ho : defeqOffset (R eager env) d A B = .ok none) (hf : FoldNone .verified eager env d A B)
    (hlim : ∀ r, lim = some r → Waits .verified eager env d B ∧ (unfoldableHead env B = true → headHint env B ≠ .abbrev ∧ hintRank (headHint env B) ≤ r))
    (hnone : unfoldDefinition env A = none → lazyDeltaStep .verified (R eager env) env d A B = .ok .unknown)
    (hsome : ∀ X₂ W₁, unfoldDefinition env A = some X₂ → whnfCore .verified eager env d X₂ true = .ok W₁ →
      lazyDeltaStep .verified (R eager env) env d A B = deltaQuick .verified (R eager env) d W₁ B) :
    Runs P env fe s₀ (lazyUnfoldA k UW d lim a b) (StepSim eager env d A B) := by
  unfold lazyUnfoldA
  refine Runs.bind (hUW hs ha hwa) fun o s₁ _ hs₁ x₁ hu => ?_
  cases o with
  | none => exact Runs.pure' hs₁ fun n => lazyTurn_unknown ho hf (hnone hu)
  | some wj =>
    obtain ⟨w, j⟩ := wj
    obtain ⟨j', E₂, W, hj, hd, hch, hw, hww⟩ := hu
    refine lazyQuickH_runs hk henv hs₁ hw (decodeE_ext x₁ hb) hww hwb fun m hm => ⟨m - j', by omega, ?_⟩
    rw [show m + 1 = m - j' + 1 + j' by omega]
    cases lim with
    | none =>
      obtain ⟨rfl, hW⟩ := chain_none hch
      exact lazyTurn_quick ho hf (hsome _ _ hd hW)
    | some r =>
      obtain ⟨hB, hr⟩ := hlim r rfl
      exact rest_chainA hB (hch.imp fun x hx => hx.again hr) (m - j') ho hf fun W₁ hW₁ => hsome _ _ hd hW₁

/-- The second side is unfolded, up to the limit. -/
theorem lazyUnfoldB_runs {UW : Nat → Option Nat → H → RM (Option (H × Nat))} (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (hUW : UnfoldOK P env fe eager UW) {d : Nat}
    {lim : Option Nat} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) (ho : defeqOffset (R eager env) d A B = .ok none) (hf : FoldNone .verified eager env d A B)
    (hlim : ∀ r, lim = some r → Waits .verified eager env d A ∧ (unfoldableHead env A = true → headHint env A ≠ .abbrev ∧ hintRank (headHint env A) ≤ r))
    (hnone : unfoldDefinition env B = none → lazyDeltaStep .verified (R eager env) env d A B = .ok .unknown)
    (hsome : ∀ X₂ W₁, unfoldDefinition env B = some X₂ → whnfCore .verified eager env d X₂ true = .ok W₁ →
      lazyDeltaStep .verified (R eager env) env d A B = deltaQuick .verified (R eager env) d A W₁) :
    Runs P env fe s₀ (lazyUnfoldB k UW d lim a b) (StepSim eager env d A B) := by
  unfold lazyUnfoldB
  refine Runs.bind (hUW hs hb hwb) fun o s₁ _ hs₁ x₁ hu => ?_
  cases o with
  | none => exact Runs.pure' hs₁ fun n => lazyTurn_unknown ho hf (hnone hu)
  | some wj =>
    obtain ⟨w, j⟩ := wj
    obtain ⟨j', E₂, W, hj, hd, hch, hw, hww⟩ := hu
    refine lazyQuickH_runs hk henv hs₁ (decodeE_ext x₁ ha) hw hwa hww fun m hm => ⟨m - j', by omega, ?_⟩
    rw [show m + 1 = m - j' + 1 + j' by omega]
    cases lim with
    | none =>
      obtain ⟨rfl, hW⟩ := chain_none hch
      exact lazyTurn_quick ho hf (hsome _ _ hd hW)
    | some r =>
      obtain ⟨hA, hr⟩ := hlim r rfl
      exact rest_chainB hA (hch.imp fun x hx => hx.again hr) (m - j') ho hf fun W₁ hW₁ => hsome _ _ hd hW₁

/-- Both sides are unfolded, each once. -/
theorem lazyBoth_runs {UW : Nat → Option Nat → H → RM (Option (H × Nat))} (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (hUW : UnfoldOK P env fe eager UW) {d : Nat}
    {a b : H} {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) (ho : defeqOffset (R eager env) d A B = .ok none) (hf : FoldNone .verified eager env d A B)
    (hstep : lazyDeltaStep .verified (R eager env) env d A B = (match unfoldDefinition env A, unfoldDefinition env B with
      | some a₂, some b₂ => do
        let a₃ ← (R eager env).whnfCore true d a₂
        let b₃ ← (R eager env).whnfCore true d b₂
        deltaQuick .verified (R eager env) d a₃ b₃
      | _, _ => pure DeltaStep.unknown)) :
    Runs P env fe s₀ (lazyStepH.both k UW d a b) (StepSim eager env d A B) := by
  unfold lazyStepH.both
  refine Runs.bind (hUW hs ha hwa) fun o s₁ _ hs₁ x₁ hu => ?_
  cases o with
  | none => exact Runs.pure' hs₁ fun n => lazyTurn_unknown ho hf (by rw [hstep, hu]; rfl)
  | some wj =>
    obtain ⟨w, j⟩ := wj
    obtain ⟨_, E₂, W, _, hd, hch, hw, hww⟩ := hu
    obtain ⟨-, hW⟩ := chain_none hch
    refine Runs.bind (hUW hs₁ (decodeE_ext x₁ hb) hwb) fun o s₂ _ hs₂ x₂ hu => ?_
    cases o with
    | none => exact Runs.pure' hs₂ fun n => lazyTurn_unknown ho hf (by rw [hstep, hd, hu]; rfl)
    | some wj =>
      obtain ⟨w', j'⟩ := wj
      obtain ⟨_, E₂', W', _, hd', hch', hw', hww'⟩ := hu
      obtain ⟨-, hW'⟩ := chain_none hch'
      refine lazyQuickH_runs hk henv hs₂ (decodeE_ext x₂ hw) hw' hww hww' fun m _ => ⟨m, Nat.le_refl _, lazyTurn_quick ho hf ?_⟩
      have h1 : (R eager env).whnfCore true d E₂ = .ok W := hW
      have h2 : (R eager env).whnfCore true d E₂' = .ok W' := hW'
      rw [hstep, hd, hd']
      simp only [bind, Except.bind, h1, h2]

theorem headLamValueH_runs {g : H} {G : Expr} (hs : KOKL P env fe s₀) (hg : s₀.store.decodeE g = some G) :
    Runs P env fe s₀ (lazyStepH.headLamValueH fe g) (fun st o => st = s₀.store ∧ ∀ v, o = some v → ∃ K us cv V hint, G = .const K us ∧
      env.find? K = some (.defnInfo cv V hint) ∧ st.decodeE v = some V ∧ ∃ t c, V = .lam t c) := by
  have hno : Runs P env fe s₀ (pure none) (fun st o => st = s₀.store ∧ ∀ v, o = some v → ∃ K us cv V hint, G = .const K us ∧
      env.find? K = some (.defnInfo cv V hint) ∧ st.decodeE v = some V ∧ ∃ t c, V = .lam t c) := Runs.pure' hs ⟨rfl, fun _ h => nomatch h⟩
  unfold lazyStepH.headLamValueH
  obtain ⟨X, hX⟩ := rd_view_some hg
  refine rd_bind_view hX ?_
  have sG := rd_shape hX hg
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, -, rfl⟩ := sG
    refine rd_bind_findC hs hN fun o ho => ?_
    cases o with
    | none => exact hno
    | some c =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hd := rd_decCI hci
      cases c with
      | defnInfo cvh v hint =>
        obtain ⟨cv, V, -, hv, rfl⟩ := hd
        obtain ⟨Y, hY⟩ := rd_view_some hv
        refine rd_bind_view hY ?_
        have sV := rd_shape hY hv
        cases Y with
        | lam t c =>
          obtain ⟨T, C, -, -, hV⟩ := sV
          exact Runs.pure' hs ⟨rfl, fun _ h => by cases h; exact ⟨N, US, cv, V, hint, rfl, hfind, hv, T, C, hV⟩⟩
        | _ => exact hno
      | _ => exact hno
  | _ => exact hno

/-- **One step of `lazy_delta`.** -/
theorem lazyStepH_runs {UW : Nat → Option Nat → H → RM (Option (H × Nat))} {coded : H → Bool} (hk : KnotSpec P env fe eager k) (henv : EnvWF env)
    (hpt : FieldOK P env fe) (hUW : UnfoldOK P env fe eager UW) (hcd : CodedOK P env fe coded) {d : Nat} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B)
    (ho : defeqOffset (R eager env) d A B = .ok none) (hf : FoldNone .verified eager env d A B) :
    Runs P env fe s₀ (lazyStepH eager k fe UW coded d a b) (StepSim eager env d A B) := by
  unfold lazyStepH
  refine Runs.bind (runs_of_step (unfoldableHeadH_spec hs ha)) fun u₁ s₁ _ hs₁ x₁ hu₁ => ?_
  replace ha := decodeE_ext x₁ ha
  replace hb := decodeE_ext x₁ hb
  refine Runs.bind (runs_of_step (unfoldableHeadH_spec hs₁ hb)) fun u₂ s₂ _ hs₂ x₂ hu₂ => ?_
  replace ha := decodeE_ext x₂ ha
  replace hb := decodeE_ext x₂ hb
  clear x₁ x₂ hs hs₁
  subst hu₁; subst hu₂
  cases hUA : unfoldableHead env A <;> cases hUB : unfoldableHead env B
  · exact Runs.pure' hs₂ fun n => lazyTurn_unknown ho hf (step_unknown hUA hUB)
  ·
    dsimp only
    refine Runs.bind (Q := fun st o => OptDec st o (strOfListExpand env A B)) (fun r s' h => Red.strOfListExpandH_runs henv hs₂ ha hb r s' h) fun oe s₃ _ hs₃ x₃ hoe => ?_
    replace ha := decodeE_ext x₃ ha
    replace hb := decodeE_ext x₃ hb
    cases hE : strOfListExpand env A B with
    | some A₂ =>
      cases oe with
      | none => rw [hE] at hoe; exact hoe.elim
      | some a₂ =>
        rw [hE] at hoe
        exact lazyQuickH_runs hk henv hs₃ hoe hb (strOfListExpand_WScoped hE) hwb fun m _ => ⟨m, Nat.le_refl _, lazyTurn_quick ho hf (by simp only [lazyDeltaStep, hUA, hUB, hE])⟩
    | none =>
      cases oe with
      | some a₂ => rw [hE] at hoe; exact hoe.elim
      | none =>
        dsimp only
        refine Runs.bind (runs_of_step (tryUnfoldProjAppH_spec hk hs₃ ha hwa)) fun o s₄ _ hs₄ x₄ ho' => ?_
        obtain ⟨o', hp, hoo⟩ := ho'
        replace ha := decodeE_ext x₄ ha
        replace hb := decodeE_ext x₄ hb
        cases o with
        | some a₂ =>
          obtain ⟨A₂, hA₂, rfl, hwA₂⟩ := hoo
          exact lazyQuickH_runs hk henv hs₄ hA₂ hb hwA₂ hwb fun m _ => ⟨m, Nat.le_refl _, lazyTurn_quick ho hf (by
            simp only [lazyDeltaStep, hUA, hUB, hE, hp, bind, Except.bind])⟩
        | none =>
          simp only [OptSim] at hoo
          subst hoo
          dsimp only
          refine Runs.bind (limitH_runs (eager := eager) (d := d) hcd hs₄ ha) fun lim s₅ _ hs₅ x₅ hl => ?_
          obtain ⟨-, hl⟩ := hl
          refine lazyUnfoldB_runs hk henv hUW hs₅ (decodeE_ext x₅ ha) (decodeE_ext x₅ hb) hwa hwb ho hf (fun r h => ?_) (fun hn => ?_) fun X₂ W₁ hd hW => ?_
          · obtain ⟨rfl, hw⟩ := hl r h
            exact ⟨hw hp, fun h => by rw [hUA] at h; cases h⟩
          · simp only [lazyDeltaStep, hUA, hUB, hE, hp, hn, bind, Except.bind, pure, Except.pure]
          · have hW' : (R eager env).whnfCore true d X₂ = .ok W₁ := hW
            simp only [lazyDeltaStep, hUA, hUB, hE, hp, hd, hW', bind, Except.bind]
  ·
    dsimp only
    refine Runs.bind (Q := fun st o => OptDec st o (strOfListExpand env B A)) (fun r s' h => Red.strOfListExpandH_runs henv hs₂ hb ha r s' h) fun oe s₃ _ hs₃ x₃ hoe => ?_
    replace ha := decodeE_ext x₃ ha
    replace hb := decodeE_ext x₃ hb
    cases hE : strOfListExpand env B A with
    | some B₂ =>
      cases oe with
      | none => rw [hE] at hoe; exact hoe.elim
      | some b₂ =>
        rw [hE] at hoe
        exact lazyQuickH_runs hk henv hs₃ ha hoe hwa (strOfListExpand_WScoped hE) fun m _ => ⟨m, Nat.le_refl _, lazyTurn_quick ho hf (by simp only [lazyDeltaStep, hUA, hUB, hE])⟩
    | none =>
      cases oe with
      | some b₂ => rw [hE] at hoe; exact hoe.elim
      | none =>
        dsimp only
        refine Runs.bind (runs_of_step (tryUnfoldProjAppH_spec hk hs₃ hb hwb)) fun o s₄ _ hs₄ x₄ ho' => ?_
        obtain ⟨o', hp, hoo⟩ := ho'
        replace ha := decodeE_ext x₄ ha
        replace hb := decodeE_ext x₄ hb
        cases o with
        | some b₂ =>
          obtain ⟨B₂, hB₂, rfl, hwB₂⟩ := hoo
          exact lazyQuickH_runs hk henv hs₄ ha hB₂ hwa hwB₂ fun m _ => ⟨m, Nat.le_refl _, lazyTurn_quick ho hf (by
            simp only [lazyDeltaStep, hUA, hUB, hE, hp, bind, Except.bind])⟩
        | none =>
          simp only [OptSim] at hoo
          subst hoo
          dsimp only
          refine Runs.bind (limitH_runs (eager := eager) (d := d) hcd hs₄ hb) fun lim s₅ _ hs₅ x₅ hl => ?_
          obtain ⟨-, hl⟩ := hl
          refine lazyUnfoldA_runs hk henv hUW hs₅ (decodeE_ext x₅ ha) (decodeE_ext x₅ hb) hwa hwb ho hf (fun r h => ?_) (fun hn => ?_) fun X₂ W₁ hd hW => ?_
          · obtain ⟨rfl, hw⟩ := hl r h
            exact ⟨hw hp, fun h => by rw [hUB] at h; cases h⟩
          · simp only [lazyDeltaStep, hUA, hUB, hE, hp, hn, bind, Except.bind, pure, Except.pure]
          · have hW' : (R eager env).whnfCore true d X₂ = .ok W₁ := hW
            simp only [lazyDeltaStep, hUA, hUB, hE, hp, hd, hW', bind, Except.bind]
  ·
    dsimp only
    refine Runs.bind (runs_of_step (headHintH_spec hs₂ ha)) fun g₁ s₃ _ hs₃ x₃ hg₁ => ?_
    replace ha := decodeE_ext x₃ ha
    replace hb := decodeE_ext x₃ hb
    refine Runs.bind (runs_of_step (headHintH_spec hs₃ hb)) fun g₂ s₄ _ hs₄ x₄ hg₂ => ?_
    replace ha := decodeE_ext x₄ ha
    replace hb := decodeE_ext x₄ hb
    subst hg₁; subst hg₂
    by_cases hlt₁ : (headHint env B).lt (headHint env A) = true
    · rw [ite_eq_left hlt₁]
      refine Runs.bind (limitH_runs (eager := eager) (d := d) hcd hs₄ hb) fun lim s₅ _ hs₅ x₅ hl => ?_
      obtain ⟨-, hl⟩ := hl
      refine lazyUnfoldA_runs hk henv hUW hs₅ (decodeE_ext x₅ ha) (decodeE_ext x₅ hb) hwa hwb ho hf (fun r h => ?_) (fun hn => ?_) fun X₂ W₁ hd hW => ?_
      · obtain ⟨rfl, hw⟩ := hl r h
        exact ⟨hw (unfoldable_proj hUB), fun _ => ⟨hint_lt_ne hlt₁, Nat.le_refl _⟩⟩
      · simp only [lazyDeltaStep, hUA, hUB, hlt₁, hn, ↓reduceIte, pure, Except.pure]
      · have hW' : (R eager env).whnfCore true d X₂ = .ok W₁ := hW
        simp only [lazyDeltaStep, hUA, hUB, hlt₁, hd, hW', ↓reduceIte, bind, Except.bind]
    rw [ite_eq_right hlt₁]
    by_cases hlt₂ : (headHint env A).lt (headHint env B) = true
    · rw [ite_eq_left hlt₂]
      refine Runs.bind (limitH_runs (eager := eager) (d := d) hcd hs₄ ha) fun lim s₅ _ hs₅ x₅ hl => ?_
      obtain ⟨-, hl⟩ := hl
      refine lazyUnfoldB_runs hk henv hUW hs₅ (decodeE_ext x₅ ha) (decodeE_ext x₅ hb) hwa hwb ho hf (fun r h => ?_) (fun hn => ?_) fun X₂ W₁ hd hW => ?_
      · obtain ⟨rfl, hw⟩ := hl r h
        exact ⟨hw (unfoldable_proj hUA), fun _ => ⟨hint_lt_ne hlt₂, Nat.le_refl _⟩⟩
      · simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, hn, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
      · have hW' : (R eager env).whnfCore true d X₂ = .ok W₁ := hW
        simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, hd, hW', Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    rw [ite_eq_right hlt₂]
    refine Runs.bind (runs_of_step (sameConstHeadsH_spec hs₄ ha hb)) fun sm s₅ _ hs₅ x₅ hsm => ?_
    replace ha := decodeE_ext x₅ ha
    replace hb := decodeE_ext x₅ hb
    subst hsm
    have hsp : Runs P env fe s₅ (if ((headHint env A).sameRegular (headHint env B) && sameConstHeads A B) = true then defeqSpineH eager k fe d a b
        else pure false) (fun _ c => (if ((headHint env A).sameRegular (headHint env B) && sameConstHeads A B) = true then
          defeqSpine (R eager env) env d A B else pure false) = .ok c) := by
      by_cases hc : ((headHint env A).sameRegular (headHint env B) && sameConstHeads A B) = true
      · rw [ite_eq_left hc, ite_eq_left hc]; exact runs_of_step (defeqSpineH_spec hk hs₅ ha hb hwa hwb)
      · rw [ite_eq_right hc, ite_eq_right hc]; exact Runs.pure' hs₅ rfl
    refine Runs.bind hsp fun c s₆ _ hs₆ x₆ hcv => ?_
    replace ha := decodeE_ext x₆ ha
    replace hb := decodeE_ext x₆ hb
    cases c with
    | true =>
      exact Runs.pure' hs₆ fun m _ => lazyTurn_eq ho hf (by
        simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, Bool.false_eq_true, ↓reduceIte]
        rw [hcv]; rfl)
    | false =>
      have hboth : ∀ {s : RState}, KOKL P env fe s → s.store.decodeE a = some A → s.store.decodeE b = some B →
          Runs P env fe s (lazyStepH.both k UW d a b) (StepSim eager env d A B) := fun hs ha hb =>
        lazyBoth_runs hk henv hUW hs ha hb hwa hwb ho hf (by
          simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, Bool.false_eq_true, ↓reduceIte]
          rw [hcv]; rfl)
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine rd_bind_appFn ha fun ga hga => ?_
      refine rd_bind_appFn hb fun gb hgb => ?_
      have hval : Runs P env fe s₆ (if ga = gb then lazyStepH.headLamValueH fe ga else pure none) (fun st o => st = s₆.store ∧ ∀ v, o = some v → ga = gb ∧
          ∃ K us cv V hint, A.getAppFn = .const K us ∧ env.find? K = some (.defnInfo cv V hint) ∧ st.decodeE v = some V ∧ ∃ t c, V = .lam t c) := by
        by_cases hg : ga = gb
        · rw [ite_eq_left hg]
          exact fun r s' h => by
            obtain ⟨h1, h2, h3, h4⟩ := headLamValueH_runs hs₆ hga r s' h
            exact ⟨h1, h2, h3, fun v hv => ⟨hg, h4 v hv⟩⟩
        · rw [ite_eq_right hg]; exact Runs.pure' hs₆ ⟨rfl, fun _ h => nomatch h⟩
      refine Runs.bind hval fun ov s₇ _ hs₇ x₇ hov => ?_
      obtain ⟨-, hov⟩ := hov
      replace ha := decodeE_ext x₇ ha
      replace hb := decodeE_ext x₇ hb
      cases ov with
      | none => exact hboth hs₇ ha hb
      | some v =>
        obtain ⟨rfl, K, us, cv, V, hint, hA, hK, hV, hlam⟩ := hov v rfl
        have hB : B.getAppFn = .const K us := by rw [hga] at hgb; rw [← hA]; exact (Option.some.inj hgb).symm
        obtain ⟨hl, hhA⟩ := unfoldable_levels hUA hA hK
        obtain ⟨-, hhB⟩ := unfoldable_levels hUB hB hK
        rw [hhA, hhB] at hcv
        dsimp only
        refine Runs.bind (projFieldH_runs hk henv hpt.2 hpt.1 hs₇ ha hb hV hlam hwa hwb hA hK hl ⟨ho, hf, hcv⟩) fun r s₈ _ hs₈ x₈ hr => ?_
        cases r with
        | none => exact hboth hs₈ (decodeE_ext x₈ ha) (decodeE_ext x₈ hb)
        | some r =>
          refine Runs.pure' hs₈ fun m hm => ?_
          have := hr r rfl (m - 1)
          rwa [show m - 1 + 2 = m + 1 by omega] at this

/-- **THE LOOP**: where it answers with `N` rounds, con-leche's loop with `N` rounds or more and what stands behind it give the same answer; where it leaves with a
pair, they are what stands behind the loop on that pair. -/
theorem lazyLoopH_runs {UW : Nat → Option Nat → H → RM (Option (H × Nat))} {coded : H → Bool} (hk : KnotSpec P env fe eager k) (henv : EnvWF env)
    (hpt : FieldOK P env fe) (hUW : UnfoldOK P env fe eager UW) (hcd : CodedOK P env fe coded) {d : Nat} :
    ∀ (N : Nat) {s₀ : RState} {a b : H} {A B : Expr}, KOKL P env fe s₀ → s₀.store.decodeE a = some A → s₀.store.decodeE b = some B →
      Expr.WScoped d A → Expr.WScoped d B → Runs P env fe s₀ (lazyLoopH eager k fe UW coded d N a b) (fun st r => match r with
        | .verdict v => ∀ M, N ≤ M → rest .verified eager env d M A B = .ok v
        | .unknown a' b' => ∃ A' B', st.decodeE a' = some A' ∧ st.decodeE b' = some B' ∧ Expr.WScoped d A' ∧ Expr.WScoped d B' ∧
            ∀ M, N ≤ M → rest .verified eager env d M A B = tail .verified eager env d A' B') := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
  intro s₀ a b A B hs ha hb hwa hwb
  cases N with
  | zero => rw [lazyLoopH]; exact Runs.throw'
  | succ n =>
    rw [lazyLoopH]
    refine Runs.bind (runs_of_step (defeqOffsetH_spec hk hs ha hb hwa hwb)) fun o s₁ _ hs₁ x₁ hoff => ?_
    replace ha := decodeE_ext x₁ ha
    replace hb := decodeE_ext x₁ hb
    cases o with
    | some v => exact Runs.pure' hs₁ fun M hM => by obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩; exact rest_offset hoff
    | none =>
      dsimp only
      refine Runs.bind_read (fun _ _ h => (lazy_hasFvarH_ok.mp h).2) fun fa hfa => ?_
      obtain ⟨rfl, -⟩ := lazy_hasFvarH_ok.mp hfa
      refine Runs.bind_read (fun _ _ h => (lazy_hasFvarH_ok.mp h).2) fun fb hfb => ?_
      obtain ⟨rfl, -⟩ := lazy_hasFvarH_ok.mp hfb
      rw [hasFV_spec hs₁.wf ha, hasFV_spec hs₁.wf hb]
      refine Runs.bind (runs_of_step (lazy_foldNat hk (eager || (!A.hasFvar && !B.hasFvar)) hs₁ ha hwa)) fun oa s₂ _ hs₂ x₂ hoa => ?_
      obtain ⟨oa', hna, hoa⟩ := hoa
      replace ha := decodeE_ext x₂ ha
      replace hb := decodeE_ext x₂ hb
      cases oa with
      | some a₂ =>
        obtain ⟨A₂, hA₂, rfl, hwA₂⟩ := hoa
        refine Runs.bind (hk.defeq_runs hs₂ hA₂ hb hwA₂ hwb) fun c s₃ _ hs₃ x₃ hc => Runs.pure' hs₃ fun M hM => ?_
        obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
        have hpc : (R eager env).defeq d A₂ B = .ok c := hc
        show rest .verified eager env d (m + 1) A B = .ok c
        unfold rest
        simp only [lazyDeltaReduction, hoff, hna]
        simp only [bind, Except.bind, hpc, pure, Except.pure]
      | none =>
        simp only [OptSim] at hoa
        subst hoa
        dsimp only
        refine Runs.bind (runs_of_step (lazy_foldNat hk (eager || (!A.hasFvar && !B.hasFvar)) hs₂ hb hwb)) fun ob s₃ _ hs₃ x₃ hob => ?_
        obtain ⟨ob', hnb, hob⟩ := hob
        replace ha := decodeE_ext x₃ ha
        replace hb := decodeE_ext x₃ hb
        cases ob with
        | some b₂ =>
          obtain ⟨B₂, hB₂, rfl, hwB₂⟩ := hob
          refine Runs.bind (hk.defeq_runs hs₃ ha hB₂ hwa hwB₂) fun c s₄ _ hs₄ x₄ hc => Runs.pure' hs₄ fun M hM => ?_
          obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
          have hpc : (R eager env).defeq d A B₂ = .ok c := hc
          show rest .verified eager env d (m + 1) A B = .ok c
          unfold rest
          simp only [lazyDeltaReduction, hoff, hna, hnb]
          simp only [bind, Except.bind, hpc, pure, Except.pure]
        | none =>
          simp only [OptSim] at hob
          subst hob
          dsimp only
          have hf : FoldNone .verified eager env d A B := fun hc => ⟨by rwa [ite_eq_left hc] at hna, by rwa [ite_eq_left hc] at hnb⟩
          refine Runs.bind (lazyStepH_runs hk henv hpt hUW hcd hs₃ ha hb hwa hwb hoff hf) fun st s₄ _ hs₄ x₄ hst => ?_
          cases st with
          | cont a' b' j =>
            obtain ⟨A', B', hA', hB', hwA', hwB', hr⟩ := hst
            dsimp only
            by_cases hj : j ≤ n
            · rw [ite_eq_left hj]
              refine (ih (n - j) (by omega) hs₄ hA' hB' hwA' hwB').mono fun st r _ h => ?_
              cases r with
              | verdict v =>
                intro M hM
                obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
                obtain ⟨m', hm', e⟩ := hr m (by omega)
                rw [e]; exact h m' (by omega)
              | unknown a₁ b₁ =>
                obtain ⟨A₁, B₁, h1, h2, h3, h4, h⟩ := h
                refine ⟨A₁, B₁, h1, h2, h3, h4, fun M hM => ?_⟩
                obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
                obtain ⟨m', hm', e⟩ := hr m (by omega)
                rw [e]; exact h m' (by omega)
            · rw [ite_eq_right hj]; exact Runs.throw'
          | done v j =>
            dsimp only
            by_cases hj : j ≤ n
            · rw [ite_eq_left hj]
              refine Runs.pure' hs₄ fun M hM => ?_
              obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
              exact hst m (by omega)
            · rw [ite_eq_right hj]; exact Runs.throw'
          | unknown => exact Runs.pure' hs₄ ⟨A, B, decodeE_ext x₄ ha, decodeE_ext x₄ hb, hwa, hwb, fun M hM => by
              obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩; exact hst m⟩

end ConLecheX86.Link.M3c
