-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M1.LinkLit
public import ConLecheX86.M3a.IotaLinkMajor
public import ConLecheX86.M3b.GuardShift
public import ConLecheX86.M3a.IotaLinkShared
public import ConLecheX86.M3a.RedLink
public import ConLecheX86.M3b.AsksRuns
public import ConLecheX86.M3b.Runs
public import ConLecheX86.M3k.Caches
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M3a.IotaOpsLink
public import ConLeche.Verify.PropWhen
public import ConLecheX86.M3a.SubstLLink

@[expose] public section

namespace ConLecheX86.Link.IotaRec

open ConLeche ConLecheX86.Model Std.WP

variable {P env : Env} {fe : EnvV}

/-! ## Run basics -/

theorem runsA_iff {α : Type} {s₀ : RState} {c : RM α} {Q : Store → α → Prop} :
    RunsA P env fe s₀ c Q ↔ Runs P env fe s₀ c Q := Iff.rfl

theorem RMI.get_ok {s s' r : RState} : (get : RM RState) s = .ok (r, s') ↔ r = s ∧ s' = s := by
  show Except.ok (s, s) = _ ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- A step whose run is determined (one answer, the state unchanged) followed by `g`. -/
theorem Runs.det_bind {α β : Type} {s₀ : RState} {c : RM α} {g : α → RM β} {a : α}
    {R : Store → β → Prop} (hc : ∀ a' s₁, c s₀ = .ok (a', s₁) → a' = a ∧ s₁ = s₀)
    (hg : Runs P env fe s₀ (g a) R) : Runs P env fe s₀ (c >>= g) R := by
  intro r s' h
  obtain ⟨a', s₁, h1, h2⟩ := RM.bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := hc a' s₁ h1
  exact hg r s' h2

/-- A read of the store that answers `a`, followed by `g`. -/
theorem Runs.readS_bind {α β : Type} {s₀ : RState} {f : Store → Option α} {g : α → RM β} {a : α}
    {R : Store → β → Prop} (hf : f s₀.store = some a) (hg : Runs P env fe s₀ (g a) R) :
    Runs P env fe s₀ (Red.readS f >>= g) R :=
  Runs.det_bind (fun a' s₁ h => by
    obtain ⟨h1, h2⟩ := Red.readS_ok.mp h
    rw [hf] at h1; exact ⟨(Option.some.inj h1).symm, h2⟩) hg

/-- `get` followed by `g`. -/
theorem Runs.get_bind {β : Type} {s₀ : RState} {g : RState → RM β} {R : Store → β → Prop}
    (hg : Runs P env fe s₀ (g s₀) R) : Runs P env fe s₀ (get >>= g) R :=
  Runs.det_bind (fun a' s₁ h => RMI.get_ok.mp h) hg

/-- `pure a` followed by `g`. -/
theorem Runs.pure_bind {α β : Type} {s₀ : RState} {g : α → RM β} {a : α} {R : Store → β → Prop}
    (hg : Runs P env fe s₀ (g a) R) : Runs P env fe s₀ ((pure a : RM α) >>= g) R :=
  Runs.det_bind (fun a' s₁ h => RM.pure_ok.mp h) hg

/-- A branch on a decided condition. -/
theorem Runs.ite {α : Type} {s₀ : RState} {c : Prop} [Decidable c] {x y : RM α}
    {R : Store → α → Prop} (hx : c → Runs P env fe s₀ x R) (hy : ¬ c → Runs P env fe s₀ y R) :
    Runs P env fe s₀ (if c then x else y) R := by
  by_cases h : c
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h

/-- A run of a store function that keeps `WF` and grows the store keeps `KOK`. -/
theorem Red.runW_runs {α : Type} {f : Store → Option (α × Store)} {s₀ : RState}
    {Q : Store → α → Prop} (hs : KOKL P env fe s₀)
    (hf : ∀ a st', f s₀.store = some (a, st') → st'.WF ∧ Kept.Grows s₀.store st' ∧ Q st' a) :
    Runs P env fe s₀ (Red.runW f) Q := by
  intro r s' hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  obtain ⟨hwf, hg, hq⟩ := hf r st' hi
  exact ⟨hs.grow hwf hg, hg.ext, hq⟩

/-! ## Interns of con-leche values, with M2's growth -/

/-- An intern with decoding children grows the store and gives the value `x` of `dec` (read off one of
M1's `mk*_spec`). -/
theorem intern_grow_dec {α : Type} {st st' : Store} {v : Node} {h : Handle} {dec : Store → Handle → Option α}
    {x : α} (hwf : st.WF) (hk : st.KidsOK v) (hi : st.intern v = some (h, st'))
    (hspec : st'.WF ∧ Store.Ext st st' ∧ dec st' h = some x) :
    st'.WF ∧ Kept.Grows st st' ∧ dec st' h = some x :=
  ⟨hspec.1, Kept.intern_grows hwf hk hi, hspec.2.2⟩

/-- `Red.internName` (the name intern of the reduction layer). -/
theorem Red.internName_spec : ∀ (n : Name) {st st' : Store} {h : Handle}, st.WF →
    Red.internName st n = some (h, st') → st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some n
  | .anonymous, st, st', h, hw, hi => by
    simp only [Red.internName] at hi
    exact intern_grow_dec (v := .n .anonymous) hw trivial hi (mkNAnon_spec hw hi)
  | .str p s, st, st', h, hw, hi => by
    simp only [Red.internName, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, sh, st₂, h2, h3⟩ := hi
    obtain ⟨w1, g1, d1⟩ := Red.internName_spec p hw h1
    obtain ⟨w2, x2, d2⟩ := internS_spec w1 h2
    have g2 : Kept.Grows st₁ st₂ := Kept.intern_grows (v := .s s) w1 trivial h2
    have d1' := decodeN_ext x2 d1
    obtain ⟨w3, g3, d3⟩ := intern_grow_dec w2
      (by simp only [Store.KidsOK, d1', d2, Option.isSome_some, and_self]) h3
      (mkNStr_spec w2 d1' d2 h3)
    exact ⟨w3, (g1.trans g2).trans g3, d3⟩
  | .num p k, st, st', h, hw, hi => by
    simp only [Red.internName, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, h2⟩ := hi
    obtain ⟨w1, g1, d1⟩ := Red.internName_spec p hw h1
    obtain ⟨w2, g2, d2⟩ := intern_grow_dec w1
      (by simp only [Store.KidsOK, d1, Option.isSome_some]) h2 (mkNNum_spec w1 d1 h2)
    exact ⟨w2, g1.trans g2, d2⟩

theorem Red.nameH_decRuns {s₀ : RState} (hs : KOKL P env fe s₀) (n : Name) :
    Runs P env fe s₀ (Red.nameH n) (fun st h => st.decodeN h = some n) :=
  Red.runW_runs hs fun _ _ hi => Red.internName_spec n hs.wf hi

/-- `mkE v` whose result decodes to `E` (the decode read off one of M1's `mk*_spec`). -/
theorem Red.mkE_dec_runs {s₀ : RState} {v : NodeE} {E : Expr} (hs : KOKL P env fe s₀)
    (hk : s₀.store.KidsOK (.e v))
    (hdec : ∀ h st', s₀.store.internE v = some (h, st') →
      st'.WF ∧ Store.Ext s₀.store st' ∧ st'.decodeE h = some E) :
    Runs P env fe s₀ (Red.mkE v) (fun st h => st.decodeE h = some E) :=
  Red.runW_runs hs fun _ _ hi => intern_grow_dec hs.wf hk hi (hdec _ _ hi)

/-- A level intern whose result decodes to `u`. -/
theorem Red.mkL_dec_runs {s₀ : RState} {v : NodeL} {u : Level} (hs : KOKL P env fe s₀)
    (hk : s₀.store.KidsOK (.l v))
    (hdec : ∀ h st', s₀.store.internL v = some (h, st') →
      st'.WF ∧ Store.Ext s₀.store st' ∧ st'.decodeL h = some u) :
    Runs P env fe s₀ (Red.runW (·.internL v)) (fun st h => st.decodeL h = some u) :=
  Red.runW_runs hs fun _ _ hi => intern_grow_dec hs.wf hk hi (hdec _ _ hi)

theorem Red.internLevel_runs : ∀ (u : Level) {s₀ : RState}, KOKL P env fe s₀ →
    Runs P env fe s₀ (Red.internLevel u) (fun st h => st.decodeL h = some u)
  | .zero, s₀, hs => by
    unfold Red.internLevel
    exact Red.mkL_dec_runs (v := .zero) hs trivial fun _ _ hi => mkLZero_spec hs.wf hi
  | .succ u, s₀, hs => by
    unfold Red.internLevel
    refine Runs.bind (Red.internLevel_runs u hs) fun a s₁ _ hs₁ _ ha => ?_
    exact Red.mkL_dec_runs hs₁ (by simp only [Store.KidsOK, ha, Option.isSome_some])
      fun _ _ hi => mkLSucc_spec hs₁.wf ha hi
  | .max u v, s₀, hs => by
    unfold Red.internLevel
    refine Runs.bind (Red.internLevel_runs u hs) fun a s₁ _ hs₁ _ ha => ?_
    refine Runs.bind (Red.internLevel_runs v hs₁) fun b s₂ _ hs₂ hx₂ hb => ?_
    have ha' := decodeL_ext hx₂ ha
    exact Red.mkL_dec_runs hs₂ (by simp only [Store.KidsOK, ha', hb, Option.isSome_some, and_self])
      fun _ _ hi => mkLMax_spec hs₂.wf ha' hb hi
  | .imax u v, s₀, hs => by
    unfold Red.internLevel
    refine Runs.bind (Red.internLevel_runs u hs) fun a s₁ _ hs₁ _ ha => ?_
    refine Runs.bind (Red.internLevel_runs v hs₁) fun b s₂ _ hs₂ hx₂ hb => ?_
    have ha' := decodeL_ext hx₂ ha
    exact Red.mkL_dec_runs hs₂ (by simp only [Store.KidsOK, ha', hb, Option.isSome_some, and_self])
      fun _ _ hi => mkLIMax_spec hs₂.wf ha' hb hi
  | .param n, s₀, hs => by
    unfold Red.internLevel
    refine Runs.bind (Red.nameH_decRuns hs n) fun a s₁ _ hs₁ _ ha => ?_
    exact Red.mkL_dec_runs hs₁ (by simp only [Store.KidsOK, ha, Option.isSome_some])
      fun _ _ hi => mkLParam_spec hs₁.wf ha hi

theorem Red.internLevels_runs : ∀ (us : List Level) {s₀ : RState}, KOKL P env fe s₀ →
    Runs P env fe s₀ (Red.internLevels us) (fun st hs => st.decLs hs = some us)
  | [], s₀, hs => by
    unfold Red.internLevels
    exact Runs.pure' hs rfl
  | u :: us, s₀, hs => by
    unfold Red.internLevels
    refine Runs.bind (Red.internLevel_runs u hs) fun a s₁ _ hs₁ _ ha => ?_
    refine Runs.bind (Red.internLevels_runs us hs₁) fun b s₂ _ hs₂ hx₂ hb => ?_
    refine Runs.pure' hs₂ ?_
    simp only [Store.decLs, List.mapM_cons, decodeL_ext hx₂ ha]
    simp only [Store.decLs] at hb
    simp [hb]

theorem decodeLList_of_decLs {st : Store} :
    ∀ {hs : List Handle} {us : List Level}, st.decLs hs = some us → st.decodeLList hs = some us
  | [], us, h => by
    simp only [Store.decLs, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | x :: hs, us, h => by
    simp only [Store.decLs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [Store.decodeLList, hb, decodeLList_of_decLs (st := st) (hs := hs) hbs, opt2]

theorem Red.mkLs_decRuns {s₀ : RState} {hs : List Handle} {us : List Level} (h₀ : KOKL P env fe s₀)
    (hd : s₀.store.decLs hs = some us) :
    Runs P env fe s₀ (Red.mkLs hs) (fun st h => st.decodeLs h = some us) := by
  unfold Red.mkLs
  have hl := decodeLList_of_decLs hd
  have hk : s₀.store.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome s₀.store hs
    rw [hl] at h0
    exact List.all_eq_true.mp h0.symm
  exact Red.runW_runs h₀ fun _ _ hi => intern_grow_dec h₀.wf hk hi (internLs_spec h₀.wf hl hi)

theorem Red.internExpr_runs : ∀ (e : Expr) {s₀ : RState}, KOKL P env fe s₀ →
    Runs P env fe s₀ (Red.internExpr e) (fun st h => st.decodeE h = some e)
  | .bvar i, s₀, hs => by
    unfold Red.internExpr
    exact Red.mkE_dec_runs (v := .bvar i) hs trivial fun _ _ hi => mkBVar_spec hs.wf hi
  | .fvar i ty, s₀, hs => by
    unfold Red.internExpr
    exact Runs.throw'
  | .sort u, s₀, hs => by
    unfold Red.internExpr
    refine Runs.bind (Red.internLevel_runs u hs) fun a s₁ _ hs₁ _ ha => ?_
    exact Red.mkE_dec_runs hs₁ (by simp only [Store.KidsOK, ha, Option.isSome_some])
      fun _ _ hi => mkSort_spec hs₁.wf ha hi
  | .const n us, s₀, hs => by
    unfold Red.internExpr
    refine Runs.bind (Red.nameH_decRuns hs n) fun a s₁ _ hs₁ _ ha => ?_
    refine Runs.bind (Red.internLevels_runs us hs₁) fun b s₂ _ hs₂ hx₂ hb => ?_
    refine Runs.bind (Red.mkLs_decRuns hs₂ hb) fun c s₃ _ hs₃ hx₃ hc => ?_
    have ha' := decodeN_ext hx₃ (decodeN_ext hx₂ ha)
    exact Red.mkE_dec_runs hs₃ (by simp only [Store.KidsOK, ha', hc, Option.isSome_some, and_self])
      fun _ _ hi => mkConst_spec hs₃.wf ha' hc hi
  | .app f a, s₀, hs => by
    unfold Red.internExpr
    refine Runs.bind (Red.internExpr_runs f hs) fun x s₁ _ hs₁ _ hx => ?_
    refine Runs.bind (Red.internExpr_runs a hs₁) fun y s₂ _ hs₂ hx₂ hy => ?_
    have hx' := decodeE_ext hx₂ hx
    exact Red.mkE_dec_runs hs₂ (by simp only [Store.KidsOK, hx', hy, Option.isSome_some, and_self])
      fun _ _ hi => mkApp_spec hs₂.wf hx' hy hi
  | .lam t b, s₀, hs => by
    unfold Red.internExpr
    refine Runs.bind (Red.internExpr_runs t hs) fun x s₁ _ hs₁ _ hx => ?_
    refine Runs.bind (Red.internExpr_runs b hs₁) fun y s₂ _ hs₂ hx₂ hy => ?_
    have hx' := decodeE_ext hx₂ hx
    exact Red.mkE_dec_runs hs₂ (by simp only [Store.KidsOK, hx', hy, Option.isSome_some, and_self])
      fun _ _ hi => mkLam_spec hs₂.wf hx' hy hi
  | .forallE t b, s₀, hs => by
    unfold Red.internExpr
    refine Runs.bind (Red.internExpr_runs t hs) fun x s₁ _ hs₁ _ hx => ?_
    refine Runs.bind (Red.internExpr_runs b hs₁) fun y s₂ _ hs₂ hx₂ hy => ?_
    have hx' := decodeE_ext hx₂ hx
    exact Red.mkE_dec_runs hs₂ (by simp only [Store.KidsOK, hx', hy, Option.isSome_some, and_self])
      fun _ _ hi => mkForallE_spec hs₂.wf hx' hy hi
  | .letE t v b, s₀, hs => by
    unfold Red.internExpr
    refine Runs.bind (Red.internExpr_runs t hs) fun x s₁ _ hs₁ _ hx => ?_
    refine Runs.bind (Red.internExpr_runs v hs₁) fun y s₂ _ hs₂ hx₂ hy => ?_
    refine Runs.bind (Red.internExpr_runs b hs₂) fun z s₃ _ hs₃ hx₃ hz => ?_
    have hx' := decodeE_ext hx₃ (decodeE_ext hx₂ hx)
    have hy' := decodeE_ext hx₃ hy
    exact Red.mkE_dec_runs hs₃
      (by simp only [Store.KidsOK, hx', hy', hz, Option.isSome_some, and_self])
      fun _ _ hi => mkLetE_spec hs₃.wf hx' hy' hz hi
  | .lit (.natVal v), s₀, hs => by
    unfold Red.internExpr
    exact Red.mkE_dec_runs (v := .natLit v) hs trivial fun _ _ hi => mkNatLit_spec hs.wf hi
  | .lit (.strVal s), s₀, hs => by
    unfold Red.internExpr
    refine Runs.bind (Red.runW_runs (Q := fun st h => st.decodeS h = some s) hs
      fun _ _ hi => intern_grow_dec (v := .s s) hs.wf trivial hi (internS_spec hs.wf hi))
      fun a s₁ _ hs₁ _ ha => ?_
    exact Red.mkE_dec_runs hs₁ (kidsOK_strLit hs₁.wf ha)
      fun _ _ hi => mkStrLit_spec hs₁.wf ha hi
  | .lit (.byteArrayVal b), s₀, hs => by
    unfold Red.internExpr
    refine Runs.bind (Red.runW_runs (Q := fun st h => st.decodeB h = some b) hs
      fun _ _ hi => intern_grow_dec (v := bytesNode b) hs.wf (kidsOK_bytes _ b) hi (internB_spec hs.wf hi))
      fun a s₁ _ hs₁ _ ha => ?_
    exact Red.mkE_dec_runs hs₁ (kidsOK_byteLit ha)
      fun _ _ hi => mkByteLit_spec hs₁.wf ha hi
  | .proj sn i e, s₀, hs => by
    unfold Red.internExpr
    refine Runs.bind (Red.nameH_decRuns hs sn) fun a s₁ _ hs₁ _ ha => ?_
    refine Runs.bind (Red.internExpr_runs e hs₁) fun b s₂ _ hs₂ hx₂ hb => ?_
    have ha' := decodeN_ext hx₂ ha
    exact Red.mkE_dec_runs hs₂ (by simp only [Store.KidsOK, ha', hb, Option.isSome_some, and_self])
      fun _ _ hi => mkProj_spec hs₂.wf ha' hb hi

/-! ## Structural readers on handles -/

/-- A handle whose decode is a `∀` is a `∀` node. -/
theorem decodeE_forallE_of_view' {st : Store} {h t b : Handle} {E : Expr}
    (hv : st.viewE? h = some (.forallE t b)) (hd : st.decodeE h = some E) :
    ∃ T B, E = .forallE T B ∧ st.decodeE t = some T ∧ st.decodeE b = some B := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · split at hd
    · obtain ⟨T, B, hT, hB, rfl⟩ := opt2_eq_some.mp hd
      exact ⟨T, B, rfl, hT, hB⟩
    · cases hd
  · cases hd

theorem viewE_isSome_of_decodeE {st : Store} {h : Handle} {E : Expr}
    (hd : st.decodeE h = some E) : ∃ v, st.viewE? h = some v := by
  cases hv : st.viewE? h with
  | some v => exact ⟨v, rfl⟩
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd

/-- `peelPisS` on handles is `Expr.peelPis` of the decode, found or not (RedLink's
`peelPisS_isSome`, proved here without `WF`). -/
theorem peelPisS_isSome' {st : Store} :
    ∀ (n : Nat) {h : Handle} {E : Expr}, st.decodeE h = some E →
      (Red.peelPisS st n h).isSome = (Expr.peelPis n E).isSome
  | 0, h, E, _ => by simp [Red.peelPisS, Expr.peelPis]
  | n + 1, h, E, hd => by
    obtain ⟨v, hv⟩ := viewE_isSome_of_decodeE hd
    by_cases hf : ∃ t b, v = .forallE t b
    · obtain ⟨t, b, rfl⟩ := hf
      obtain ⟨T, B, rfl, -, hB⟩ := decodeE_forallE_of_view' hv hd
      simp only [Red.peelPisS, hv, Expr.peelPis]
      exact peelPisS_isSome' n hB
    · have h1 : Red.peelPisS st (n + 1) h = none := by
        simp only [Red.peelPisS, hv]
        split
        · rename_i t b hvb; exact absurd ⟨t, b, Option.some.inj hvb⟩ hf
        · rfl
      rw [h1]
      cases E with
      | forallE T B =>
        obtain ⟨t, b, hv', -⟩ := decodeE_forallE_inv hd
        rw [hv] at hv'; exact absurd ⟨t, b, Option.some.inj hv'⟩ hf
      | _ => rfl

/-- `lamBodyS` on handles is `Expr.lamBody` of the decode. -/
theorem lamBodyS_decode {st : Store} :
    ∀ (n : Nat) {h b : Handle} {E : Expr}, st.decodeE h = some E → Red.lamBodyS st n h = some b →
      st.decodeE b = some (E.lamBody n)
  | 0, h, b, E, hd, hl => by
    simp only [Red.lamBodyS, Option.some.injEq] at hl
    subst hl; cases E <;> exact hd
  | n + 1, h, b, E, hd, hl => by
    obtain ⟨v, hv⟩ := viewE_isSome_of_decodeE hd
    by_cases hf : ∃ t c, v = .lam t c
    · obtain ⟨t, c, rfl⟩ := hf
      obtain ⟨T, C, rfl, -, hC⟩ := decodeE_lam_of_view hv hd
      simp only [Red.lamBodyS, hv] at hl
      simpa only [Expr.lamBody] using lamBodyS_decode n hC hl
    · have hl' : b = h := by
        simp only [Red.lamBodyS, hv] at hl
        split at hl
        · rename_i t c hvc; exact absurd ⟨t, c, Option.some.inj hvc⟩ hf
        · exact (Option.some.inj hl).symm
        · cases hl
      subst hl'
      cases E with
      | lam T C =>
        obtain ⟨t, c, hv', -⟩ := decodeE_lam_inv hd
        rw [hv] at hv'; exact absurd ⟨t, c, Option.some.inj hv'⟩ hf
      | _ => exact hd

theorem Red.instSpineH_runs' {s₀ : RState} {args : List Handle} {t : Nat} {e : Handle}
    {argsE : List Expr} {E : Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decEs args = some argsE) (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (Red.instSpineH args t e)
      (fun st h => st.decodeE h = some (Expr.instSpine argsE t E)) := by
  rw [← Expr.instSpineC_spec]
  exact Red.instSpineH_runs hs ha he

/-- An optional handle that decodes to an optional term. -/
def OptDec (st : Store) : Option Handle → Option Expr → Prop
  | none, none => True
  | some h, some e => st.decodeE h = some e
  | _, _ => False

theorem OptDec.ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ {o : Option Handle} {oE : Option Expr}, OptDec st o oE → OptDec st' o oE
  | none, none, _ => trivial
  | some _, some _, h => decodeE_ext hx h
  | none, some _, h => h.elim
  | some _, none, h => h.elim

theorem Red.piResidualH_runs' {s₀ : RState} {e : Handle} {args : List Handle} {E : Expr}
    {argsE : List Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (ha : s₀.store.decEs args = some argsE) :
    Runs P env fe s₀ (Red.piResidualH e args) (fun st o => OptDec st o (piResidual E argsE)) := by
  refine Runs.mono (Red.piResidualH_runs hs he ha) fun st o _ h => ?_
  have hsp := Expr.piResidual_spec (e := E) (args := argsE)
  revert h hsp
  cases Expr.piResidual E argsE <;> cases piResidual E argsE <;> cases o <;>
    intro h1 h2 <;> simp_all [OptRel, OptDec, Expr.OptEr]

theorem Red.formerNeverZeroD_runs {s₀ : RState} {cvT : CValH} {us : List Handle} {cvTE : ConstantVal}
    {usL : List Level} (hs : KOKL P env fe s₀) (hc : s₀.store.decCV cvT = some cvTE)
    (hus : s₀.store.decLs us = some usL) :
    Runs P env fe s₀ (Red.formerNeverZeroD cvT us) (fun _ b => b = formerNeverZero cvTE usL) := by
  unfold Red.formerNeverZeroD Red.decCV Red.decLs
  exact Runs.readS_bind hc (Runs.readS_bind hus (Runs.pure' hs rfl))

theorem Red.zeronessNeverD_runs {s₀ : RState} {s : Handle} {sL : Level} (hs : KOKL P env fe s₀)
    (hd : s₀.store.decodeL s = some sL) :
    Runs P env fe s₀ (Red.zeronessNeverD s) (fun _ b => b = (Level.zeronessOf sL).isNever) := by
  unfold Red.zeronessNeverD Red.decL
  exact Runs.readS_bind hd (Runs.pure' hs rfl)

/-- `paramLs`: the levels `Level.param p` of the names. -/
theorem paramLs_runs : ∀ {ps : List Handle} {psN : List Name} {s₀ : RState}, KOKL P env fe s₀ →
    s₀.store.decNs ps = some psN →
    Runs P env fe s₀ (paramLs ps) (fun st hs => st.decLs hs = some (psN.map Level.param))
  | [], psN, s₀, hs, hd => by
    simp only [Store.decNs, List.mapM_nil, Option.pure_def, Option.some.injEq] at hd
    subst hd
    unfold paramLs
    exact Runs.pure' hs rfl
  | p :: ps, psN, s₀, hs, hd => by
    simp only [Store.decNs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hd
    obtain ⟨pN, hp, psN', hps, rfl⟩ := hd
    unfold paramLs
    refine Runs.bind (Red.mkL_dec_runs (v := .param p) hs
      (by simp only [Store.KidsOK, hp, Option.isSome_some])
      fun _ _ hi => mkLParam_spec hs.wf hp hi) fun h s₁ _ hs₁ hx₁ hh => ?_
    refine Runs.bind (paramLs_runs hs₁ (decNs_ext hx₁ hps)) fun hs' s₂ _ hs₂ hx₂ hhs => ?_
    refine Runs.pure' hs₂ ?_
    simp only [Store.decLs, List.mapM_cons, decodeL_ext hx₂ hh, List.map_cons]
    simp only [Store.decLs] at hhs
    simp [hhs]

/-! ## Lists of decodes -/

theorem mapM_length_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_length_some hbs]

theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {l : List α} {r : List β} :
    (a :: l).mapM f = some r ↔ ∃ b bs, f a = some b ∧ l.mapM f = some bs ∧ r = b :: bs := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨b, hb, bs, hbs, rfl⟩; exact ⟨b, bs, hb, hbs, rfl⟩
  · rintro ⟨b, bs, hb, hbs, rfl⟩; exact ⟨b, hb, bs, hbs, rfl⟩

theorem mapM_append_some {α β : Type} {f : α → Option β} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β}, l₁.mapM f = some r₁ → l₂.mapM f = some r₂ →
      (l₁ ++ l₂).mapM f = some (r₁ ++ r₂)
  | [], l₂, r₁, r₂, h₁, h₂ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h₁; subst h₁; simpa using h₂
  | a :: l₁, l₂, r₁, r₂, h₁, h₂ => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some.mp h₁
    exact mapM_cons_some.mpr ⟨b, bs ++ r₂, hb, mapM_append_some hbs h₂, rfl⟩

theorem mapM_take_some {α β : Type} {f : α → Option β} :
    ∀ (n : Nat) {l : List α} {r : List β}, l.mapM f = some r → (l.take n).mapM f = some (r.take n)
  | 0, l, r, _ => by simp
  | n + 1, [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | n + 1, a :: l, r, h => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some.mp h
    simp only [List.take_succ_cons]
    exact mapM_cons_some.mpr ⟨b, bs.take n, hb, mapM_take_some n hbs, rfl⟩

theorem mapM_drop_some {α β : Type} {f : α → Option β} :
    ∀ (n : Nat) {l : List α} {r : List β}, l.mapM f = some r → (l.drop n).mapM f = some (r.drop n)
  | 0, l, r, h => by simpa using h
  | n + 1, [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | n + 1, a :: l, r, h => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some.mp h
    simp only [List.drop_succ_cons]
    exact mapM_drop_some n hbs

/-- `DecL` (IotaLinkBase) is the list decode `decEs`. -/
theorem decL_iff {st : Store} : ∀ {hs : List Handle} {es : List Expr},
    DecL st hs es ↔ st.decEs hs = some es
  | [], [] => by simp [DecL, Store.decEs]
  | [], _ :: _ => by simp [DecL, Store.decEs]
  | _ :: _, [] => by
    simp only [DecL, List.map_cons, List.map_nil, reduceCtorEq, false_iff]
    intro h; have := mapM_length_some h; simp at this
  | h :: hs, e :: es => by
    have ih := decL_iff (st := st) (hs := hs) (es := es)
    simp only [DecL, Store.decEs, List.map_cons, List.cons.injEq] at ih ⊢
    rw [ih, mapM_cons_some]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨e, es, h1, h2, rfl⟩
    · rintro ⟨b, bs, h1, h2, h3⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj h3
      exact ⟨h1, h2⟩

/-- `ArgsDec` (InstRevLink) of a list's array. -/
theorem argsDec_of_decEs' {st : Store} {hs : List Handle} {es : List Expr}
    (h : st.decEs hs = some es) : ArgsDec st hs.toArray es.toArray := argsDec_of_decEs h

/-! ## Records -/

theorem decCV_iff {st : Store} {cv : CValH} {v : ConstantVal} :
    st.decCV cv = some v ↔
      st.decodeN cv.name = some v.name ∧ st.decNs cv.lps = some v.levelParams ∧
        st.decodeE cv.type = some v.type := by
  obtain ⟨n, ps, t⟩ := v
  simp only [Store.decCV]
  constructor
  · intro h
    rcases h1 : st.decodeN cv.name with _ | a <;> rcases h2 : st.decNs cv.lps with _ | b <;>
      rcases h3 : st.decodeE cv.type with _ | c <;> simp_all
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]

theorem decCV_lps_length {st : Store} {cv : CValH} {v : ConstantVal} (h : st.decCV cv = some v) :
    v.levelParams.length = cv.lps.length :=
  mapM_length_some (decCV_iff.mp h).2.1

theorem decCI_some {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    match c, ci with
    | .axiomInfo v, .axiomInfo v' => st.decCV v = some v'
    | .defnInfo v x hh, .defnInfo v' x' hh' => st.decCV v = some v' ∧ st.decodeE x = some x' ∧ hh = hh'
    | .thmInfo v, .thmInfo v' => st.decCV v = some v'
    | .indInfo v k, .indInfo v' k' => st.decCV v = some v' ∧ st.decCaps k = some k'
    | .ctorInfo v a b T, .ctorInfo v' a' b' T' =>
      st.decCV v = some v' ∧ a = a' ∧ b = b' ∧ st.decodeN T = some T'
    | .recInfo v a b k rs, .recInfo v' a' b' k' rs' =>
      st.decCV v = some v' ∧ a = a' ∧ b = b' ∧ k = k' ∧ rs.mapM st.decRule = some rs'
    | _, _ => False := by
  cases c <;> simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  · obtain ⟨a, ha, rfl⟩ := h; exact ha
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨ha, hb, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := h; exact ha
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨ha, hb⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨ha, rfl, rfl, hb⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨ha, rfl, rfl, rfl, hb⟩

theorem decCaps_some {st : Store} {c : IndCapsH} {cE : IndCaps} (h : st.decCaps c = some cE) :
    c.eta = cE.eta ∧ c.nparams = cE.nparams ∧ c.nIdx = cE.nIdx ∧ c.neverZero = cE.neverZero := by
  simp only [Store.decCaps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, -, b, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem decRule_iff {st : Store} {r : RecRuleH} {rE : RecRule} :
    st.decRule r = some rE ↔ st.decodeN r.ctor = some rE.ctor ∧ r.nfields = rE.nfields ∧
      st.decFire r.fire = some rE.fire ∧ st.decodeE r.rhs = some rE.rhs := by
  obtain ⟨c, n, f, x⟩ := rE
  simp only [Store.decRule]
  constructor
  · intro h
    rcases h1 : st.decodeN r.ctor with _ | a <;> rcases h2 : st.decFire r.fire with _ | b <;>
      rcases h3 : st.decodeE r.rhs with _ | e <;> simp_all
  · rintro ⟨h1, rfl, h2, h3⟩
    simp [h1, h2, h3]

/-! ## The view's lookups -/

/-- Every record the view finds decodes. -/
theorem findV_dec {s : RState} (hs : KOK P env fe s) {n : Handle} {c : CInfoH}
    (hc : fe.findV s.store n = some c) : ∃ ci, s.store.decCI c = some ci := by
  have hd := hs.view.decode
  simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hd
  obtain ⟨envb, -, os, hos, -⟩ := hd
  unfold EnvV.findV at hc
  split at hc
  · rename_i c' hc'
    cases hc
    exact Option.isSome_iff_exists.mp (EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hc'))
  · exact (EnvOK.findH_dec hs.base hc).2

/-- A record the view finds by a decoded name is con-leche's `find?` of the name. -/
theorem findV_find {s : RState} (hs : KOK P env fe s) {n : Handle} {N : Name}
    (hn : s.store.decodeN n = some N) {c : CInfoH} (hc : fe.findV s.store n = some c) :
    ∃ ci, s.store.decCI c = some ci ∧ env.find? N = some ci := by
  obtain ⟨ci, hci⟩ := findV_dec hs hc
  have hf := hs.view.find n N hn
  rw [hc, Option.bind_some, hci] at hf
  exact ⟨ci, hci, hf.symm⟩

theorem findV_none {s : RState} (hs : KOK P env fe s) {n : Handle} {N : Name}
    (hn : s.store.decodeN n = some N) (hc : fe.findV s.store n = none) : env.find? N = none := by
  have hf := hs.view.find n N hn
  rw [hc] at hf
  exact hf.symm

/-- The record of the stored recursor (the hypotheses of `iotaRecH_sim`). -/
theorem findV_rec {s : RState} (hs : KOK P env fe s) {c : Handle} {cN : Name}
    (hc : s.store.decodeN c = some cN) {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} (hfc : fe.findV s.store c = some (.recInfo cv mI rP isK rules)) :
    ∃ cvE rulesE, s.store.decCV cv = some cvE ∧ rules.mapM s.store.decRule = some rulesE ∧
      env.find? cN = some (.recInfo cvE mI rP isK rulesE) := by
  obtain ⟨ci, hci, hf⟩ := findV_find hs hc hfc
  have h := decCI_some hci
  cases ci with
  | recInfo v a b k rs =>
    obtain ⟨h1, rfl, rfl, rfl, h5⟩ := h
    exact ⟨v, rs, h1, h5, hf⟩
  | _ => exact h.elim

/-- A rule found by a constructor's handle, against the decoded rules. -/
def RuleRel (st : Store) : Option RecRuleH → Option RecRule → Prop
  | none, none => True
  | some r, some rE => st.decRule r = some rE
  | _, _ => False

theorem find_rule_rel {st : Store} (hwf : st.WF) {cj : Handle} {cjN : Name}
    (hcj : st.decodeN cj = some cjN) :
    ∀ {rules : List RecRuleH} {rulesE : List RecRule}, rules.mapM st.decRule = some rulesE →
      RuleRel st (rules.find? (fun r' => r'.ctor == cj)) (rulesE.find? (fun r' => r'.ctor == cjN))
  | [], rulesE, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | r :: rs, rulesE, h => by
    obtain ⟨rE, rsE, hr, hrs, rfl⟩ := mapM_cons_some.mp h
    have hb : (rE.ctor == cjN) = (r.ctor == cj) := beq_decodeN hwf (decRule_iff.mp hr).1 hcj
    simp only [List.find?_cons, hb]
    cases (r.ctor == cj)
    · exact find_rule_rel hwf hcj hrs
    · exact hr

theorem decFire_lvls {st : Store} {f : RecRuleFireH} {fE : RecRuleFire}
    (h : st.decFire f = some fE) :
    match f, fE with
    | .plain, .plain => True
    | .nested lv ps, .nested lv' ps' => st.decLs lv = some lv' ∧ st.decEs ps = some ps'
    | .levels lv, .levels lv' => st.decLs lv = some lv'
    | _, _ => False := by
  cases f <;> simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  · subst h; trivial
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨ha, hb⟩
  · obtain ⟨a, ha, rfl⟩ := h; exact ha

theorem recFireLevelCountH_eq {st : Store} {rl : RecRuleH} {rlE : RecRule}
    (h : st.decRule rl = some rlE) {ps : List Handle} {psN : List Name}
    (hp : st.decNs ps = some psN) : recFireLevelCountH rl ps = recFireLevelCount rlE psN := by
  have hf₀ := (decRule_iff.mp h).2.2.1
  unfold recFireLevelCountH recFireLevelCount
  generalize rl.fire = f at hf₀ ⊢
  generalize rlE.fire = fE at hf₀ ⊢
  have hf := decFire_lvls hf₀
  cases f <;> cases fE <;> simp only at hf ⊢
  · exact (mapM_length_some hp).symm
  · exact (mapM_length_some hf.1).symm
  · exact (mapM_length_some hf).symm

/-- A family found by a constructor's `induct`, against the decoded family. -/
def FamRel (st : Store) : Option (CValH × IndCapsH) → Option (ConstantVal × IndCaps) → Prop
  | none, none => True
  | some (cv, c), some (cvE, cE) => st.decCV cv = some cvE ∧ st.decCaps c = some cE
  | _, _ => False

theorem ctorFamilyH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {T : Handle} {TN : Name}
    (hT : s₀.store.decodeN T = some TN) :
    Runs P env fe s₀ (ctorFamilyH fe T) (fun st o => FamRel st o (ctorFamily env.find? TN)) := by
  unfold ctorFamilyH
  refine Runs.det_bind (a := fe.findV s₀.store T)
    (fun a' s₁ h => by obtain ⟨h1, h2⟩ := Red.findC_ok.mp h; exact ⟨h1, h2⟩) ?_
  cases hc : fe.findV s₀.store T with
  | none =>
    have hn := findV_none hs.toKOK hT hc
    refine Runs.pure' hs ?_
    simp only [ctorFamily, hn]; trivial
  | some c =>
    obtain ⟨ci, hci, hf⟩ := findV_find hs.toKOK hT hc
    have h := decCI_some hci
    cases c <;> cases ci <;> simp only at h <;>
      first
        | (refine Runs.pure' hs ?_; simp only [ctorFamily, hf]; trivial)
        | (refine Runs.pure' hs ?_; simp only [ctorFamily, hf]; exact h)

theorem iotaNoCertH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {T : Handle} {TN : Name}
    (hT : s₀.store.decodeN T = some TN) (isK : Bool) (n : Nat) :
    Runs P env fe s₀ (iotaNoCertH fe isK T n) (fun _ b => b = iotaNoCert env.find? isK TN n) := by
  unfold iotaNoCertH
  refine Runs.ite (fun hK => ?_) (fun hK => ?_)
  · refine Runs.pure' hs ?_
    simp [iotaNoCert, hK]
  · refine Runs.bind (ctorFamilyH_runs hs hT) fun o s₁ _ hs₁ _ ho => ?_
    simp only [Bool.not_eq_true] at hK
    revert ho
    cases o with
    | none =>
      intro ho
      cases hfam : ctorFamily env.find? TN with
      | none => exact Runs.pure' hs₁ (by simp [iotaNoCert, hK, hfam])
      | some _ => rw [hfam] at ho; exact ho.elim
    | some p =>
      obtain ⟨cvT, caps⟩ := p
      intro ho
      cases hfam : ctorFamily env.find? TN with
      | none => rw [hfam] at ho; exact ho.elim
      | some q =>
        obtain ⟨cvTE, capsE⟩ := q
        rw [hfam] at ho
        obtain ⟨h1, h2⟩ := ho
        refine Runs.pure' hs₁ ?_
        simp only [iotaNoCert, hK, hfam, Bool.false_or, (decCaps_some h2).2.2.2,
          decCV_lps_length h1]

/-! ## The parts of the ι step -/

variable {eager : Bool} {k : KnotH}

theorem ex_bind_ok {α β : Type} {x : CheckM α} {f : α → CheckM β} {a : α} (h : x = .ok a) :
    (x >>= f) = f a := by rw [h]; rfl

theorem allWS_of_allWSc {d : Nat} {es : List Expr} (h : AllWSc d es) : Cached.AllWS d es := h

theorem allWSc_of_allWS {d : Nat} {es : List Expr} (h : Cached.AllWS d es) : AllWSc d es := h

theorem ctorFamily_some {find? : Name → Option ConstantInfo} {T : Name} {cvT : ConstantVal}
    {caps : IndCaps} (h : ctorFamily find? T = some (cvT, caps)) :
    find? T = some (.indInfo cvT caps) := by
  unfold ctorFamily at h
  split at h
  · cases h; assumption
  · cases h

/-- con-leche `formerNeverZeroC_spec` on handles. -/
theorem formerNeverZeroH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat}
    (hs : KOKL P env fe s₀) {cvT : CValH} {caps : IndCapsH} {cvTE : ConstantVal} {capsE : IndCaps}
    (hcv : s₀.store.decCV cvT = some cvTE) (hcaps : s₀.store.decCaps caps = some capsE)
    (hcl : cvTE.type.hasFvar = false) {us : List Handle} {usL : List Level}
    (hus : s₀.store.decLs us = some usL) :
    Runs P env fe s₀ (formerNeverZeroH fe eager k d cvT caps us)
      (fun _ b => formerNeverZeroAt (pureFns .verified eager env).whnf cvTE capsE usL = .ok b) := by
  obtain ⟨-, hlps, hty⟩ := decCV_iff.mp hcv
  unfold formerNeverZeroH
  refine Runs.bind (runsA_iff.mp (formerResSortH_sim hs hty)) fun o s₁ _ hs₁ hx₁ ho => ?_
  cases hr : formerResSort cvTE.type with
  | some l =>
    rw [hr] at ho
    cases o with
    | none => exact ho.elim
    | some sh =>
      refine Runs.bind (runsA_iff.mp (Red.substLH_runsA hs₁ (decNs_ext hx₁ hlps) (decLs_ext hx₁ hus) ho))
        fun s' s₂ _ hs₂ _ hd₂ => ?_
      refine Runs.mono (Red.zeronessNeverD_runs hs₂ hd₂) ?_
      intro st b _ hb; subst hb
      have hz : formerZ cvTE = Level.zeronessOf l := by
        show (match formerResSort cvTE.type with
          | some s => Level.zeronessOf s
          | none => .ifAllZero []) = _
        rw [hr]
      have hn : formerNeverZero cvTE usL =
          (Level.zeronessOf (l.subst cvTE.levelParams usL)).isNever := by
        show (Level.substPW cvTE.levelParams usL (formerZ cvTE)).isNever = _
        rw [hz, Level.zeronessOf_subst]
      simp only [formerNeverZeroAt, hr]; rw [hn]; rfl
  | none =>
    rw [hr] at ho
    cases o with
    | some _ => exact ho.elim
    | none =>
      refine Runs.bind (Red.instLPH_runs hs₁ (decNs_ext hx₁ hlps) (decLs_ext hx₁ hus)
        (decodeE_ext hx₁ hty)) fun ty s₂ _ hs₂ _ hty' => ?_
      have hclo : (cvTE.type.instantiateLevelParams cvTE.levelParams usL).hasFvar = false := by rw [Expr.hasFvar_instantiateLevelParams]; exact hcl
      refine Runs.bind (runsA_iff.mp (formerSortLoopH_sim henv hk (caps.nparams + caps.nIdx) d ty _ s₂
        hs₂ hty' (Expr.WScoped.of_not_hasFvar hclo))) fun o s₃ _ hs₃ _ ho => ?_
      obtain ⟨oL, hoL, hloop⟩ := ho
      rw [formerSortLoop_closed (RenLaw.pure henv) d _ hclo] at hloop
      obtain ⟨-, hnp, hni, -⟩ := decCaps_some hcaps
      rw [hnp, hni] at hloop
      cases o with
      | some sh =>
        cases oL with
        | none => exact hoL.elim
        | some l =>
          refine Runs.mono (Red.zeronessNeverD_runs hs₃ hoL) ?_
          intro st b _ hb; subst hb
          simp only [formerNeverZeroAt, hr, ex_bind_ok hloop]; rfl
      | none =>
        cases oL with
        | some _ => exact hoL.elim
        | none =>
          exact Runs.pure' hs₃ (by simp only [formerNeverZeroAt, hr, ex_bind_ok hloop]; rfl)

/-- con-leche `iotaCase3C_spec` on handles. -/
theorem iotaCase3H_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat}
    (hs : KOKL P env fe s₀) {induct : Handle} {inductN : Name}
    (hT : s₀.store.decodeN induct = some inductN) (isK : Bool) {us : List Handle}
    {usL : List Level} (hus : s₀.store.decLs us = some usL) :
    Runs P env fe s₀ (iotaCase3H fe eager k d isK induct us)
      (fun _ b => iotaCase3At (pureFns .verified eager env).whnf env.find? isK inductN usL = .ok b) := by
  unfold iotaCase3H
  refine Runs.ite (fun hK => Runs.pure' hs (by simp only [iotaCase3At, hK]; rfl)) (fun hK => ?_)
  refine Runs.bind (ctorFamilyH_runs hs hT) fun o s₁ _ hs₁ hx₁ ho => ?_
  simp only [Bool.not_eq_true] at hK
  cases hfam : ctorFamily env.find? inductN with
  | none =>
    rw [hfam] at ho
    cases o with
    | some _ => exact ho.elim
    | none => exact Runs.pure' hs₁ (by simp only [iotaCase3At, hK, hfam]; rfl)
  | some q =>
    obtain ⟨cvTE, capsE⟩ := q
    rw [hfam] at ho
    cases o with
    | none => exact ho.elim
    | some p =>
      obtain ⟨cvT, caps⟩ := p
      obtain ⟨h1, h2⟩ := ho
      have hlen : (cvT.lps.length == us.length) = (cvTE.levelParams.length == usL.length) := by
        rw [decCV_lps_length h1, mapM_length_some hus]
      simp only
      refine Runs.ite (fun hc => ?_) (fun hc => ?_)
      · refine Runs.bind (formerNeverZeroH_runs henv hk hs₁ h1 h2
          (Cached.EnvWF.indTy_closed henv (ctorFamily_some hfam)) (decLs_ext hx₁ hus))
          fun nz s₂ _ hs₂ _ hnz => ?_
        refine Runs.pure' hs₂ ?_
        have hc' : (cvTE.levelParams.length == usL.length) = true := by rw [← hlen]; exact hc
        simp only [iotaCase3At, hK, hfam, hc', ite_true, ex_bind_ok hnz, Bool.false_eq_true]; rfl
      · refine Runs.pure' hs₁ ?_
        have hc' : ¬ (cvTE.levelParams.length == usL.length) = true := by rw [← hlen]; exact hc
        simp only [iotaCase3At, hK, hfam, hc', Bool.false_eq_true]; rfl

/-- con-leche `pinArgsC_spec` on handles. -/
theorem pinArgsH_runs {lps us args : List Handle} {lpsN : List Name} {usL : List Level}
    {argsE : List Expr} (t : Nat) :
    ∀ {ps : List Handle} {psE : List Expr} {s₀ : RState}, KOKL P env fe s₀ →
      s₀.store.decNs lps = some lpsN → s₀.store.decLs us = some usL →
      s₀.store.decEs args = some argsE → s₀.store.decEs ps = some psE →
      Runs P env fe s₀ (pinArgsH lps us args t ps)
        (fun st rs => st.decEs rs = some (psE.map (Cached.pinInst lpsN usL argsE t)))
  | [], psE, s₀, hs, _, _, _, hp => by
    simp only [Store.decEs, List.mapM_nil, Option.pure_def, Option.some.injEq] at hp
    subst hp
    unfold pinArgsH
    exact Runs.pure' hs rfl
  | p :: ps, psE, s₀, hs, hl, hu, ha, hp => by
    obtain ⟨pE, psE', hpE, hps, rfl⟩ := mapM_cons_some.mp hp
    unfold pinArgsH
    refine Runs.bind (Red.instLPH_runs hs hl hu hpE) fun pi s₁ _ hs₁ hx₁ hpi => ?_
    refine Runs.bind (Red.instSpineH_runs' (t := t) hs₁ (decEs_ext hx₁ ha) hpi)
      fun r s₂ _ hs₂ hx₂ hr => ?_
    have hx₁₂ := hx₁.trans hx₂
    refine Runs.bind (pinArgsH_runs t hs₂ (decNs_ext hx₁₂ hl) (decLs_ext hx₁₂ hu)
      (decEs_ext hx₁₂ ha) (decEs_ext hx₁₂ hps)) fun rs s₃ _ hs₃ hx₃ hrs => ?_
    refine Runs.pure' hs₃ ?_
    show (r :: rs).mapM _ = _
    exact mapM_cons_some.mpr ⟨_, _, decodeE_ext hx₃ hr, hrs, rfl⟩

/-- con-leche `iotaCertsFullCAux_spec` on handles (fuel `n` bounds the
recursion's measure). -/
theorem iotaCertsFullHAux_runs (hk : KnotSpec P env fe eager k) {d : Nat} :
    ∀ (n : Nat) (args : List Handle) (ty : Handle) (acc : List Handle) {argsE : List Expr}
      {tyE : Expr} {accE : List Expr} {s₀ : RState},
      2 * args.length + acc.length ≤ n →
      KOKL P env fe s₀ → s₀.store.decodeE ty = some tyE → s₀.store.decEs acc = some accE →
      s₀.store.decEs args = some argsE →
      Expr.WScoped d (tyE.instantiateList accE) → Cached.AllWS d argsE →
      Runs P env fe s₀ (iotaCertsFullHAux fe eager k d ty acc args)
        (fun _ b => iotaCertsFull (pureFns .verified eager env) env d (tyE.instantiateList accE)
          argsE = .ok b) := by
  intro n
  induction n with
  | zero =>
    intro args ty acc argsE tyE accE s₀ hn hs hty hacc hargs hw hwa
    have hnil : args = [] := by cases args <;> simp_all
    subst hnil
    simp only [Store.decEs, List.mapM_nil, Option.pure_def, Option.some.injEq] at hargs
    subst hargs
    rw [iotaCertsFullHAux.eq_def]
    exact Runs.pure' hs (by rw [iotaCertsFull.eq_1]; rfl)
  | succ n ih =>
    intro args ty acc argsE tyE accE s₀ hn hs hty hacc hargs hw hwa
    cases args with
    | nil =>
      simp only [Store.decEs, List.mapM_nil, Option.pure_def, Option.some.injEq] at hargs
      subst hargs
      rw [iotaCertsFullHAux.eq_def]
      exact Runs.pure' hs (by rw [iotaCertsFull.eq_1]; rfl)
    | cons arg rest =>
      obtain ⟨argE, restE, harg, hrest, rfl⟩ := mapM_cons_some.mp hargs
      have hwarg : Expr.WScoped d argE := hwa argE List.mem_cons_self
      have hwrest : Cached.AllWS d restE := fun x hx => hwa x (List.mem_cons_of_mem _ hx)
      obtain ⟨v, hv⟩ := viewE_isSome_of_decodeE hty
      rw [iotaCertsFullHAux.eq_def]
      simp only
      refine Runs.det_bind (a := v) (fun a' s₁ h => by
        obtain ⟨h1, h2⟩ := Red.view_ok.mp h
        rw [hv] at h1; exact ⟨(Option.some.inj h1).symm, h2⟩) ?_
      rw [Cached.iotaCertsFull_instList_cons]
      by_cases hfa : ∃ dom body, v = .forallE dom body
      · obtain ⟨dom, body, rfl⟩ := hfa
        obtain ⟨domE, bodyE, rfl, hdom, hbody⟩ := decodeE_forallE_of_view' hv hty
        simp only [Expr.instantiateList] at hw
        simp only [Expr.WScoped] at hw
        obtain ⟨hwdom, hwbody⟩ := hw
        simp only
        refine Runs.bind (instListH_runs_decEs (d := 0) hs hdom hacc) fun dom' s₁ _ hs₁ hx₁ hdom' => ?_
        refine Runs.bind (KnotSpec.infer_runs hk hs₁ (decodeE_ext hx₁ harg) hwarg)
          fun ta s₂ _ hs₂ hx₂ hta => ?_
        obtain ⟨taE, htaE, hwta, hinf⟩ := hta
        refine Runs.bind (KnotSpec.defeq_runs hk hs₂ htaE (decodeE_ext hx₂ hdom') hwta hwdom)
          fun c s₃ _ hs₃ hx₃ hc => ?_
        have hc' : isDefEqCore .verified eager env d taE (domE.instantiateList accE) = .ok c := hc
        refine Runs.ite (fun hcc => ?_) (fun hcc => ?_)
        · have hx := (hx₁.trans hx₂).trans hx₃
          have hacc' : s₃.store.decEs (arg :: acc) = some (argE :: accE) :=
            mapM_cons_some.mpr ⟨_, _, decodeE_ext hx harg, decEs_ext hx hacc, rfl⟩
          have hwb : Expr.WScoped d (bodyE.instantiateList (argE :: accE)) := by
            rw [Expr.instantiateList_cons]
            exact Expr.WScoped.instantiate1_gen hwarg 0 hwbody
          refine Runs.mono (ih rest body (arg :: acc) (by simp at hn ⊢; lia) hs₃ (decodeE_ext hx hbody)
            hacc' (decEs_ext hx (hrest : s₀.store.decEs rest = some restE)) hwb hwrest) ?_
          intro st b _ hb
          show (inferTypeCore .verified eager env d argE >>= _) = _
          rw [ex_bind_ok hinf]
          show (isDefEqCore .verified eager env d taE (domE.instantiateList accE) >>= _) = _
          rw [ex_bind_ok hc']
          simp only [hcc, ite_true]
          exact hb
        · refine Runs.pure' hs₃ ?_
          show (inferTypeCore .verified eager env d argE >>= _) = _
          rw [ex_bind_ok hinf]
          show (isDefEqCore .verified eager env d taE (domE.instantiateList accE) >>= _) = _
          rw [ex_bind_ok hc']
          simp only [Bool.not_eq_true] at hcc
          simp only [hcc, Bool.false_eq_true, ite_false]; rfl
      · by_cases hbv : ∃ i, v = .bvar i
        · obtain ⟨i, rfl⟩ := hbv
          have htyE : tyE = .bvar i := by
            rw [decodeE_of_view hs.wf hv] at hty; exact (Option.some.inj hty).symm
          subst htyE
          simp only
          cases acc with
          | nil =>
            simp only [Store.decEs, List.mapM_nil, Option.pure_def, Option.some.injEq] at hacc
            subst hacc
            exact Runs.pure' hs rfl
          | cons a as =>
            obtain ⟨aE, asE, -, -, rfl⟩ := mapM_cons_some.mp hacc
            simp only
            refine Runs.bind (instListH_runs_decEs (d := 0) hs hty hacc) fun ty' s₁ _ hs₁ hx₁ hty' => ?_
            have hw' : Expr.WScoped d (((Expr.bvar i).instantiateList (aE :: asE)).instantiateList []) := by
              rw [Expr.instantiateList_nil]; exact hw
            refine Runs.mono (ih (arg :: rest) ty' [] (by simp at hn ⊢; lia) hs₁ hty' rfl
              (decEs_ext hx₁ hargs) hw' hwa) ?_
            intro st b _ hb
            simpa only [List.reverse_nil, Expr.instantiateList_nil] using hb
        · have hnf : ∀ dom body, v ≠ .forallE dom body := fun a b h => hfa ⟨a, b, h⟩
          have hnb : ∀ i, v ≠ .bvar i := fun i h => hbv ⟨i, h⟩
          have hst : (match v with
              | .forallE _ _ => (pure true : RM Bool) | .bvar _ => pure true | _ => pure false) = pure false := by
            cases v <;> first | rfl | exact absurd rfl (hnf _ _) | exact absurd rfl (hnb _)
          cases tyE with
          | forallE T B =>
            obtain ⟨t, b, hv', -⟩ := decodeE_forallE_inv hty
            rw [hv] at hv'; exact absurd (Option.some.inj hv') (hnf t b)
          | bvar i =>
            have hv' := decodeE_bvar_inv hty
            rw [hv] at hv'; exact absurd (Option.some.inj hv') (hnb i)
          | _ =>
            cases v <;> first
              | exact absurd rfl (hnf _ _)
              | exact absurd rfl (hnb _)
              | exact Runs.pure' hs rfl

/-- con-leche `iotaIndexOkC_spec` on handles. -/
theorem iotaIndexOkH_runs (hk : KnotSpec P env fe eager k) {d mI rP cnP : Nat} {s₀ : RState}
    (hs : KOKL P env fe s₀) {ty : Handle} {tyE : Expr} (hty : s₀.store.decodeE ty = some tyE)
    (hwty : Expr.WScoped d tyE) {margs idx : List Handle} {margsE idxE : List Expr}
    (hm : s₀.store.decEs margs = some margsE) (hi : s₀.store.decEs idx = some idxE)
    (hwm : Cached.AllWS d margsE) (hwi : Cached.AllWS d idxE) :
    Runs P env fe s₀ (iotaIndexOkH fe eager k d mI rP cnP ty margs idx)
      (fun _ b => iotaIndexOk (pureFns .verified eager env) env d mI rP cnP tyE margsE idxE = .ok b) := by
  unfold iotaIndexOkH
  refine Runs.ite (fun he => Runs.pure' hs (by simp only [iotaIndexOk, he, ite_true]; rfl))
    (fun he => ?_)
  refine Runs.bind (Red.piResidualH_runs' hs hty hm) fun o s₁ _ hs₁ hx₁ ho => ?_
  cases hp : piResidual tyE margsE with
  | none =>
    rw [hp] at ho
    cases o with
    | some _ => exact ho.elim
    | none => exact Runs.pure' hs₁ (by simp only [iotaIndexOk, he, hp, ite_false]; rfl)
  | some resE =>
    rw [hp] at ho
    cases o with
    | none => exact ho.elim
    | some res =>
      have hwres : Expr.WScoped d resE := piResidual_WScoped hp hwty hwm
      simp only
      refine Runs.bind_read (fun a s₂ h => (Red.appArgs_ok.mp h).2) fun l hl => ?_
      obtain ⟨hl', -⟩ := Red.appArgs_ok.mp hl
      obtain ⟨hs', rfl, hdec⟩ := appArgsAccS_decode ho hl'
      rw [List.append_nil]
      have hwa : Cached.AllWS d resE.getAppArgs := Cached.allWS_getAppArgs hwres
      refine Runs.mono (runsA_iff.mp (defEqListH_sim hk (hs'.drop cnP) idx (resE.getAppArgs.drop cnP)
        idxE s₁ hs₁ (decL_iff.mpr (mapM_drop_some cnP hdec)) (decL_iff.mpr (decEs_ext hx₁ hi))
        (allWSc_of_allWS (Cached.AllWS.drop hwa cnP)) (allWSc_of_allWS hwi))) ?_
      intro st b _ hb
      simp only [iotaIndexOk, he, hp, ite_false]
      exact hb

/-! ## The miss paths of the two stored-constant caches -/

theorem decLs_of_decodeLList {st : Store} :
    ∀ {hs : List Handle} {us : List Level}, st.decodeLList hs = some us → st.decLs hs = some us
  | [], us, h => by
    simp only [Store.decodeLList, Option.some.injEq] at h; subst h; rfl
  | x :: hs, us, h => by
    simp only [Store.decodeLList] at h
    cases hb : st.decodeL x with
    | none => rw [hb] at h; cases h
    | some b =>
      cases hbs : st.decodeLList hs with
      | none => rw [hb, hbs] at h; cases h
      | some bs =>
        rw [hb, hbs] at h
        simp only [opt2, Option.some.injEq] at h
        subst h
        have := decLs_of_decodeLList (st := st) hbs
        simp only [Store.decLs] at this
        simp only [Store.decLs, List.mapM_cons, hb, this]
        rfl

theorem decCI_cv' {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    st.decCV c.cv = some ci.toConstantVal := by
  have hs := decCI_some h
  cases c <;> cases ci <;> simp only at hs <;> first | exact hs | exact hs.1

/-- `lsView` of a level-list node that decodes, followed by `g`. -/
theorem Runs.lsView_bind {β : Type} {s₀ : RState} {h : Handle} {us : List Level}
    {g : List Handle → RM β} {R : Store → β → Prop} (hd : s₀.store.decodeLs h = some us)
    (hg : ∀ hs, s₀.store.decLs hs = some us → Runs P env fe s₀ (g hs) R) :
    Runs P env fe s₀ (Red.lsView h >>= g) R := by
  obtain ⟨hs, hv, -, hdl⟩ := decodeLs_inv hd
  unfold Red.lsView
  exact Runs.readS_bind hv (hg hs (decLs_of_decodeLList hdl))

/-- `findC` followed by `g`: the answer is the view's. -/
theorem Runs.findC_bind {β : Type} {s₀ : RState} {n : Handle} {g : Option CInfoH → RM β}
    {R : Store → β → Prop} (hg : Runs P env fe s₀ (g (fe.findV s₀.store n)) R) :
    Runs P env fe s₀ (Red.findC fe n >>= g) R :=
  Runs.det_bind (fun a' s₁ h => Red.findC_ok.mp h) hg

/-- The miss path of the constant-type cache: the constant's type at the node's levels. -/
theorem constTyCompute_runs {s₀ : RState} (hs : KOKL P env fe s₀) {kh : Handle} {n : Name}
    {us : List Level} (hk : s₀.store.decodeE kh = some (.const n us)) :
    Runs P env fe s₀ (constTyCompute fe kh) (fun st r => ∃ ci, env.find? n = some ci ∧
      st.decodeE r = some (ci.toConstantVal.type.instantiateLevelParams
        ci.toConstantVal.levelParams us)) := by
  obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hk
  unfold constTyCompute
  refine Runs.det_bind (a := .const nh ush) (fun a' s₁ h => by
    obtain ⟨h1, h2⟩ := Red.view_ok.mp h
    rw [hv] at h1; exact ⟨(Option.some.inj h1).symm, h2⟩) ?_
  simp only
  refine Runs.findC_bind ?_
  cases hf : fe.findV s₀.store nh with
  | none => exact Runs.throw'
  | some ci =>
    obtain ⟨ciE, hci, hfind⟩ := findV_find hs.toKOK hn hf
    simp only
    refine Runs.lsView_bind hus fun hsL hdL => ?_
    obtain ⟨-, hlps, hty⟩ := decCV_iff.mp (decCI_cv' hci)
    refine Runs.mono (Red.instLPH_runs hs hlps hdL hty) ?_
    intro st h _ hh
    exact ⟨ciE, hfind, hh⟩

/-- The miss path of the rule-body cache: the rule's body at the levels. -/
theorem ruleBodyCompute_runs {s₀ : RState} (hs : KOKL P env fe s₀) {c j ls : Handle} {nc nj : Name}
    {us : List Level} (hcn : s₀.store.decodeN c = some nc) (hjn : s₀.store.decodeN j = some nj)
    (hls : s₀.store.decodeLs ls = some us) :
    Runs P env fe s₀ (ruleBodyCompute fe (c, j, ls)) (fun st r => ∃ cv mI rP isK rules rl,
      env.find? nc = some (.recInfo cv mI rP isK rules) ∧
      rules.find? (fun r' => r'.ctor == nj) = some rl ∧
      st.decodeE r = some ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams
        cv.levelParams us)) := by
  unfold ruleBodyCompute
  simp only
  refine Runs.findC_bind ?_
  split
  · rename_i cv mI rP isK rules hf
    obtain ⟨cvE, rulesE, hcv, hrules, hfind⟩ := findV_rec hs.toKOK hcn hf
    have hrel := find_rule_rel hs.wf hjn hrules
    split
    · rename_i rl hrl
      rw [hrl] at hrel
      cases hrlE : rulesE.find? (fun r' => r'.ctor == nj) with
      | none => rw [hrlE] at hrel; exact hrel.elim
      | some rlE =>
        rw [hrlE] at hrel
        obtain ⟨-, hnf, -, hrhs⟩ := decRule_iff.mp hrel
        refine Runs.bind_read (fun a s₂ h => (Red.readS_ok.mp h).2) fun b hb => ?_
        have hb' := (Red.readS_ok.mp hb).1
        have hbd := lamBodyS_decode (rP + rl.nfields) hrhs hb'
        rw [hnf] at hbd
        refine Runs.lsView_bind hls fun hsL hdL => ?_
        obtain ⟨-, hlps, -⟩ := decCV_iff.mp hcv
        refine Runs.mono (Red.instLPH_runs hs hlps hdL hbd) ?_
        intro st h _ hh
        exact ⟨cvE, mI, rP, isK, rulesE, rlE, hfind, hrlE, hh⟩
    · exact Runs.throw'
  · exact Runs.throw'

/-- The miss path of the constant-type cache meets the cache's contract. -/
theorem constTyCompute_spec : ConstTySpec P env fe (constTyCompute fe) :=
  fun _ _ _ _ hs hk => triple_iff_run.mpr (constTyCompute_runs hs hk)

/-- The miss path of the rule-body cache meets the cache's contract. -/
theorem ruleBodyCompute_spec : RuleBodySpec P env fe (ruleBodyCompute fe) :=
  fun _ _ _ _ _ _ _ hs hcn hjn hls => triple_iff_run.mpr (ruleBodyCompute_runs hs hcn hjn hls)

/-! ## The certificate block of the ι step -/

open ConLecheX86.Model.Red in
/-- The certificate block of `iotaRecH`, named (con-leche `iotaCertI`); its text is
the block's, so `iotaRecH` unfolds to a bind on it. -/
def iotaCertH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (us : Handle) (cv : CValH)
    (mI rP : Nat) (isK : Bool) (args : Array Handle) (cj usj : Handle) (cvj : CValH) (cnP : Nat)
    (induct : Handle) (rl : RecRuleH) (margs : Array Handle) : RM Bool := do
  if ← iotaNoCertH fe isK induct (recFireLevelCountH rl cvj.lps) then
    pure true
  else do
    let usL ← lsView us
    let cmpLvls : List Handle ←
      match rl.fire with
      | .nested lvls _ => substLsH cv.lps usL lvls
      | .plain => do substLsH cv.lps usL (← paramLs cvj.lps)
      | .levels lvls => substLsH cv.lps usL lvls
    if ← asks (iotaCase3H fe eager k d isK induct cmpLvls) then do
      let oL ← isEquivListLH (← lsView usj) cmpLvls
      if ← fueled oL then do
        let argsL := args.toList.take (mI + 1)
        let margsL := margs.toList
        let cmpArgs : List Handle ←
          match rl.fire with
          | .nested _ pins => pinArgsH cv.lps usL (argsL.take rP) (rP - 1) pins
          | .plain => pure (argsL.take cnP)
          | .levels _ => pure (argsL.take cnP)
        if ← defEqListH fe eager k d (margsL.take cnP) cmpArgs then do
          let tyCtor ← constTyAtFH fe (constTyCompute fe) (← Red.mkE (.const cj usj))
          if ← iotaCertsFullH fe eager k d tyCtor margsL then
            iotaIndexOkH fe eager k d mI rP cnP tyCtor margsL ((argsL.take mI).drop rP)
          else pure false
        else pure false
      else pure false
    else pure true

theorem isEquivListLH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {us vs : List Handle}
    {lus lvs : List Level} (hu : s₀.store.decLs us = some lus) (hv : s₀.store.decLs vs = some lvs) :
    Runs P env fe s₀ (isEquivListLH us vs) (fun _ r => r = some (Level.isEquivList lus lvs)) := by
  intro r s' h
  obtain ⟨h1, h2, h3⟩ := isEquivListLH_specL hs hu hv h
  exact ⟨h1, h2.ext, h3⟩

theorem constTyAtH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {kh : Handle} {n : Name}
    {us : List Level} (hk : s₀.store.decodeE kh = some (.const n us)) :
    Runs P env fe s₀ (constTyAtFH fe (constTyCompute fe) kh) (fun st r => ∃ ci, env.find? n = some ci ∧
      st.decodeE r = some (ci.toConstantVal.type.instantiateLevelParams
        ci.toConstantVal.levelParams us)) :=
  fun r s' h => triple_iff_run.mp (constTyAtFH_step constTyCompute_spec s₀ kh n us hs hk) r s' h

theorem ruleBodyAtH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {c j ls : Handle} {nc nj : Name}
    {us : List Level} (hcn : s₀.store.decodeN c = some nc) (hjn : s₀.store.decodeN j = some nj)
    (hls : s₀.store.decodeLs ls = some us) :
    Runs P env fe s₀ (ruleBodyAtH fe (ruleBodyCompute fe) (c, j, ls)) (fun st r =>
      ∃ cv mI rP isK rules rl, env.find? nc = some (.recInfo cv mI rP isK rules) ∧
        rules.find? (fun r' => r'.ctor == nj) = some rl ∧
        st.decodeE r = some ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams
          cv.levelParams us)) :=
  fun r s' h => triple_iff_run.mp
    (ruleBodyAtH_step ruleBodyCompute_spec s₀ c j ls nc nj us hs hcn hjn hls) r s' h

theorem iotaCaseAt_noCert {wh : Nat → Expr → CheckM Expr} {find? : Name → Option ConstantInfo}
    {isK : Bool} {T : Name} {us : List Level} (h : iotaNoCert find? isK T us.length = true) :
    iotaCaseAt wh find? isK T us = pure false := by
  simp [iotaCaseAt, h]

theorem iotaCaseAt_cert {wh : Nat → Expr → CheckM Expr} {find? : Name → Option ConstantInfo}
    {isK : Bool} {T : Name} {us : List Level} (h : ¬ iotaNoCert find? isK T us.length = true) :
    iotaCaseAt wh find? isK T us = iotaCase3At wh find? isK T us := by
  simp [iotaCaseAt, h]

/-- `fueled o` followed by `g`: a run goes on only at `some b`. -/
theorem Runs.fueled_bind {β : Type} {s₀ : RState} {o : Option Bool} {g : Bool → RM β}
    {R : Store → β → Prop} (hg : ∀ b, o = some b → Runs P env fe s₀ (g b) R) :
    Runs P env fe s₀ (Red.fueled o >>= g) R := by
  cases o with
  | none =>
    intro r s' h
    obtain ⟨a, s₁, h1, -⟩ := RM.bind_ok.mp h
    exact absurd h1 RM.throw_ok
  | some b =>
    refine Runs.det_bind (a := b) (fun a' s₁ h => ?_) (hg b rfl)
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
    exact ⟨rfl, rfl⟩

/-- The comparand levels of the block (handle side of `recFireComparands`' first component). -/
def cmpLvlsH (cv cvj : CValH) (usL : List Handle) (fire : RecRuleFireH) : RM (List Handle) :=
  match fire with
  | .nested lvls _ => Red.substLsH cv.lps usL lvls
  | .plain => do Red.substLsH cv.lps usL (← paramLs cvj.lps)
  | .levels lvls => Red.substLsH cv.lps usL lvls

/-- The comparand parameters of the block (`recFireComparands`' second component). -/
def cmpArgsH (cv : CValH) (usL : List Handle) (rP cnP : Nat) (argsL : List Handle)
    (fire : RecRuleFireH) : RM (List Handle) :=
  match fire with
  | .nested _ pins => pinArgsH cv.lps usL (argsL.take rP) (rP - 1) pins
  | .plain => pure (argsL.take cnP)
  | .levels _ => pure (argsL.take cnP)

/-- The block past the parameter comparison's operands. -/
def iotaCertTail2H (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (mI rP cnP : Nat)
    (cj usj : Handle) (argsL margsL : List Handle) (cmpArgs : List Handle) : RM Bool := do
  if ← defEqListH fe eager k d (margsL.take cnP) cmpArgs then do
    let tyCtor ← constTyAtFH fe (constTyCompute fe) (← Red.mkE (.const cj usj))
    if ← iotaCertsFullH fe eager k d tyCtor margsL then
      iotaIndexOkH fe eager k d mI rP cnP tyCtor margsL ((argsL.take mI).drop rP)
    else pure false
  else pure false

/-- The block past the comparand levels. -/
def iotaCertTailH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (cv : CValH) (mI rP : Nat)
    (isK : Bool) (args : Array Handle) (cj usj : Handle) (cnP : Nat) (induct : Handle)
    (rl : RecRuleH) (margs : Array Handle) (usL : List Handle) (cmpLvls : List Handle) :
    RM Bool := do
  if ← asks (iotaCase3H fe eager k d isK induct cmpLvls) then do
    let oL ← isEquivListLH (← Red.lsView usj) cmpLvls
    if ← Red.fueled oL then do
      let cmpArgs ← cmpArgsH cv usL rP cnP (args.toList.take (mI + 1)) rl.fire
      iotaCertTail2H fe eager k d mI rP cnP cj usj (args.toList.take (mI + 1)) margs.toList cmpArgs
    else pure false
  else pure true

/-- The block, structured. -/
def iotaCertS (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (us : Handle) (cv : CValH)
    (mI rP : Nat) (isK : Bool) (args : Array Handle) (cj usj : Handle) (cvj : CValH) (cnP : Nat)
    (induct : Handle) (rl : RecRuleH) (margs : Array Handle) : RM Bool := do
  if ← iotaNoCertH fe isK induct (recFireLevelCountH rl cvj.lps) then
    pure true
  else do
    let usL ← Red.lsView us
    let cmpLvls ← cmpLvlsH cv cvj usL rl.fire
    iotaCertTailH fe eager k d cv mI rP isK args cj usj cnP induct rl margs usL cmpLvls

theorem iotaCertH_eq (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (us : Handle) (cv : CValH)
    (mI rP : Nat) (isK : Bool) (args : Array Handle) (cj usj : Handle) (cvj : CValH) (cnP : Nat)
    (induct : Handle) (rl : RecRuleH) (margs : Array Handle) :
    iotaCertH fe eager k d us cv mI rP isK args cj usj cvj cnP induct rl margs =
      iotaCertS fe eager k d us cv mI rP isK args cj usj cvj cnP induct rl margs := by
  obtain ⟨c, nf, fire, rhs⟩ := rl
  cases fire
  · unfold iotaCertS cmpLvlsH
    simp only [bind_assoc]
    rfl
  · rfl
  · rfl

theorem cmpLvlsH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {cv cvj : CValH}
    {lpsN lpsjN : List Name} (hlps : s₀.store.decNs cv.lps = some lpsN)
    (hlpsj : s₀.store.decNs cvj.lps = some lpsjN) {usHs : List Handle} {usL : List Level}
    (hus : s₀.store.decLs usHs = some usL) {fire : RecRuleFireH} {fireE : RecRuleFire}
    (hf : s₀.store.decFire fire = some fireE) (cnP : Nat) (args : List Expr) (rP : Nat) :
    Runs P env fe s₀ (cmpLvlsH cv cvj usHs fire)
      (fun st hs => st.decLs hs = some (Cached.fireCmp fireE cnP lpsN usL lpsjN args rP).1) := by
  have hf' := decFire_lvls hf
  cases fire <;> cases fireE <;> simp only at hf' <;> unfold cmpLvlsH
  · refine Runs.bind (paramLs_runs hs hlpsj) fun ps s₂ _ hs₂ hx₂ hps => ?_
    refine Runs.mono (Red.substLsH_runs hs₂ (decNs_ext hx₂ hlps) (decLs_ext hx₂ hus) hps) ?_
    intro st h _ hh
    simpa [Cached.fireCmp] using hh
  · exact Red.substLsH_runs hs hlps hus hf'.1
  · exact Red.substLsH_runs hs hlps hus hf'

theorem cmpArgsH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {cv : CValH} {lpsN : List Name}
    (hlps : s₀.store.decNs cv.lps = some lpsN) {usHs : List Handle} {usL : List Level}
    (hus : s₀.store.decLs usHs = some usL) {fire : RecRuleFireH} {fireE : RecRuleFire}
    (hf : s₀.store.decFire fire = some fireE) (hfc : Cached.FireClosed fireE) {d : Nat}
    (cnP : Nat) (lpsjN : List Name) {argsL : List Handle} {argsE : List Expr}
    (ha : s₀.store.decEs argsL = some argsE) (hwa : Cached.AllWS d argsE) (rP : Nat) :
    Runs P env fe s₀ (cmpArgsH cv usHs rP cnP argsL fire)
      (fun st hs => st.decEs hs = some (Cached.fireCmp fireE cnP lpsN usL lpsjN argsE rP).2 ∧
        Cached.AllWS d (Cached.fireCmp fireE cnP lpsN usL lpsjN argsE rP).2) := by
  have hf' := decFire_lvls hf
  cases fire <;> cases fireE <;> simp only at hf' <;> unfold cmpArgsH
  · exact Runs.pure' hs ⟨mapM_take_some cnP ha, Cached.AllWS.take hwa _⟩
  · refine Runs.mono (pinArgsH_runs (rP - 1) hs hlps hus (mapM_take_some rP ha) hf'.2) ?_
    intro st h _ hh
    exact ⟨hh, Cached.allWS_pinInst _ _ _ hfc (Cached.AllWS.take hwa _)⟩
  · exact Runs.pure' hs ⟨mapM_take_some cnP ha, Cached.AllWS.take hwa _⟩

/-- **The certificate block simulates con-leche's `iotaCertP`**. -/
theorem iotaCertH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {s₀ : RState} (hs : KOKL P env fe s₀) {us : Handle} {usL : List Level}
    (hus : s₀.store.decodeLs us = some usL) {cv : CValH} {cvE : ConstantVal}
    (hcv : s₀.store.decCV cv = some cvE) {mI rP : Nat} (isK : Bool) {args : Array Handle}
    {argsE : List Expr} (hargs : s₀.store.decEs args.toList = some argsE)
    (hw : Cached.AllWS d argsE) {cj usj : Handle} {cjN : Name} {usjL : List Level}
    (hcj : s₀.store.decodeN cj = some cjN) (husj : s₀.store.decodeLs usj = some usjL)
    {cvj : CValH} {cvjE : ConstantVal} (hcvj : s₀.store.decCV cvj = some cvjE) {cnP nF : Nat}
    {induct : Handle} {inductN : Name} (hind : s₀.store.decodeN induct = some inductN)
    (hfj : env.find? cjN = some (.ctorInfo cvjE cnP nF inductN)) {rl : RecRuleH} {rlE : RecRule}
    (hrl : s₀.store.decRule rl = some rlE) (hfire : Cached.FireClosed rlE.fire)
    {margs : Array Handle} {margsE : List Expr} (hm : s₀.store.decEs margs.toList = some margsE)
    (hwm : Cached.AllWS d margsE) :
    Runs P env fe s₀ (iotaCertH fe eager k d us cv mI rP isK args cj usj cvj cnP induct rl margs)
      (fun _ b => Cached.iotaCertP (pureFns .verified eager env) env d cvE mI rP isK usL
        (argsE.take (mI + 1)) usjL cvjE inductN cnP rlE margsE = .ok b) := by
  obtain ⟨-, hlps, -⟩ := decCV_iff.mp hcv
  obtain ⟨-, hlpsj, hcvjty⟩ := decCV_iff.mp hcvj
  have hfire₀ := (decRule_iff.mp hrl).2.2.1
  have hcnt : recFireLevelCountH rl cvj.lps = (recFireComparands rlE cnP cvE.levelParams usL
      cvjE.levelParams (argsE.take (mI + 1)) rP).1.length := by
    rw [recFireComparands_fst_length]; exact recFireLevelCountH_eq hrl hlpsj
  have hA : s₀.store.decEs (args.toList.take (mI + 1)) = some (argsE.take (mI + 1)) :=
    mapM_take_some (mI + 1) hargs
  have hwA : Cached.AllWS d (argsE.take (mI + 1)) := Cached.AllWS.take hw _
  rw [iotaCertH_eq]
  unfold iotaCertS
  refine Runs.bind (iotaNoCertH_runs hs hind isK _) fun nc s₁ _ hs₁ hx₁ hnc => ?_
  rw [hcnt] at hnc
  refine Runs.ite (fun hnc' => Runs.pure' hs₁ ?_) (fun hnc' => ?_)
  · rw [hnc] at hnc'
    unfold Cached.iotaCertP
    dsimp only
    rw [iotaCaseAt_noCert hnc']
    rfl
  rw [hnc] at hnc'
  have hcase := iotaCaseAt_cert (wh := (pureFns .verified eager env).whnf) hnc'
  rw [Cached.recFireComparands_eq] at hcase
  refine Runs.lsView_bind (decodeLs_ext hx₁ hus) fun usHs hdUs => ?_
  refine Runs.bind (cmpLvlsH_runs hs₁ (decNs_ext hx₁ hlps) (decNs_ext hx₁ hlpsj) hdUs
    (decFire_ext hx₁ hfire₀) cnP (argsE.take (mI + 1)) rP) fun cl s₂ _ hs₂ hx₂ hcl => ?_
  have hx₀₂ := hx₁.trans hx₂
  unfold iotaCertTailH
  refine Runs.bind (Runs.asks <| iotaCase3H_runs henv hk hs₂.asked (decodeN_ext hx₀₂ hind) isK hcl)
    fun c3 s₃ _ hs₃ hx₃ hc3 => ?_
  have hx₀₃ := hx₀₂.trans hx₃
  refine Runs.ite (fun hc => ?_) (fun hc => Runs.pure' hs₃ ?_)
  rotate_left
  · simp only [Bool.not_eq_true] at hc
    subst hc
    unfold Cached.iotaCertP
    dsimp only
    rw [Cached.recFireComparands_eq, hcase, ex_bind_ok hc3]
    rfl
  subst hc
  refine Runs.lsView_bind (decodeLs_ext hx₀₃ husj) fun usjHs hdUsj => ?_
  refine Runs.bind (isEquivListLH_runs hs₃ hdUsj (decLs_ext hx₃ hcl)) fun oL s₄ _ hs₄ hx₄ hoL => ?_
  subst hoL
  have hx₀₄ := hx₀₃.trans hx₄
  refine Runs.fueled_bind fun lv hlv => ?_
  replace hlv := Option.some.inj hlv
  refine Runs.ite (fun hc => ?_) (fun hc => Runs.pure' hs₄ ?_)
  rotate_left
  · simp only [Bool.not_eq_true] at hc
    subst hc
    unfold Cached.iotaCertP
    dsimp only
    rw [Cached.recFireComparands_eq, hcase, ex_bind_ok hc3]
    simp only [ite_true, hlv]
    rfl
  subst hc
  refine Runs.bind (cmpArgsH_runs hs₄ (decNs_ext hx₀₄ hlps) (decLs_ext (hx₂.trans (hx₃.trans hx₄)) hdUs)
    (decFire_ext hx₀₄ hfire₀) hfire cnP cvjE.levelParams (decEs_ext hx₀₄ hA) hwA rP)
    fun ca s₅ _ hs₅ hx₅ hca => ?_
  obtain ⟨hca, hwca⟩ := hca
  have hx₀₅ := hx₀₄.trans hx₅
  unfold iotaCertTail2H
  have hmt := mapM_take_some cnP (decEs_ext hx₀₅ hm)
  refine Runs.bind (runsA_iff.mp (defEqListH_sim hk _ _ _ _ s₅ hs₅ (decL_iff.mpr hmt)
    (decL_iff.mpr hca) (allWSc_of_allWS (Cached.AllWS.take hwm _)) (allWSc_of_allWS hwca)))
    fun c4 s₆ _ hs₆ hx₆ hc4 => ?_
  have hx₀₆ := hx₀₅.trans hx₆
  have hpure₄ : ∀ {b : Bool}, (if c4 = true then (iotaCertsFull (pureFns .verified eager env) env d
      (cvjE.type.instantiateLevelParams cvjE.levelParams usjL) margsE >>= fun b =>
        if b = true then iotaIndexOk (pureFns .verified eager env) env d mI rP cnP
          (cvjE.type.instantiateLevelParams cvjE.levelParams usjL) margsE
          (((argsE.take (mI + 1)).take mI).drop rP) else pure false) else pure false) = .ok b →
      Cached.iotaCertP (pureFns .verified eager env) env d cvE mI rP isK usL
        (argsE.take (mI + 1)) usjL cvjE inductN cnP rlE margsE = .ok b := by
    intro b hb
    unfold Cached.iotaCertP
    dsimp only
    rw [Cached.recFireComparands_eq, hcase, ex_bind_ok hc3]
    simp only [ite_true, hlv]
    rw [ex_bind_ok hc4]
    exact hb
  refine Runs.ite (fun hc => ?_) (fun hc => Runs.pure' hs₆ (hpure₄ (by
    simp only [Bool.not_eq_true] at hc; simp only [hc]; rfl)))
  subst hc
  have hkc := Red.mkE_dec_runs (v := .const cj usj) (E := .const cjN usjL) hs₆
    (by simp only [Store.KidsOK, decodeN_ext hx₀₆ hcj, decodeLs_ext hx₀₆ husj, Option.isSome_some,
      and_self])
    (fun _ _ hi => mkConst_spec hs₆.wf (decodeN_ext hx₀₆ hcj) (decodeLs_ext hx₀₆ husj) hi)
  refine Runs.bind hkc fun kc s₇ _ hs₇ hx₇ hkc' => ?_
  refine Runs.bind (constTyAtH_runs hs₇ hkc') fun ty s₈ _ hs₈ hx₈ hty => ?_
  obtain ⟨ci, hci, hty⟩ := hty
  rw [hfj] at hci
  cases hci
  have hty : s₈.store.decodeE ty = some (cvjE.type.instantiateLevelParams cvjE.levelParams usjL) :=
    hty
  have hx₀₈ := (hx₀₆.trans hx₇).trans hx₈
  have hwty : Expr.WScoped d (cvjE.type.instantiateLevelParams cvjE.levelParams usjL) :=
    Expr.WScoped.of_not_hasFvar (by
      rw [Expr.hasFvar_instantiateLevelParams]; exact Cached.EnvWF.ctorTy_closed henv hfj)
  unfold iotaCertsFullH
  have hm₈ := decEs_ext hx₀₈ hm
  refine Runs.bind (iotaCertsFullHAux_runs hk (2 * margs.toList.length) margs.toList ty []
    (by simp) hs₈ hty rfl hm₈ (by simpa only [List.reverse_nil, Expr.instantiateList_nil] using hwty) hwm)
    fun c5 s₉ _ hs₉ hx₉ hc5 => ?_
  have hc5' : iotaCertsFull (pureFns .verified eager env) env d
      (cvjE.type.instantiateLevelParams cvjE.levelParams usjL) margsE = .ok c5 := by
    simpa only [List.reverse_nil, Expr.instantiateList_nil] using hc5
  have hx₀₉ := hx₀₈.trans hx₉
  refine Runs.ite (fun hc => ?_) (fun hc => Runs.pure' hs₉ (hpure₄ (by
    simp only [Bool.not_eq_true] at hc; simp only [ite_true]; rw [ex_bind_ok hc5']
    simp only [hc]; rfl)))
  subst hc
  have hidx : s₉.store.decEs (((args.toList.take (mI + 1)).take mI).drop rP) =
      some (((argsE.take (mI + 1)).take mI).drop rP) :=
    mapM_drop_some rP (mapM_take_some mI (decEs_ext hx₀₉ hA))
  refine Runs.mono (iotaIndexOkH_runs hk hs₉ (decodeE_ext hx₉ hty) hwty (decEs_ext hx₉ hm₈) hidx
    hwm (Cached.AllWS.drop (Cached.AllWS.take hwA _) _)) ?_
  intro st b _ hb
  refine hpure₄ ?_
  simp only [ite_true]
  rw [ex_bind_ok hc5']
  simp only [ite_true]
  exact hb

/-! ## The substituted values and the reduct -/

theorem pushRangeH_toList (acc A : Array Handle) (i j : Nat) :
    (pushRangeH acc A i j).toList = acc.toList ++ (A.toList.take j).drop i := by
  induction acc, i using pushRangeH.induct A j with
  | case1 acc i h ih =>
    rw [pushRangeH, dite_eq_left h, ih]
    have hi : i < (A.toList.take j).length := by simp; lia
    rw [show List.drop i (List.take j A.toList) = _ :: _ from List.drop_eq_getElem_cons hi]
    simp
  | case2 acc i h =>
    rw [pushRangeH, dite_eq_right h]
    have : (A.toList.take j).drop i = [] := by
      apply List.drop_eq_nil_of_le; simp; lia
    rw [this, List.append_nil]

theorem iotaValsH_toList (args : Array Handle) (p : Nat) (margs : Array Handle) (q : Nat) :
    (iotaValsH args p margs q).toList = args.toList.take p ++ margs.toList.drop q := by
  rw [iotaValsH, pushRangeH_toList, pushRangeH_toList,
    show margs.toList.take margs.size = margs.toList from List.take_of_length_le (by simp)]
  simp

/-- `instRev` at the root, as the list substitution of the reversed values. -/
theorem instRev_runs' {s₀ : RState} (hs : KOKL P env fe s₀) {e : Handle} {E : Expr}
    (he : s₀.store.decodeE e = some E) {vs : Array Handle} {Vs : List Expr}
    (hv : s₀.store.decEs vs.toList = some Vs) :
    Runs P env fe s₀ (Red.instRev e vs) (fun st h => st.decodeE h = some (E.instantiateList Vs.reverse)) := by
  unfold Red.instRev
  have ha : ArgsDec s₀.store vs Vs.toArray := by
    have := argsDec_of_decEs hv
    simpa using this
  refine Red.runW_runs hs fun _ _ hi => ?_
  obtain ⟨h1, h2, h3⟩ := instRevW_spec hs.wf he ha hi
  refine ⟨h1, h2, ?_⟩
  rw [Expr.instantiateRev_spec] at h3
  simpa using h3

/-! ## The prepared major's classification (missing from `prepareMajorH_sim`) -/

/-- What con-leche's `MajorView.OK` says, on handles: a constructor view carries
the stored constructor's record of the term's head; a stuck view's term is not headed by one. -/
def MajorViewH.OK (env : Env) (st : Store) : MajorViewH → Prop
  | .ctor e cj usj cvj nP nF induct => ∃ E cjN usjL cvjE inductN,
      st.decodeE e = some E ∧ st.decodeN cj = some cjN ∧ st.decodeLs usj = some usjL ∧
      st.decCV cvj = some cvjE ∧ st.decodeN induct = some inductN ∧
      E.getAppFn = .const cjN usjL ∧ env.find? cjN = some (.ctorInfo cvjE nP nF inductN)
  | .stuck e => ∃ E, st.decodeE e = some E ∧ isCtorApp env E = false

/-- **The classification clause of `prepareMajorH_sim`**: con-leche's
`prepareMajorC_spec` carries `m.OK env`, the classification of the prepared
major, beside the term; the statement `prepareMajorH_sim` carries only the term. Here it is read off
`prepareMajorH_simV`, whose `MVSim` carries it. -/
theorem prepareMajorH_ok (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {recName : Handle} {recN : Name} {isK : Bool} {rules : List RecRuleH} {rulesE : List RecRule}
    {major : Handle} {majorE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (_hrn : s₀.store.decodeN recName = some recN) (hrules : rules.mapM s₀.store.decRule = some rulesE)
    (hm : s₀.store.decodeE major = some majorE) (hw : Expr.WScoped d majorE) :
    RunsA P env fe s₀ (prepareMajorH fe eager k d recName isK rules major)
      (fun st v => MajorViewH.OK env st v) := by
  intro r s' h
  obtain ⟨h1, h2, vE, hmv, -⟩ := prepareMajorH_simV (recN := recN) henv hk hs hrules hm hw r s' h
  refine ⟨h1, h2, ?_⟩
  obtain ⟨hd, -, hcl⟩ := hmv
  cases r with
  | ctor e cj usj cvj nP nF induct =>
    obtain ⟨cjN, usjL, cvjE, inductN, ha, hb, hc, hd', he, hf⟩ := hcl
    exact ⟨vE, cjN, usjL, cvjE, inductN, hd, ha, hb, hd', he, hc, hf⟩
  | stuck e => exact ⟨vE, hd, hcl⟩

theorem decRules_ext {st st' : Store} (hx : Store.Ext st st') {rules : List RecRuleH}
    {rulesE : List RecRule} (h : rules.mapM st.decRule = some rulesE) :
    rules.mapM st'.decRule = some rulesE :=
  EnvGrow.mapM_some_mono (fun _ _ => decRule_ext hx) h

theorem decodeE_det {st : Store} {h : Handle} {E E' : Expr} (h1 : st.decodeE h = some E)
    (h2 : st.decodeE h = some E') : E = E' := by
  rw [h1] at h2; exact Option.some.inj h2

/-! ## The ι step -/

theorem iotaRecH_runs_rec (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    {args : Array Handle} {cN : Name} {usL : List Level} {argsE : List Expr} {s₀ : RState} {cvE : ConstantVal} {rulesE : List RecRule}
    (hs : KOKL P env fe s₀) (hcv : s₀.store.decCV cv = some cvE) (hrules : rules.mapM s₀.store.decRule = some rulesE)
    (hfind : env.find? cN = some (.recInfo cvE mI rP isK rulesE))
    (hc : s₀.store.decodeN c = some cN) (hus : s₀.store.decodeLs us = some usL)
    (hlvl : usL.length = cv.lps.length) (hn : mI + 1 ≤ args.size)
    (hargs : DecL s₀.store args.toList argsE) (hw : AllWSc d argsE) :
    Runs P env fe s₀ (iotaRecH fe eager k d c us cv mI rP isK rules args)
      (fun st o => ∃ oE, SimOE d st o oE ∧
        iotaRec .verified (pureFns .verified eager env) env d
          (Expr.mkAppN (.const cN usL) (argsE.take (mI + 1))) = .ok oE) := by
  obtain ⟨-, -, hcvty⟩ := decCV_iff.mp hcv
  have hargsE : s₀.store.decEs args.toList = some argsE := decL_iff.mp hargs
  have hw' : Cached.AllWS d argsE := allWS_of_allWSc hw
  have hlen : argsE.length = args.size := by rw [mapM_length_some hargsE]; simp
  have hwA : Cached.AllWS d (argsE.take (mI + 1)) := Cached.AllWS.take hw' _
  have hfn : (Expr.mkAppN (.const cN usL) (argsE.take (mI + 1))).getAppFn = .const cN usL := by
    rw [Expr.getAppFn_mkAppN]; rfl
  have hgA : (Expr.mkAppN (.const cN usL) (argsE.take (mI + 1))).getAppArgs =
      argsE.take (mI + 1) := by
    rw [Expr.getAppArgs_mkAppN]; rfl
  have hrec := Cached.iotaRec_rec (mode := .verified) (r := pureFns .verified eager env) (d := d)
    hfn hfind
  rw [hgA] at hrec
  have hlenA : (argsE.take (mI + 1)).length = mI + 1 := by simp; lia
  have hlvl' : usL.length = cvE.levelParams.length := by rw [decCV_lps_length hcv]; exact hlvl
  have hrules_ok := Cached.EnvWF.rules_ok henv hfind
  have hpeel := peelPisS_isSome' (mI + 1) hcvty
  unfold iotaRecH
  refine Runs.get_bind ?_
  refine Runs.ite (fun hp => ?_) (fun hp => Runs.pure' hs ⟨none, trivial, ?_⟩)
  rotate_left
  · rw [hrec, if_neg (fun h => hp (hpeel.trans h.2.2))]; rfl
  rw [if_pos ⟨hlenA, hlvl', hpeel.symm.trans hp⟩] at hrec
  have hlt : mI < args.size := by lia
  have hsp : spineArgH args mI = pure args[mI] := by unfold spineArgH; rw [dif_pos hlt]
  rw [hsp]
  refine Runs.pure_bind ?_
  obtain ⟨-, hel⟩ := decEs_getElem hargsE
  have hmaj : s₀.store.decodeE args[mI] = some ((argsE.take (mI + 1)).getD mI (.bvar 0)) := by
    have := hel mI (by simp; lia) (by lia)
    simp only [Array.getElem_toList] at this
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_eq_getElem (show mI < argsE.length by lia)]
  have hwmaj : Expr.WScoped d ((argsE.take (mI + 1)).getD mI (.bvar 0)) := Cached.AllWS.getD hwA mI
  have hpm : Runs P env fe s₀ (prepareMajorH fe eager k d c isK rules args[mI]) (fun st v =>
      (∃ vE, st.decodeE v.expr = some vE ∧ Expr.WScoped d vE ∧
        prepareMajor .verified (pureFns .verified eager env) env d cN isK rulesE
          ((argsE.take (mI + 1)).getD mI (.bvar 0)) = .ok vE) ∧ MajorViewH.OK env st v) := by
    intro r s' h
    obtain ⟨a1, a2, a3⟩ := prepareMajorH_sim henv hk hs hc hrules hmaj hwmaj r s' h
    obtain ⟨-, -, b3⟩ := prepareMajorH_ok henv hk hs hc hrules hmaj hwmaj r s' h
    exact ⟨a1, a2, a3, b3⟩
  refine Runs.bind hpm fun v s₁ hrun₁ hs₁ hx₁ hv => ?_
  obtain ⟨⟨vE, hvE, hwv, hprep⟩, hok⟩ := hv
  rw [ex_bind_ok hprep] at hrec
  split
  · rename_i major cj usj cvj cnP nF induct
    obtain ⟨E, cjN, usjL, cvjE, inductN, hE, hcj, husj, hcvj, hind, hfnE, hfj⟩ := hok
    have hvE' : s₁.store.decodeE major = some vE := hvE
    obtain rfl := decodeE_det hE hvE'
    have hrel := find_rule_rel hs₁.wf hcj (decRules_ext hx₁ hrules)
    split
    rotate_left
    · rename_i hfr
      rw [hfr] at hrel
      cases hfrE : rulesE.find? (fun r' => r'.ctor == cjN) with
      | some _ => rw [hfrE] at hrel; exact hrel.elim
      | none =>
        rw [Cached.iotaRecK_norule hfnE hfj hfrE] at hrec
        exact Runs.pure' hs₁ ⟨none, trivial, hrec⟩
    · rename_i rl hfr
      rw [hfr] at hrel
      cases hfrE : rulesE.find? (fun r' => r'.ctor == cjN) with
      | none => rw [hfrE] at hrel; exact hrel.elim
      | some rlE =>
        rw [hfrE] at hrel
        rw [Cached.iotaRecK_ctor hfnE hfj hfrE] at hrec
        obtain ⟨hrhs, hfire, -⟩ := hrules_ok rlE (List.mem_of_find?_eq_some hfrE)
        obtain ⟨-, hnf, -, -⟩ := decRule_iff.mp hrel
        refine Runs.bind_read (fun a s₂ h => by
          obtain ⟨l, -, -, h3⟩ := Red.appArgsArr_ok.mp h; exact h3) fun margs hma => ?_
        obtain ⟨l, hl, rfl, -⟩ := Red.appArgsArr_ok.mp hma
        obtain ⟨hs', hleq, hdec⟩ := appArgsAccS_decode hE hl
        rw [List.append_nil] at hleq
        subst l
        have hm : s₁.store.decEs hs'.toArray.toList = some E.getAppArgs := by
          rw [List.toList_toArray]; exact hdec
        have hwm := Cached.allWS_getAppArgs hwv
        have hszl : hs'.toArray.size = E.getAppArgs.length := by
          rw [List.size_toArray]; exact (mapM_length_some hdec).symm
        refine Runs.ite (fun hsz => ?_) (fun hsz => Runs.pure' hs₁ ⟨none, trivial, by
          rw [hrec, if_neg (by rw [← hszl, ← hnf]; exact hsz)]; rfl⟩)
        rw [if_pos (by rw [← hszl, ← hnf]; exact hsz), Cached.iotaCertGate_of] at hrec
        refine Runs.bind (iotaCertH_runs henv hk hs₁ (decodeLs_ext hx₁ hus) (decCV_ext hx₁ hcv) isK
          (decEs_ext hx₁ hargsE) hw' hcj husj hcvj hind hfj hrel hfire hm hwm)
          fun ok s₂ _ hs₂ hx₂ hok => ?_
        rw [ex_bind_ok hok] at hrec
        have hx₀₂ := hx₁.trans hx₂
        refine Runs.ite (fun hok' => ?_) (fun hok' => Runs.pure' hs₂ ⟨none, trivial, by
          simp only [Bool.not_eq_true] at hok'; subst hok'; rw [Cached.iotaRecFire_false] at hrec
          exact hrec⟩)
        subst hok'
        rw [Cached.iotaRecFire_true] at hrec
        refine Runs.bind (ruleBodyAtH_runs hs₂ (decodeN_ext hx₀₂ hc) (decodeN_ext hx₂ hcj)
          (decodeLs_ext hx₀₂ hus)) fun body s₃ _ hs₃ hx₃ hbody => ?_
        obtain ⟨cv', mI', rP', isK', rules', rl', h1, h2, hbd⟩ := hbody
        rw [hfind] at h1
        simp only [Option.some.injEq, ConstantInfo.recInfo.injEq] at h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
        rw [hfrE] at h2
        obtain rfl := Option.some.inj h2
        have hx₀₃ := hx₀₂.trans hx₃
        have hvals : s₃.store.decEs (iotaValsH args (min rP (mI + 1)) hs'.toArray cnP).toList =
            some (argsE.take (min rP (mI + 1)) ++ E.getAppArgs.drop cnP) := by
          rw [iotaValsH_toList]
          exact mapM_append_some (mapM_take_some _ (decEs_ext hx₀₃ hargsE))
            (mapM_drop_some _ (decEs_ext (hx₂.trans hx₃) hm))
        refine Runs.bind (instRev_runs' hs₃ hbd hvals) fun r s₄ _ hs₄ hx₄ hr => ?_
        have hred : rlE.iotaReduct cvE.levelParams usL rP ((argsE.take (mI + 1)).take rP ++
            E.getAppArgs.drop cnP) = ((rlE.rhs.lamBody (rP + rlE.nfields)).instantiateLevelParams
              cvE.levelParams usL).instantiateList
              (argsE.take (min rP (mI + 1)) ++ E.getAppArgs.drop cnP).reverse := by
          simp only [RecRule.iotaReduct, List.take_take]
        have hwred := Cached.wscoped_iotaReduct (d := d) (lps := cvE.levelParams) (us := usL)
          (rP := rP) hrhs (Cached.AllWS.append (Cached.AllWS.take hwA rP) (Cached.AllWS.drop hwm cnP))
        rw [hred] at hrec hwred
        exact Runs.pure' hs₄ ⟨some _, ⟨hr, hwred⟩, hrec⟩
  · rename_i e
    obtain ⟨E, hE, hnc⟩ := hok
    have hvE' : s₁.store.decodeE e = some vE := hvE
    obtain rfl := decodeE_det hvE' hE
    rw [Cached.iotaRecK_stuck hnc] at hrec
    exact Runs.pure' hs₁ ⟨none, trivial, hrec⟩

/-- The same at the view's own record (the body of `IotaLinkRec.iotaRecH_sim`). -/
theorem iotaRecH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    {args : Array Handle} {cN : Name} {usL : List Level} {argsE : List Expr} {s₀ : RState}
    (hs : KOKL P env fe s₀) (hfc : fe.findV s₀.store c = some (.recInfo cv mI rP isK rules))
    (hc : s₀.store.decodeN c = some cN) (hus : s₀.store.decodeLs us = some usL)
    (hlvl : usL.length = cv.lps.length) (hn : mI + 1 ≤ args.size)
    (hargs : DecL s₀.store args.toList argsE) (hw : AllWSc d argsE) :
    Runs P env fe s₀ (iotaRecH fe eager k d c us cv mI rP isK rules args)
      (fun st o => ∃ oE, SimOE d st o oE ∧
        iotaRec .verified (pureFns .verified eager env) env d
          (Expr.mkAppN (.const cN usL) (argsE.take (mI + 1))) = .ok oE) := by
  obtain ⟨cvE, rulesE, hcv, hrules, hfind⟩ := findV_rec hs.toKOK hc hfc
  exact iotaRecH_runs_rec henv hk hs hcv hrules hfind hc hus hlvl hn hargs hw

theorem findV_notrec {s : RState} (hs : KOK P env fe s) {n : Handle} {N : Name}
    (hn : s.store.decodeN n = some N)
    (hnot : ∀ cv mI rP isK rules, fe.findV s.store n = some (.recInfo cv mI rP isK rules) → False) :
    ∀ cvE mI rP isK rulesE, env.find? N = some (.recInfo cvE mI rP isK rulesE) → False := by
  intro cvE mI rP isK rulesE hf
  cases hfv : fe.findV s.store n with
  | none => rw [findV_none hs hn hfv] at hf; cases hf
  | some ci =>
    obtain ⟨ci', hci, hf'⟩ := findV_find hs hn hfv
    rw [hf] at hf'
    cases hf'
    have h := decCI_some hci
    cases ci <;> first | exact hnot _ _ _ _ _ hfv | simp only at h

theorem iotaRecAtH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {e : Handle} {eE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some eE) (hw : Expr.WScoped d eE) :
    Runs P env fe s₀ (iotaRecAtH fe eager k d e)
      (fun st o => ∃ oE, SimOE d st o oE ∧
        match eE.getAppFn with
        | .const c us => match env.find? c with
          | some (.recInfo cv mI _ _ _) =>
            if eE.getAppArgs.length = mI + 1 ∧ us.length = cv.levelParams.length then
              iotaRec .verified (pureFns .verified eager env) env d eE = .ok oE
            else oE = none
          | _ => oE = none
        | _ => oE = none) := by
  unfold iotaRecAtH
  refine Runs.bind_read (fun a s₁ h => (Red.appFn_ok.mp h).2) fun fh hfh => ?_
  have hdfn := appFnS_decode he (Red.appFn_ok.mp hfh).1
  obtain ⟨v, hv⟩ := viewE_isSome_of_decodeE hdfn
  refine Runs.det_bind (a := v) (fun a' s₁ h => by
    obtain ⟨h1, h2⟩ := Red.view_ok.mp h
    rw [hv] at h1; exact ⟨(Option.some.inj h1).symm, h2⟩) ?_
  split
  · rename_i c us
    obtain ⟨N, US, hfnE, hN, hUS⟩ := decodeE_const_of_view hv hdfn
    refine Runs.findC_bind ?_
    split
    · rename_i cv mI rP isK rules hf
      obtain ⟨cvE, rulesE, hcv, hrules, hfind⟩ := findV_rec hs.toKOK hN hf
      refine Runs.bind_read (fun a s₁ h => (Red.numArgs_ok.mp h).2) fun na hna => ?_
      have hna' := numArgsS_decode he (Red.numArgs_ok.mp hna).1
      refine Runs.bind_read (fun a s₁ h => (Red.lsLen_ok.mp h).2) fun nus hnus => ?_
      have hnus' := lsLen_of_decodeLs hUS (Red.lsLen_ok.mp hnus).1
      have hcvl := decCV_lps_length hcv
      refine Runs.ite (fun hcond => ?_) (fun hcond => Runs.pure' hs ⟨none, trivial, ?_⟩)
      rotate_left
      · rw [hfnE]
        simp only
        rw [hfind]
        simp only
        rw [if_neg (fun h => hcond ⟨by lia, by lia⟩)]
        trivial
      refine Runs.bind_read (fun a s₂ h => by
        obtain ⟨l, -, -, h3⟩ := Red.appArgsArr_ok.mp h; exact h3) fun margs hma => ?_
      obtain ⟨l, hl, rfl, -⟩ := Red.appArgsArr_ok.mp hma
      obtain ⟨hs', hleq, hdec⟩ := appArgsAccS_decode he hl
      rw [List.append_nil] at hleq
      subst l
      have hlenA : eE.getAppArgs.length = mI + 1 := by lia
      have hsz : mI + 1 ≤ hs'.toArray.size := by
        rw [List.size_toArray, ← mapM_length_some hdec]; lia
      refine Runs.mono (iotaRecH_runs henv hk hs hf hN hUS (by lia) hsz
        (decL_iff.mpr (by rw [List.toList_toArray]; exact hdec))
        (allWSc_of_allWS (Cached.allWS_getAppArgs hw))) ?_
      intro st o _ ho
      obtain ⟨oE, hso, hrec⟩ := ho
      refine ⟨oE, hso, ?_⟩
      have heE : Expr.mkAppN (.const N US) (eE.getAppArgs.take (mI + 1)) = eE := by
        rw [List.take_of_length_le (by lia), ← hfnE]
        exact Expr.mkAppN_getApp eE
      rw [heE] at hrec
      rw [hfnE]
      simp only
      rw [hfind]
      simp only
      rw [if_pos ⟨hlenA, by lia⟩]
      exact hrec
    · rename_i hnot
      refine Runs.pure' hs ⟨none, trivial, ?_⟩
      rw [hfnE]
      simp only
      split
      · rename_i cvE mI rP isK rulesE hfind
        exact (findV_notrec hs.toKOK hN hnot _ _ _ _ _ hfind).elim
      · first | rfl | trivial
  · rename_i hnc
    refine Runs.pure' hs ⟨none, trivial, ?_⟩
    split
    · rename_i n us hfnE
      rw [hfnE] at hdfn
      obtain ⟨nh, ush, hv', -⟩ := decodeE_const_inv hdfn
      rw [hv] at hv'
      exact (hnc _ _ (Option.some.inj hv')).elim
    · first | rfl | trivial

end ConLecheX86.Link.IotaRec
