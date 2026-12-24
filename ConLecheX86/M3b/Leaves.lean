-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3b.Proj
public import ConLecheX86.M3b.InferPure
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.InstSpine
public import ConLecheX86.M1.LinkHdr
public import ConLecheX86.M2.LitNode
public import ConLecheX86.M4a.LitTableLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH} {r : CoreFns}

/-! ## Small facts -/

theorem m3b_mapM_some_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some bs =>
        simp [hx, hxs] at h; subst h
        simp [m3b_mapM_some_length hxs]

/-- The parts of a decoded constant record. -/
theorem m3b_decCI_cv {st : Store} {ci : CInfoH} {c : ConstantInfo} (h : st.decCI ci = some c) :
    st.decNs ci.cv.lps = some c.toConstantVal.levelParams ∧
    st.decodeE ci.cv.type = some c.toConstantVal.type := by
  have hcv : st.decCV ci.cv = some c.toConstantVal := by
    cases ci <;> simp only [Store.decCI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h <;>
      first
      | (obtain ⟨cv, hcv, rfl⟩ := h; exact hcv)
      | (obtain ⟨cv, hcv, x, -, rfl⟩ := h; exact hcv)
  simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at hcv
  obtain ⟨nm, -, lps, hl, ty, ht, hc⟩ := hcv
  rw [← hc]
  exact ⟨hl, ht⟩

theorem wscoped_sort {d : Nat} {u : Level} : Expr.WScoped d (.sort u) := by
  rw [Expr.WScoped]; trivial

theorem wscoped_const {d : Nat} {n : Name} {us : List Level} : Expr.WScoped d (.const n us) := by
  rw [Expr.WScoped]; trivial

/-! ## Run combinators for the shapes of the bodies -/

theorem Runs.viewE_bind {β : Type} {s₀ : RState} {h : H} {f : NodeE → RM β} {R : Store → β → Prop}
    (hf : ∀ v, s₀.store.viewE? h = some v → Runs P env fe s₀ (f v) R) :
    Runs P env fe s₀ (viewE h >>= f) R :=
  Runs.bind_read (fun _ _ hr => (viewE_ok.mp hr).2) (fun v hv => hf v (viewE_ok.mp hv).1)

/-- The view at a handle whose view is known. -/
theorem Runs.viewE_at {β : Type} {s₀ : RState} {h : H} {v : NodeE} {f : NodeE → RM β}
    {R : Store → β → Prop} (hv : s₀.store.viewE? h = some v) (hf : Runs P env fe s₀ (f v) R) :
    Runs P env fe s₀ (viewE h >>= f) R :=
  Runs.viewE_bind (fun v' hv' => by rw [hv] at hv'; cases hv'; exact hf)

/-- A computation followed by a sure failure has no successful run. -/
theorem Runs.bind_fail {α β : Type} {s₀ : RState} {c : RM α} {f : α → RM β} {R : Store → β → Prop}
    (hf : ∀ a s r s', ¬ f a s = .ok (r, s')) : Runs P env fe s₀ (c >>= f) R := by
  intro r s' h
  obtain ⟨a, s₁, -, h2⟩ := RM.bind_ok.mp h
  exact absurd h2 (hf a s₁ r s')

theorem Runs.ite {α : Type} {s₀ : RState} {c : Prop} [Decidable c] {x y : RM α} {R : Store → α → Prop}
    (hx : c → Runs P env fe s₀ x R) (hy : ¬ c → Runs P env fe s₀ y R) :
    Runs P env fe s₀ (if c then x else y) R := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact hx h
  · simp only [h, ↓reduceIte]; exact hy h

theorem map_get_ok {α : Type} {f : RState → α} {s s' : RState} {a : α} :
    (f <$> (get : RM RState)) s = .ok (a, s') ↔ a = f s ∧ s' = s := by
  show (StateT.map f get s) = _ ↔ _
  simp only [StateT.map, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure, Except.pure]
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- `unless c do failE e; rest` as the do-notation leaves it (a join point): the rest runs where `c`
holds. -/
theorem Runs.unless_jp {β : Type} {s₀ : RState} {c : Prop} [Decidable c] {e : CheckError}
    {f : PUnit → RM β} {R : Store → β → Prop} (hf : c → Runs P env fe s₀ (f ()) R) :
    Runs P env fe s₀ (if c then f () else (failE e >>= f)) R := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact hf hc
  · simp only [hc, ↓reduceIte]
    intro r s' h
    obtain ⟨_, _, h1, -⟩ := RM.bind_ok.mp h
    exact absurd h1 RM.failE_ok

/-- `when c do failE e; rest` as the do-notation leaves it: the rest runs where `c` fails. -/
theorem Runs.when_jp {β : Type} {s₀ : RState} {c : Prop} [Decidable c] {e : CheckError}
    {f : PUnit → RM β} {R : Store → β → Prop} (hf : ¬ c → Runs P env fe s₀ (f ()) R) :
    Runs P env fe s₀ (if c then (failE e >>= f) else f ()) R := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    intro r s' h
    obtain ⟨_, _, h1, -⟩ := RM.bind_ok.mp h
    exact absurd h1 RM.failE_ok
  · simp only [hc, ↓reduceIte]; exact hf hc

theorem m3b_mapM_isSome_of_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ {x}, x ∈ xs → (f x).isSome
  | [], _, _, _, hx => by cases hx
  | y :: xs, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hy : f y with
    | none => simp [hy] at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [hy, hxs] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [hy]
        · exact m3b_mapM_isSome_of_mem hxs hx

/-- A record the view finds decodes (the view decodes as a whole, `EnvOKV.decode`). -/
theorem EnvV.findV_decodes {st : Store} {V : EnvV} {env : Env} (hv : EnvOKV st V env) {n : H}
    {ci : CInfoH} (h : V.findV st n = some ci) : ∃ c, st.decCI ci = some c := by
  have hd := hv.decode
  simp only [EnvV.decode, EnvT.decode, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hd
  obtain ⟨env₀, ⟨cs, hcs, ts, -, -⟩, os, hos, -⟩ := hd
  unfold EnvV.findV at h
  split at h
  · rename_i c hc
    cases h
    exact Option.isSome_iff_exists.mp (m3b_mapM_isSome_of_mem hos (List.mem_of_find?_eq_some hc))
  · unfold EnvT.findH at h
    split at h
    · exact Option.isSome_iff_exists.mp
        (m3b_mapM_isSome_of_mem hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)))
    · cases h

/-! ## `ensureSortH` -/

theorem ensureSortH_runs (hk : RecSpec P env fe k r) {s₀ : RState} {d : Nat} {t : H} {T : Expr}
    (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE t = some T) (hw : Expr.WScoped d T) :
    Runs P env fe s₀ (ensureSortH k d t)
      (fun st u => ∃ U, st.decodeL u = some U ∧ ensureSort r env d T = .ok U) := by
  unfold ensureSortH
  refine Runs.bind (hk.whnf s₀ d t T hs ht hw) (fun w s₁ _ hs₁ _ hW => ?_)
  obtain ⟨W, hW, -, hop⟩ := hW
  refine Runs.viewE_bind (fun v hv => ?_)
  cases v with
  | sort u =>
    have hdv := decodeE_of_view hs₁.wf hv
    simp only at hdv
    rw [hdv] at hW
    obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hW
    refine Runs.pure' hs₁ ⟨U, hU, ?_⟩
    simp only [ensureSort, hop]; rfl
  | _ => exact Runs.failE'

/-! ## The literals' tables -/

theorem strTableH_runs (henv : EnvWF env) {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ fe.strTableH (fun _ b => b = strTableOk env) := by
  intro r s' h
  simp only [EnvV.strTableH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hs, Store.Ext.refl _, strTableOkH_eq hs.wf hs.view henv⟩

theorem byteTableH_runs (henv : EnvWF env) {s₀ : RState} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ fe.byteTableH (fun _ b => b = byteTableOk env) := by
  intro r s' h
  simp only [EnvV.byteTableH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hs, Store.Ext.refl _, byteTableOkH_eq hs.wf hs.view henv⟩

/-! ## The leaf clauses -/

/-- **`litTypeH`** at a decoded literal node: con-leche's type of the literal. -/
theorem litTypeH_runs (henv : EnvWF env) (hI : IfaceOK P env fe) {s₀ : RState} {d : Nat} {i : H} {x : Nat} {e : Expr}
    (hs : KOKL P env fe s₀) (hv : s₀.store.viewE? i = some (.strLit x)) (hd : s₀.store.decodeE i = some e) :
    Runs P env fe s₀ (litTypeH fe x) (SimE (fun d e => inferBody r env d e) d e) := by
  unfold litTypeH
  rcases decodeE_lit_of_view hv hd with ⟨hx, S, rfl, -⟩ | ⟨hx, S, rfl, -⟩
  · simp only [hx, ↓reduceIte]
    refine Runs.bind (strLitH_runs hs) (fun b s₁ _ hs₁ hx₁ hb => ?_)
    refine Runs.ite (fun hbt => ?_) (fun _ => Runs.failE')
    have hst : strLitStored env = true := strLitKept_stored (by rw [← hb, hbt])
    refine Runs.bind (strTableH_runs henv hs₁) (fun b s₂ _ hs₂ hx₂ hb => ?_)
    refine Runs.ite (fun hbt => ?_) (fun _ => Runs.failE')
    have hta : strTableOk env = true := by rw [← hb, hbt]
    refine Runs.bind (nameString_runs hs₂) (fun n s₃ _ hs₃ hx₃ hn => ?_)
    refine Runs.bind (lsNil_runs hs₃) (fun l s₄ _ hs₄ hx₄ hl => ?_)
    exact (mkE_const_runs hI hs₄ (decodeN_ext hx₄ hn) hl).mono
      (fun st h _ hh => ⟨_, hh, wscoped_const, inferBody_strLit hst hta⟩)
  · simp only [hx, ↓reduceIte]
    refine Runs.bind (byteLitH_runs hs) (fun b s₁ _ hs₁ hx₁ hb => ?_)
    refine Runs.ite (fun hbt => ?_) (fun _ => Runs.failE')
    have hst : byteLitStored env = true := by rw [← hb, hbt]
    refine Runs.bind (byteTableH_runs henv hs₁) (fun b s₂ _ hs₂ hx₂ hb => ?_)
    refine Runs.ite (fun hbt => ?_) (fun _ => Runs.failE')
    have hta : byteTableOk env = true := by rw [← hb, hbt]
    refine Runs.bind (nameByteArray_runs hs₂) (fun n s₃ _ hs₃ hx₃ hn => ?_)
    refine Runs.bind (lsNil_runs hs₃) (fun l s₄ _ hs₄ hx₄ hl => ?_)
    exact (mkE_const_runs hI hs₄ (decodeN_ext hx₄ hn) hl).mono
      (fun st h _ hh => ⟨_, hh, wscoped_const, inferBody_byteLit hst hta⟩)

/-- **The clauses of `inferBodyH` that do not batch** (sort, fvar, const, the literals, proj, letE, bvar),
over any record simulating a pure record: they serve both grades (the io body runs them on `k.ioView`). -/
theorem inferBodyH_leaves (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe) (hl : RenLaw r)
    (hk : RecSpec P env fe k r) {s₀ : RState} {d : Nat} {i : H} {e : Expr}
    (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e)
    (happ : ∀ f a, e ≠ .app f a) (hpi : ∀ t b, e ≠ .forallE t b) (hlam : ∀ t b, e ≠ .lam t b) :
    Runs P env fe s₀ (inferBodyH k fe d i) (SimE (fun d e => inferBody r env d e) d e) := by
  unfold inferBodyH
  refine Runs.viewE_bind (fun v hv => ?_)
  have hdv := decodeE_of_view hs.wf hv
  cases v with
  | bvar _ => exact Runs.failE'
  | sort u =>
    simp only at hdv; rw [hdv] at hd
    obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hd
    refine Runs.bind (mkL_succ_runs hI hs hU) (fun su s₁ _ hs₁ hx₁ hsu => ?_)
    exact (mkE_sort_runs hI hs₁ hsu).mono (fun st h _ hh => ⟨_, hh, wscoped_sort, inferBody_sort U⟩)
  | fvar idx ty =>
    simp only at hdv; rw [hdv] at hd
    obtain ⟨Ty, hTy, rfl⟩ := Option.map_eq_some_iff.mp hd
    refine Runs.ite (fun hlt => Runs.pure' hs ⟨Ty, hTy, ?_, inferBody_fvar (by rw [Expr.WScoped] at hw; exact hw.1)⟩) (fun _ => Runs.failE')
    rw [Expr.WScoped] at hw
    exact Expr.WScoped.mono (Nat.le_of_lt hw.1) hw.2
  | const n us =>
    have hd0 := hd
    simp only at hdv; rw [hdv] at hd
    obtain ⟨N, Us, hN, hUs, rfl⟩ := opt2_eq_some.mp hd
    refine Runs.bind_read (fun _ _ h => (findC_ok.mp h).2) (fun o ho => ?_)
    obtain ⟨rfl, -⟩ := findC_ok.mp ho
    have hfind := hs.view.find n N hN
    cases hci : fe.findV s₀.store n with
    | none => exact Runs.bind_fail (fun _ _ _ _ h => RM.failE_ok h)
    | some ci =>
      obtain ⟨c, hc⟩ := EnvV.findV_decodes hs.view hci
      rw [hci] at hfind
      simp only [Option.bind_some, hc] at hfind
      have hf : env.find? N = some c := hfind.symm
      obtain ⟨hlps, hty⟩ := m3b_decCI_cv hc
      refine Runs.bind_read (fun _ _ h => (lsLen_ok.mp h).2) (fun usl hl => ?_)
      have husl : usl = Us.length := by
        have := (lsLen_ok.mp hl).1
        rw [lsLen_spec hUs] at this
        exact (Option.some.inj this).symm
      refine Runs.unless_jp (fun hlen => ?_)
      have hlen' : Us.length = c.toConstantVal.levelParams.length := by
        rw [← husl, hlen]; exact (m3b_mapM_some_length hlps).symm
      have hcomp : Runs P env fe s₀ (constTyOfH fe n us) (fun st r => st.decodeE r =
          some (c.toConstantVal.type.instantiateLevelParams c.toConstantVal.levelParams Us)) := by
        unfold constTyOfH
        refine Runs.bind_read (fun _ _ h => (findC_ok.mp h).2) (fun o ho => ?_)
        obtain ⟨rfl, -⟩ := findC_ok.mp ho
        rw [hci]
        exact hI.instLevelParamsH hs hlps hUs hty
      refine (constTyAt_runs hs hd0 hf hcomp).mono (fun st res _ hres => ⟨_, hres, ?_, ?_⟩)
      · exact wscoped_instLevels_of_not_hasFvar ((henv.consts _ (Env.find?_mem hf)).1) _ _
      · exact inferBody_const hf hlen'
  | natLit n =>
    simp only at hdv; rw [hdv] at hd; cases hd
    refine Runs.bind (natLitH_runs hs) (fun b s₁ _ hs₁ hx₁ hb => ?_)
    subst hb
    refine Runs.ite (fun hst => ?_) (fun _ => Runs.failE')
    refine Runs.bind_read (fun _ _ h => (map_get_ok.mp h).2) (fun m _ => ?_)
    refine Runs.when_jp (fun _ => ?_)
    refine Runs.bind (nameNat_runs hs₁) (fun ni s₃ _ hs₃ _ hni => ?_)
    refine Runs.bind (lsNil_runs hs₃) (fun nil s₄ _ hs₄ hx₄ hnil => ?_)
    exact (mkE_const_runs hI hs₄ (decodeN_ext hx₄ hni) hnil).mono
      (fun st h _ hh => ⟨_, hh, wscoped_const, inferBody_natLit hst⟩)
  | strLit x => exact litTypeH_runs henv hI hs hv hd
  | proj sn idx pe =>
    simp only at hdv; rw [hdv] at hd
    obtain ⟨SN, PE, hSN, hPE, rfl⟩ := opt2_eq_some.mp hd
    rw [Expr.WScoped] at hw
    exact inferProjH_sim henv hI hJ hl hk hs hSN hPE hw
  | letE ty v b =>
    simp only at hdv; rw [hdv] at hd
    obtain ⟨Ty, V, B, hTy, hV, hB, rfl⟩ := opt3_eq_some.mp hd
    rw [Expr.WScoped] at hw
    obtain ⟨hwTy, hwV, hwB⟩ := hw
    refine Runs.bind (hk.infer s₀ d ty Ty hs hTy hwTy) (fun tty s₁ _ hs₁ hx₁ hT => ?_)
    obtain ⟨TTY, hTTY, hwT, hopT⟩ := hT
    refine Runs.bind (ensureSortH_runs hk hs₁ hTTY hwT) (fun u s₂ _ hs₂ hx₂ hu => ?_)
    obtain ⟨U, -, hopU⟩ := hu
    have hx₀₂ := hx₁.trans hx₂
    refine Runs.bind (hk.infer s₂ d v V hs₂ (decodeE_ext hx₀₂ hV) hwV)
      (fun tv s₃ _ hs₃ hx₃ hTV => ?_)
    obtain ⟨TV, hTV, hwTV, hopTV⟩ := hTV
    have hx₀₃ := hx₀₂.trans hx₃
    refine Runs.bind (hk.defeq s₃ d tv ty TV Ty hs₃ hTV (decodeE_ext hx₀₃ hTy) hwTV hwTy)
      (fun c s₄ _ hs₄ hx₄ hc => ?_)
    refine Runs.unless_jp (fun hct => ?_)
    have hx₀₄ := hx₀₃.trans hx₄
    refine Runs.bind (hI.inst1H hs₄ (decodeE_ext hx₀₄ hB) (decodeE_ext hx₀₄ hV))
      (fun ob s₅ _ hs₅ _ hob => ?_)
    have hwob : Expr.WScoped d (B.instantiate1 V) := Expr.WScoped.instantiate1_gen hwV 0 hwB
    refine (hk.infer s₅ d ob _ hs₅ hob hwob).mono (fun st res _ hres => ?_)
    obtain ⟨W, hW, hwW, hopW⟩ := hres
    have hc' : r.defeq d TV Ty = .ok true := by
      have : SimV r.defeq d TV Ty c := hc
      rw [SimV] at this; rw [this, hct]
    exact ⟨W, hW, hwW, inferBody_letE hopT hopU hopTV hc' hopW⟩
  | app f a =>
    simp only at hdv; rw [hdv] at hd
    obtain ⟨F, A, -, -, rfl⟩ := opt2_eq_some.mp hd
    exact absurd rfl (happ F A)
  | lam ty b =>
    simp only at hdv; rw [hdv] at hd
    obtain ⟨T, B, -, -, rfl⟩ := opt2_eq_some.mp hd
    exact absurd rfl (hlam T B)
  | forallE ty b =>
    simp only at hdv; rw [hdv] at hd
    obtain ⟨T, B, -, -, rfl⟩ := opt2_eq_some.mp hd
    exact absurd rfl (hpi T B)

end ConLecheX86.Link
