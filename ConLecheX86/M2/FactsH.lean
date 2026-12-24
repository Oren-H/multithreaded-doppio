-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.Names
public import ConLecheX86.M2.Facts

@[expose] public section

namespace ConLecheX86.Model.Kept

open ConLeche ConLecheX86.Model

/-- `n` is stored as a constructor (by its name word). -/
def isCtorH (st : Store) (E : EnvT) (n : Handle) : Bool :=
  match E.findH st n with
  | some (.ctorInfo ..) => true
  | _ => false

/-- A recursor's rules are at stored constructors (true for every other record). -/
def recRulesH (st : Store) (E : EnvT) : CInfoH → Bool
  | .recInfo _ _ _ _ rules => rules.all fun r => isCtorH st E r.ctor
  | _ => true

/-- `Nat`'s three names declared together or not at all. -/
def natTrioH (st : Store) (E : EnvT) (wk : Wk) : Bool :=
  !(E.declared st (wk.get .natName) || E.declared st (wk.get .natZeroName) ||
      E.declared st (wk.get .natSuccName)) ||
    (E.declared st (wk.get .natName) && E.declared st (wk.get .natZeroName) &&
      E.declared st (wk.get .natSuccName))

/-- `Nat.beq`/`Nat.ble` declared → both `Bool` constructors declared. -/
def boolH (st : Store) (E : EnvT) (wk : Wk) : Bool :=
  !(E.declared st (wk.get .natBeqName) || E.declared st (wk.get .natBleName)) ||
    (E.declared st (wk.get .boolTrueName) && E.declared st (wk.get .boolFalseName))

/-- **D2's check on handles**: at the store `st'` and the table `E'` after the install of a record, whose
table before the install was `E`. -/
def factsOkH (st' : Store) (E E' : EnvT) (wk : Wk) : Bool :=
  natTrioH st' E' wk && boolH st' E' wk &&
    (E'.consts.toList.drop E.consts.size).all (recRulesH st' E') &&
    (E'.tables.toList.drop E.tables.size).all fun t => E'.declared st' t.ctor

end ConLecheX86.Model.Kept

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Kept

/-- A record found by the name word decodes (under `EnvOK`). -/
theorem findH_decodes {st : Store} {E : EnvT} {env : Env} (hok : EnvOK st E env) {n : Handle}
    {c : CInfoH} (hc : E.findH st n = some c) : (st.decCI c).isSome = true := by
  have hw : st.declOf n ≠ 0 := by
    intro h0
    simp [EnvT.findH, h0] at hc
  obtain ⟨N, c', -, hc', hci⟩ := hok.word n hw
  rw [hc] at hc'
  cases hc'
  exact hci

/-- **`declared` is con-leche's lookup** (under `EnvOK`). -/
theorem declared_iff {st : Store} {E : EnvT} {env : Env} (hok : EnvOK st E env) {n : Handle} {N : Name}
    (hN : st.decodeN n = some N) : E.declared st n = (env.find? N).isSome := by
  have hf := hok.find n N hN
  unfold EnvT.declared
  cases hc : E.findH st n with
  | none =>
    rw [hc] at hf
    simp only [Option.bind_none] at hf
    rw [← hf]; rfl
  | some c =>
    rw [hc] at hf
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (findH_decodes hok hc)
    simp only [Option.bind_some, hci] at hf
    rw [← hf]; rfl

/-- **A constructor by the name word is a constructor in con-leche's environment.** -/
theorem isCtorH_spec {st : Store} {E : EnvT} {env : Env} (hok : EnvOK st E env) {n : Handle} {N : Name}
    (hN : st.decodeN n = some N) (h : isCtorH st E n = true) : isCtorAt env N = true := by
  have hf := hok.find n N hN
  unfold isCtorH at h
  split at h
  · next v nP nF T hc =>
    rw [hc] at hf
    have hd := findH_decodes hok hc
    cases hcv : st.decCV v with
    | none => simp [Store.decCI, hcv] at hd
    | some cv =>
      cases hT : st.decodeN T with
      | none => simp [Store.decCI, hcv, hT] at hd
      | some TN =>
        simp [Store.decCI, hcv, hT] at hf
        unfold isCtorAt
        rw [← hf]
  · exact nomatch h

/-- A member of a `mapM` image comes from a member of the list. -/
theorem mem_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact absurd hy (by simp)
  | x :: xs, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some bs =>
        simp [hx, hxs] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · obtain ⟨x', hx', hfx'⟩ := mem_of_mapM hxs y hy'
          exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

theorem recRulesH_spec {st : Store} {E : EnvT} {env : Env} (hok : EnvOK st E env) {c : CInfoH}
    {ci : ConstantInfo} (hd : st.decCI c = some ci) (h : recRulesH st E c = true) :
    recRulesB env ci = true := by
  cases c with
  | recInfo v mI rP isK rs =>
    cases hcv : st.decCV v with
    | none => simp [Store.decCI, hcv] at hd
    | some cv =>
      cases hrs : rs.mapM st.decRule with
      | none => simp [Store.decCI, hcv, hrs] at hd
      | some rules =>
        simp [Store.decCI, hcv, hrs] at hd
        subst hd
        simp only [recRulesH, List.all_eq_true] at h
        simp only [recRulesB, List.all_eq_true]
        intro r hr
        obtain ⟨rh, hrh, hdr⟩ := mem_of_mapM hrs r hr
        cases hN : st.decodeN rh.ctor with
        | none => simp [Store.decRule, hN] at hdr
        | some N =>
          cases hfi : st.decFire rh.fire with
          | none => simp [Store.decRule, hN, hfi] at hdr
          | some fi =>
            cases hrhs : st.decodeE rh.rhs with
            | none => simp [Store.decRule, hN, hfi, hrhs] at hdr
            | some rhs =>
              simp [Store.decRule, hN, hfi, hrhs] at hdr
              subst hdr
              exact isCtorH_spec hok hN (h rh hrh)
  | axiomInfo v =>
    cases hcv : st.decCV v <;> simp [Store.decCI, hcv] at hd
    subst hd; rfl
  | defnInfo v x hint =>
    cases hcv : st.decCV v <;> cases hx : st.decodeE x <;> simp [Store.decCI, hcv, hx] at hd
    subst hd; rfl
  | thmInfo v =>
    cases hcv : st.decCV v <;> simp [Store.decCI, hcv] at hd
    subst hd; rfl
  | indInfo v caps =>
    cases hcv : st.decCV v <;> cases hc : st.decCaps caps <;> simp [Store.decCI, hcv, hc] at hd
    subst hd; rfl
  | ctorInfo v nP nF T =>
    cases hcv : st.decCV v <;> cases hT : st.decodeN T <;> simp [Store.decCI, hcv, hT] at hd
    subst hd; rfl

/-- **The link of D2's check on handles**: at the decoded environment `env'` after the install, the four
facts `Facts.of_push` takes, for `L`, `Q` the decodes of the added slices. -/
theorem factsOkH_sound {st' : Store} {E E' : EnvT} {wk : Wk} {env' : Env} {L : List ConstantInfo}
    {Q : List ProjTable} (hok : EnvOK st' E' env') (hwk : WkOK st' wk)
    (hL : (E'.consts.toList.drop E.consts.size).mapM st'.decCI = some L)
    (hQ : (E'.tables.toList.drop E.tables.size).mapM st'.decPT = some Q)
    (hf : factsOkH st' E E' wk = true) :
    natTrioB env' = true ∧ boolB env' = true ∧ (∀ c ∈ L, recRulesB env' c = true) ∧
      ∀ t ∈ Q, (env'.find? t.ctor).isSome = true := by
  simp only [factsOkH, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨hN, hB⟩, hR⟩, hT⟩ := hf
  have d := fun k => declared_iff hok (hwk k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [natTrioH, d] at hN
    exact hN
  · simp only [boolH, d] at hB
    exact hB
  · intro c hc
    obtain ⟨ch, hch, hdc⟩ := mem_of_mapM hL c hc
    exact recRulesH_spec hok hdc (hR ch hch)
  · intro t ht
    obtain ⟨th, hth, hdt⟩ := mem_of_mapM hQ t ht
    have hTt := hT th hth
    cases hN' : st'.decodeN th.ctor with
    | none =>
      cases hs : st'.decodeN th.structName <;> simp [Store.decPT, hN', hs] at hdt
    | some N =>
      have hctor : t.ctor = N := by
        cases hs : st'.decodeN th.structName <;>
          cases hl : st'.decNs th.levelParams <;>
          cases hb : th.bodies.toList.mapM st'.decodeE <;>
          simp [Store.decPT, hN', hs, hl, hb] at hdt
        subst hdt; rfl
      rw [hctor, ← declared_iff hok hN']
      exact hTt

/-- **The fold invariant across one install, from the handle check** (`Facts.of_push` with
`factsOkH_sound`): the install's link gives `hwf`, `hpush`, `hfind`, `hok`, `hL`, `hQ`. -/
theorem Facts.of_factsOkH {E₀ E₀' : Env} {st' : Store} {E E' : EnvT} {wk : Wk}
    {L : List ConstantInfo} {Q : List ProjTable} (hF : Facts E₀) (hwf : EnvWF E₀')
    (hpush : E₀' = E₀.pushDelta L Q) (hfind : ∀ n ci, E₀.find? n = some ci → E₀'.find? n = some ci)
    (hok : EnvOK st' E' E₀') (hwk : WkOK st' wk)
    (hL : (E'.consts.toList.drop E.consts.size).mapM st'.decCI = some L)
    (hQ : (E'.tables.toList.drop E.tables.size).mapM st'.decPT = some Q)
    (hf : factsOkH st' E E' wk = true) (hRL : ∀ c ∈ L, ConstResT E₀' c)
    (hRQ : ∀ t ∈ Q, ∀ b ∈ t.bodies, ResT E₀' b) (hT : HeadEnv E₀') : Facts E₀' :=
  have h := factsOkH_sound hok hwk hL hQ hf
  hF.of_push hwf hpush hfind h.1 h.2.1 h.2.2.1 hT hRL hRQ

end ConLecheX86.Link.Kept
