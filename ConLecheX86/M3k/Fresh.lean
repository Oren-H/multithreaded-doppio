module

public import ConLecheX86.M3k.Memo
public import ConLecheX86.M3k.Triple
public import ConLecheX86.M2.MarkS

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV}

/-! ## The refresh keeps the invariant -/

/-- At a view with an empty overlay, the marking walk with the store's literal flags keeps every set R
bit set (the walk's visited set starts at the R bits and only grows). -/
theorem resMarkH_bits {st : Store} {V : EnvV} {env : Env} {litNat : Bool} {litStr : Bool × Bool}
    (hok : EnvOKV st V env) (hR : ResOK env st) (hV : V.ovl = [])
    (hN : litNat = true → natLitStored env = true) 
    (hS : (litStr.1 = true → strLitKept env = true) ∧ (litStr.2 = true → byteLitStored env = true))
    {h : Handle} {e : Expr} (hd : st.decodeE h = some e) {b : Bool} {st' : Store}
    (hrun : resMarkH st V litNat litStr h = some (b, st')) :
    ∀ x, st.resBit x = true → st'.resBit x = true := by
  unfold resMarkH at hrun
  have ho : V.ovl.isEmpty = true := List.isEmpty_iff.mpr hV
  simp only [ho, ite_true, Option.map_eq_some_iff] at hrun
  obtain ⟨⟨b', r⟩, hr, heq⟩ := hrun
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hok0 := EnvOKV_res st {} hok
  have hd0 : ({ st with res := {} } : Store).decodeE h = some e := by rw [decodeE_res]; exact hd
  have hI : CrInv ({ st with res := {} } : Store) env st.res st.res :=
    ⟨fun x hx => by
      obtain ⟨e', hd', hp⟩ := hR x hx
      exact ⟨e', by rw [decodeE_res]; exact hd', hp⟩, fun x hx => hx⟩
  obtain ⟨-, -, hgrow⟩ :=
    Kept.crGo_sound hok0 hN hS (VisE.empty _ _) st.res h st.res r b' e hI hr hd0
  exact fun x hx => hgrow x hx

/-- **THE REFRESH AT A PUT KEEPS `KOK`** (the machine's `kr_fresh`): at a key that decodes, the
refresh's result satisfies `KOK`; only `store.res` changes; the store grows; set R bits stay set. -/
theorem KOK.freshFor {s s' : RState} (h : KOK P env fe s) {k : Handle} {e : Expr}
    (hd : s.store.decodeE k = some e) (hr : s.freshFor fe k = some s') :
    KOK P env fe s' ∧ s' = { s with store := s'.store } ∧
      s'.store = { s.store with res := s'.store.res } ∧ Store.Ext s.store s'.store ∧
      (∀ x, s.store.resBit x = true → s'.store.resBit x = true) := by
  unfold RState.freshFor at hr
  split at hr
  · cases hr
    exact ⟨h, rfl, rfl, Store.Ext.refl _, fun _ hx => hx⟩
  · unfold RState.fresh at hr
    split at hr
    · rename_i _ ho
      have hV : fe.ovl = [] := List.isEmpty_iff.mp ho
      obtain ⟨⟨b, st'⟩, hrun, rfl⟩ := Option.map_eq_some_iff.mp hr
      have hP : env = P := Kept.view_env_of_nil hV h.base h.view
      subst hP
      obtain ⟨hm, -, -, -, hx⟩ :=
        Kept.resMarkH_sound h.wf h.view (fun _ => h.res) h.base.natRes h.base.strRes hd hrun
      exact ⟨Kept.KOK.resMarkS h hV hd hrun, rfl, hm, hx,
        resMarkH_bits h.view h.res hV h.base.natRes h.base.strRes hd hrun⟩
    · cases hr
      exact ⟨h, rfl, rfl, Store.Ext.refl _, fun _ hx => hx⟩

theorem KOKL.freshFor {s s' : RState} (h : KOKL P env fe s) {k : Handle} {e : Expr}
    (hd : s.store.decodeE k = some e) (hr : s.freshFor fe k = some s') :
    KOKL P env fe s' ∧ s' = { s with store := s'.store } ∧
      s'.store = { s.store with res := s'.store.res } ∧ Store.Ext s.store s'.store ∧
      (∀ x, s.store.resBit x = true → s'.store.resBit x = true) := by
  obtain ⟨hK, he, hm, hx, hb⟩ := h.toKOK.freshFor hd hr
  exact ⟨h.frame hK (by rw [he]) (by rw [he]) hx (by rw [he]; rfl), he, hm, hx, hb⟩

/-! ## Run equations -/

theorem freshH_run (fe : EnvV) (k : Handle) (s₀ : RState) :
    freshH fe k s₀ =
      match s₀.freshFor fe k with
      | some s' => .ok ((), s')
      | none => .error .exhausted := by
  show (match s₀.freshFor fe k with
    | some s' => set s'
    | none => throw Stop.exhausted : RM Unit) s₀ = _
  cases s₀.freshFor fe k <;> rfl

theorem putUM_run (fe : EnvV) (eager : Bool) (sl : Slot) (k v : Handle) (s₀ : RState) :
    putUM fe eager sl k v s₀ =
      match s₀.freshFor fe k with
      | some s' => .ok ((), s'.putU fe eager sl k v)
      | none => .error .exhausted := by
  show StateT.bind (freshH fe k) (fun _ => modify fun s => s.putU fe eager sl k v) s₀ = _
  unfold StateT.bind
  rw [freshH_run]
  cases s₀.freshFor fe k <;> rfl

theorem putBM_run (fe : EnvV) (eager : Bool) (a b : Handle) (r : Bool) (s₀ : RState) :
    putBM fe eager a b r s₀ =
      match s₀.freshFor fe a with
      | none => .error .exhausted
      | some s₁ =>
        if s₁.store.resBit a then
          match s₁.freshFor fe b with
          | some s₂ => .ok ((), s₂.putB fe eager a b r)
          | none => .error .exhausted
        else .ok ((), s₁.putB fe eager a b r) := by
  show StateT.bind (freshH fe a) (fun _ => StateT.bind get fun s =>
    if s.store.resBit a then StateT.bind (freshH fe b) (fun _ => modify fun s => s.putB fe eager a b r)
    else modify fun s => s.putB fe eager a b r) s₀ = _
  unfold StateT.bind
  rw [freshH_run]
  cases s₀.freshFor fe a with
  | none => rfl
  | some s₁ =>
    dsimp only
    show (if s₁.store.resBit a = true then
      StateT.bind (freshH fe b) (fun _ => modify fun s => s.putB fe eager a b r)
      else modify fun s => s.putB fe eager a b r) s₁ = _
    cases s₁.store.resBit a
    · rfl
    · show StateT.bind (freshH fe b) (fun _ => modify fun s => s.putB fe eager a b r) s₁ = _
      unfold StateT.bind
      rw [freshH_run]
      cases s₁.freshFor fe b <;> rfl

/-- **The unary probe's answer** at a state: the slot read; on a miss in a phase (a non-empty overlay),
the T15 read at the slot's id. -/
@[expose] def probeVal (fe : EnvV) (eager : Bool) (sl : Slot) (k : Handle) (s : RState) : Option Handle :=
  match ((s.memos eager).get sl).get? k with
  | some r => some r
  | none => if !fe.ovl.isEmpty then s.getL (sl.sid eager) k else none

theorem probeU_run (fe : EnvV) (eager : Bool) (sl : Slot) (k : Handle) (s₀ : RState) :
    probeU fe eager sl k s₀ = .ok (probeVal fe eager sl k s₀, s₀) := by
  show (match ((s₀.memos eager).get sl).get? k with
      | some r => (pure (some r) : RM (Option Handle))
      | none => if !fe.ovl.isEmpty then pure (s₀.getL (sl.sid eager) k) else pure none) s₀ = _
  unfold probeVal
  cases ((s₀.memos eager).get sl).get? k with
  | some r => rfl
  | none =>
    dsimp only
    cases (!fe.ovl.isEmpty) <;> rfl

theorem memoU_run (fe : EnvV) (eager : Bool) (sl : Slot) (body : Nat → Handle → RM Handle)
    (d : Nat) (i : Handle) (s₀ : RState) (hk : sl.kept eager = true) :
    memoU fe eager sl body d i s₀ =
      match probeVal fe eager sl i s₀ with
      | some r => .ok (r, s₀)
      | none =>
        match body d i s₀ with
        | .ok (r, s₁) =>
          match s₁.freshFor fe i with
          | some s₂ => .ok (r, s₂.putU fe eager sl i r)
          | none => .error .exhausted
        | .error e => .error e := by
  show (if sl.kept eager = true then
      StateT.bind (probeU fe eager sl i) fun o => match o with
        | some r => pure r
        | none => StateT.bind (body d i) fun r =>
            StateT.bind (putUM fe eager sl i r) fun _ => pure r
    else body d i) s₀ = _
  rw [hk]
  show StateT.bind (probeU fe eager sl i) (fun o => match o with
        | some r => pure r
        | none => StateT.bind (body d i) fun r =>
            StateT.bind (putUM fe eager sl i r) fun _ => pure r) s₀ = _
  unfold StateT.bind
  rw [probeU_run]
  dsimp only
  cases probeVal fe eager sl i s₀ with
  | some r => rfl
  | none =>
    show StateT.bind (body d i) (fun r => StateT.bind (putUM fe eager sl i r) fun _ => pure r) s₀ = _
    unfold StateT.bind
    cases body d i s₀ with
    | error e => rfl
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      show StateT.bind (putUM fe eager sl i r) (fun _ => pure r) s₁ = _
      unfold StateT.bind
      rw [putUM_run]
      dsimp only
      cases s₁.freshFor fe i <;> rfl

/-- A slot the machine does not keep runs its body alone. -/
theorem memoU_not_kept (fe : EnvV) (eager : Bool) (sl : Slot) (body : Nat → Handle → RM Handle)
    (d : Nat) (i : Handle) (hk : sl.kept eager = false) : memoU fe eager sl body d i = body d i := by
  simp only [memoU, hk]
  rfl

theorem putWM_run (fe : EnvV) (eager : Bool) (c : BitVec 64) (k v : Handle) (s₀ : RState) :
    putWM fe eager c k v s₀ =
      if (eager || !s₀.store.resBit k) = true then
        match s₀.freshFor fe k with
        | some s' => .ok ((), s'.putU fe eager .whnf k v)
        | none => .error .exhausted
      else .ok ((), s₀.xPutW (quietAt fe c k s₀) k fun x => { x with whnfP := some v }) := by
  show (if (eager || !s₀.store.resBit k) = true then putUM fe eager .whnf k v
    else modify fun s => s.xPutW (quietAt fe c k s) k fun x => { x with whnfP := some v } : RM Unit) s₀ = _
  cases h : (eager || !s₀.store.resBit k)
  · rfl
  · exact putUM_run fe eager .whnf k v s₀

theorem memoW_run (fe : EnvV) (eager : Bool) (body : Nat → Handle → RM Handle) (d : Nat) (i : Handle) (s₀ : RState) :
    memoW fe eager body d i s₀ =
      match probeVal fe eager .whnf i s₀ with
      | some r => .ok (r, s₀)
      | none =>
        match body d i s₀ with
        | .ok (r, s₁) =>
          if (eager || !s₁.store.resBit i) = true then
            match s₁.freshFor fe i with
            | some s₂ => .ok (r, s₂.putU fe eager .whnf i r)
            | none => .error .exhausted
          else .ok (r, s₁.xPutW (quietAt fe s₀.hm.w.deepSeen i s₁) i fun x => { x with whnfP := some r })
        | .error e => .error e := by
  show StateT.bind (probeU fe eager .whnf i) (fun o => match o with
        | some r => pure r
        | none => StateT.bind get fun s => StateT.bind (body d i) fun r =>
            StateT.bind (putWM fe eager s.hm.w.deepSeen i r) fun _ => pure r) s₀ = _
  unfold StateT.bind
  rw [probeU_run]
  dsimp only
  cases probeVal fe eager .whnf i s₀ with
  | some r => rfl
  | none =>
    show StateT.bind (body d i) (fun r => StateT.bind (putWM fe eager s₀.hm.w.deepSeen i r) fun _ => pure r) s₀ = _
    unfold StateT.bind
    cases body d i s₀ with
    | error e => rfl
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      show StateT.bind (putWM fe eager s₀.hm.w.deepSeen i r) (fun _ => pure r) s₁ = _
      unfold StateT.bind
      rw [putWM_run]
      by_cases hc : (eager || !s₁.store.resBit i) = true
      · rw [ite_eq_left hc]; dsimp only; rw [ite_eq_left hc]
        cases s₁.freshFor fe i <;> rfl
      · rw [ite_eq_right hc]; dsimp only; rw [ite_eq_right hc]; rfl

/-- **The defeq probe's answer** at a state: the lasting entries; on a miss in a phase, unless both keys' R bits are
set, the entries of the current generation. -/
@[expose] def probeBVal (fe : EnvV) (eager : Bool) (a b : Handle) (s : RState) : Option Bool :=
  match (((s.memos eager).defeq).get? (a, b)).or (s.getF eager false (a, b)) with
  | some r => some r
  | none =>
    if !fe.ovl.isEmpty && !(s.store.resBit a && s.store.resBit b) then s.getP eager (a, b) else none

theorem probeB_run (fe : EnvV) (eager : Bool) (a b : Handle) (s₀ : RState) :
    probeB fe eager a b s₀ = .ok (probeBVal fe eager a b s₀, s₀) := by
  show (match (((s₀.memos eager).defeq).get? (a, b)).or (s₀.getF eager false (a, b)) with
      | some r => (pure (some r) : RM (Option Bool))
      | none =>
        if !fe.ovl.isEmpty && !(s₀.store.resBit a && s₀.store.resBit b) then pure (s₀.getP eager (a, b))
        else pure none) s₀ = _
  unfold probeBVal
  cases (((s₀.memos eager).defeq).get? (a, b)).or (s₀.getF eager false (a, b)) with
  | some r => rfl
  | none =>
    dsimp only
    cases (!fe.ovl.isEmpty && !(s₀.store.resBit a && s₀.store.resBit b)) <;> rfl

theorem memoB_run (fe : EnvV) (eager : Bool) (body : Nat → Handle → Handle → RM Bool) (d : Nat)
    (a b : Handle) (s₀ : RState) :
    memoB fe eager body d a b s₀ =
      if a == b then .ok (true, s₀) else
      match probeBVal fe eager a b s₀ with
      | some r => .ok (r, s₀)
      | none =>
        match body d a b s₀ with
        | .ok (r, s₁) =>
          if s₀.store.resBit a && s₀.store.resBit b && s₀.hm.w.mqPlace == -1 then .ok (r, s₁.putBRaw eager (a, b) r) else
          match s₁.freshFor fe a with
          | none => .error .exhausted
          | some s₂ =>
            if s₂.store.resBit a then
              match s₂.freshFor fe b with
              | some s₃ => .ok (r, s₃.putB fe eager a b r)
              | none => .error .exhausted
            else .ok (r, s₂.putB fe eager a b r)
        | .error e => .error e := by
  show (if (a == b) = true then pure true else
    StateT.bind (probeB fe eager a b) (fun o => match o with
        | some r => pure r
        | none => StateT.bind get fun s => StateT.bind (body d a b) fun r =>
            if (s.store.resBit a && s.store.resBit b && s.hm.w.mqPlace == -1) = true then StateT.bind (modify fun s => s.putBRaw eager (a, b) r) fun _ => pure r
            else StateT.bind (putBM fe eager a b r) fun _ => pure r) : RM Bool) s₀ = _
  cases (a == b)
  case true => rfl
  show StateT.bind (probeB fe eager a b) (fun o => match o with
        | some r => pure r
        | none => StateT.bind get fun s => StateT.bind (body d a b) fun r =>
            if (s.store.resBit a && s.store.resBit b && s.hm.w.mqPlace == -1) = true then StateT.bind (modify fun s => s.putBRaw eager (a, b) r) fun _ => pure r
            else StateT.bind (putBM fe eager a b r) fun _ => pure r) s₀ = _
  unfold StateT.bind
  rw [probeB_run]
  dsimp only
  cases probeBVal fe eager a b s₀ with
  | some r => rfl
  | none =>
    show StateT.bind (body d a b) (fun r => if (s₀.store.resBit a && s₀.store.resBit b && s₀.hm.w.mqPlace == -1) = true then StateT.bind (modify fun s => s.putBRaw eager (a, b) r) fun _ => pure r
      else StateT.bind (putBM fe eager a b r) fun _ => pure r) s₀ = _
    unfold StateT.bind
    cases body d a b s₀ with
    | error e => rfl
    | ok p =>
      obtain ⟨r, s₁⟩ := p
      show (if (s₀.store.resBit a && s₀.store.resBit b && s₀.hm.w.mqPlace == -1) = true then StateT.bind (modify fun s => s.putBRaw eager (a, b) r) fun _ => pure r
        else StateT.bind (putBM fe eager a b r) fun _ => pure r) s₁ = _
      cases (s₀.store.resBit a && s₀.store.resBit b && s₀.hm.w.mqPlace == -1)
      case true => rfl
      show StateT.bind (putBM fe eager a b r) (fun _ => pure r) s₁ = _
      unfold StateT.bind
      rw [putBM_run]
      dsimp only
      cases s₁.freshFor fe a with
      | none => rfl
      | some s₂ =>
        dsimp only
        cases s₂.store.resBit a
        · rfl
        · cases s₂.freshFor fe b <;> rfl

theorem storeChainFH_run (fe : EnvV) (eager cheap : Bool) (pend pendC : List Handle) (v : Handle)
    (s₀ : RState) :
    storeChainFH fe eager cheap pend pendC v s₀ =
      if (cheap || pend.isEmpty) = true then .ok ((), s₀)
      else (pend.forM fun k => putUM fe eager .whnfCore k v) s₀ := by
  unfold storeChainFH
  split <;> rfl

/-! ## The wrapper steps -/

/-- **The unary memo wrapper meets the body's triple** (a miss: the body, the refresh at the key, the
policy put). -/
theorem memoU_stepS (henv : EnvWF env) {eager : Bool} {sl : Slot}
    {body : Nat → Handle → RM Handle} (hbody : BodySpecS P env fe eager sl body) :
    BodySpec P env fe (memoU fe eager sl body) (sl.op eager env) := by
  intro s₀ d i e hs hi hw
  cases hk : sl.kept eager
  · rw [memoU_not_kept fe eager sl body d i hk]; exact hbody.body s₀ d i e hs hi hw
  refine triple_iff_run.mpr fun r s' hr => ?_
  rw [memoU_run fe eager sl body d i s₀ hk] at hr
  cases hp : probeVal fe eager sl i s₀ with
  | some r₀ =>
    simp only [hp, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    unfold probeVal at hp
    split at hp
    ·
      rename_i r₁ hl
      cases hp
      obtain ⟨a, b, ha, hb, -, hop⟩ := (hs.memos eager).slotAt sl i _ hl
      rw [hi] at ha; cases ha
      have hrun := hop d hw.to_wscopedB
      exact ⟨hs, Store.Ext.refl _, b, hb, Slot.ws henv sl hrun hw, hrun⟩
    ·
      split at hp
      · obtain ⟨a, b, ha, hb, hop⟩ := hs.lok.getL hk hp
        rw [hi] at ha; cases ha
        have hrun := hop d hw.to_wscopedB
        exact ⟨hs, Store.Ext.refl _, b, hb, Slot.ws henv sl hrun hw, hrun⟩
      · cases hp
  | none =>
    simp only [hp] at hr
    cases hb₁ : body d i s₀ with
    | error x => rw [hb₁] at hr; cases hr
    | ok p =>
      obtain ⟨r₁, s₁⟩ := p
      simp only [hb₁] at hr
      obtain ⟨hs₁, hx₁, ⟨v, hv, hwv, hrun⟩, hct⟩ :=
        triple_iff_run.mp (hbody s₀ d i e hs hi hw) r₁ s₁ hb₁
      have hi₁ : s₁.store.decodeE i = some e := decodeE_ext hx₁ hi
      cases hf : s₁.freshFor fe i with
      | none => simp only [hf] at hr; cases hr
      | some s₂ =>
        simp only [hf, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨hs₂, -, -, hx₂, -⟩ := hs₁.freshFor hi₁ hf
        have hi₂ := decodeE_ext hx₂ hi₁
        have hv₂ := decodeE_ext hx₂ hv
        refine ⟨hs₂.putU henv hi₂ hv₂ hw (fun d' hd' => ?_) (hct.ext hx₂), ?_, ?_⟩
        · rw [Slot.depth_inv henv sl hd' hw.to_wscopedB]; exact hrun
        · rw [RState.store_putU]; exact hx₁.trans hx₂
        · rw [RState.store_putU]; exact ⟨v, hv₂, hwv, hrun⟩

theorem memoW_stepS (henv : EnvWF env) {eager : Bool} {body : Nat → Handle → RM Handle} (hbody : BodySpecS P env fe eager .whnf body) :
    BodySpec P env fe (memoW fe eager body) (Slot.whnf.op eager env) := by
  intro s₀ d i e hs hi hw
  have hU := memoU_stepS henv hbody s₀ d i e hs hi hw
  refine triple_iff_run.mpr fun r s' hr => ?_
  have hk : Slot.whnf.kept eager = true := by cases eager <;> rfl
  rw [memoW_run fe eager body d i s₀] at hr
  have hU' := triple_iff_run.mp hU r s'
  rw [memoU_run fe eager .whnf body d i s₀ hk] at hU'
  cases hp : probeVal fe eager .whnf i s₀ with
  | some r₀ =>
    rw [hp] at hr hU'
    exact hU' hr
  | none =>
    rw [hp] at hr hU'
    dsimp only at hr hU'
    cases hb₁ : body d i s₀ with
    | error x => rw [hb₁] at hr; cases hr
    | ok p =>
      obtain ⟨r₁, s₁⟩ := p
      rw [hb₁] at hr hU'
      dsimp only at hr hU'
      by_cases hc : (eager || !s₁.store.resBit i) = true
      · rw [ite_eq_left hc] at hr
        exact hU' hr
      ·
        rw [ite_eq_right hc] at hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hc' : eager = false ∧ s₁.store.resBit i = true := by revert hc; cases eager <;> cases s₁.store.resBit i <;> simp
        obtain ⟨rfl, hbit⟩ := hc'
        obtain ⟨hs₁, hx₁, ⟨v, hv, hwv, hrun⟩, hct⟩ := triple_iff_run.mp (hbody s₀ d i e hs hi hw) r₁ s₁ hb₁
        have hi₁ : s₁.store.decodeE i = some e := decodeE_ext hx₁ hi
        refine ⟨hs₁.xPutW henv _ hbit hi₁ hv hw (fun d' hd' => ?_) hct, ?_, ?_⟩
        · rw [Slot.depth_inv henv .whnf hd' hw.to_wscopedB]; exact hrun
        · rw [RState.xPutW_store]; exact hx₁
        · rw [RState.xPutW_store]; exact ⟨v, hv, hwv, hrun⟩

/-- The same at a slot that asks nothing beside the answer. -/
theorem memoU_step (henv : EnvWF env) {eager : Bool} {sl : Slot} {body : Nat → Handle → RM Handle} (hbody : BodySpec P env fe body (sl.op eager env))
    (hsl : sl ≠ .whnf := by decide) : BodySpec P env fe (memoU fe eager sl body) (sl.op eager env) := memoU_stepS henv (hbody.slot hsl)

/-- **The defeq memo wrapper meets the body's triple** (a miss: the body, the refresh at `a`, on a
set bit the refresh at `b`, the policy put). -/
theorem memoB_step (henv : EnvWF env) {eager : Bool}
    {body : Nat → Handle → Handle → RM Bool}
    (hbody : BodySpecV P env fe body (isDefEqCore .verified eager env)) :
    BodySpecV P env fe (memoB fe eager body) (isDefEqCore .verified eager env) := by
  intro s₀ d i j a b hs hi hj hwa hwb
  refine triple_iff_run.mpr fun r s' hr => ?_
  rw [memoB_run] at hr
  by_cases hij : (i == j) = true
  ·
    rw [ite_eq_left hij] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hab : (a == b) = true := by rw [beq_decodeE hs.wf hi hj]; exact hij
    refine ⟨hs, Store.Ext.refl _, ?_⟩
    show isDefEqCore .verified eager env d a b = .ok true
    rw [isDefEqCore_unfold]
    unfold defeqBody
    rw [ite_eq_left hab]
    rfl
  rw [ite_eq_right hij] at hr
  cases hl : probeBVal fe eager i j s₀ with
  | some r₀ =>
    simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    unfold probeBVal at hl
    split at hl
    ·
      rename_i r₁ hl'
      cases hl
      obtain ⟨ea, eb, ha, hb, -, -, hop⟩ := (hs.toKOK.memos eager).lasting (RState.lasting_look hl') s₀.store.ctx
      change s₀.store.decodeE i = some ea at ha
      change s₀.store.decodeE j = some eb at hb
      rw [hi] at ha; cases ha
      rw [hj] at hb; cases hb
      exact ⟨hs, Store.Ext.refl _, hop.1 (fun h => hij (beq_iff_eq.mpr h)) d hwa.to_wscopedB hwb.to_wscopedB⟩
    ·
      split at hl
      · obtain ⟨ea, eb, ha, hb, hop⟩ := hs.lok.getP hl
        rw [hi] at ha; cases ha
        rw [hj] at hb; cases hb
        exact ⟨hs, Store.Ext.refl _, hop.1 (fun h => hij (beq_iff_eq.mpr h)) d hwa.to_wscopedB hwb.to_wscopedB⟩
      · cases hl
  | none =>
    simp only [hl] at hr
    cases hb₁ : body d i j s₀ with
    | error x => rw [hb₁] at hr; cases hr
    | ok p =>
      obtain ⟨r₁, s₁⟩ := p
      simp only [hb₁] at hr
      obtain ⟨hs₁, hx₁, hrun⟩ :=
        triple_iff_run.mp (hbody s₀ d i j a b hs hi hj hwa hwb) r₁ s₁ hb₁
      have hop : ∀ d', Expr.wscopedB d' a = true → Expr.wscopedB d' b = true →
          isDefEqCore .verified eager env d' a b = .ok r₁ := fun d' ha' hb' => by
        rw [isDefEqCore_depth_inv henv ha' hb' hwa.to_wscopedB hwb.to_wscopedB]; exact hrun
      by_cases hclear : (s₀.store.resBit i && s₀.store.resBit j && s₀.hm.w.mqPlace == -1) = true
      ·
        rw [ite_eq_left hclear] at hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [Bool.and_eq_true] at hclear
        refine ⟨hs₁.putClear henv (decodeE_ext hx₁ hi) (decodeE_ext hx₁ hj) (hs.toKOK.res_of_bit hclear.1.1 hi) (hs.toKOK.res_of_bit hclear.1.2 hj) hwa hwb ?_, ?_, hrun⟩
        · exact ⟨fun _ => hop, fun h => absurd (beq_iff_eq.mpr h) hij⟩
        · rw [RState.store_putBRaw]; exact hx₁
      rw [ite_eq_right hclear] at hr
      cases hf : s₁.freshFor fe i with
      | none => simp only [hf] at hr; cases hr
      | some s₂ =>
        simp only [hf] at hr
        obtain ⟨hs₂, -, -, hx₂, -⟩ := hs₁.freshFor (decodeE_ext hx₁ hi) hf
        have hx₁₂ := hx₁.trans hx₂
        split at hr
        · cases hg : s₂.freshFor fe j with
          | none => simp only [hg] at hr; cases hr
          | some s₃ =>
            simp only [hg, Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            obtain ⟨hs₃, -, -, hx₃, -⟩ := hs₂.freshFor (decodeE_ext hx₁₂ hj) hg
            have hx₁₃ := hx₁₂.trans hx₃
            refine ⟨hs₃.putB henv (decodeE_ext hx₁₃ hi) (decodeE_ext hx₁₃ hj) hwa hwb ⟨fun _ => hop, fun h => absurd (beq_iff_eq.mpr h) hij⟩, ?_, hrun⟩
            rw [RState.store_putB]; exact hx₁₃
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine ⟨hs₂.putB henv (decodeE_ext hx₁₂ hi) (decodeE_ext hx₁₂ hj) hwa hwb ⟨fun _ => hop, fun h => absurd (beq_iff_eq.mpr h) hij⟩, ?_, hrun⟩
          rw [RState.store_putB]; exact hx₁₂

/-- **The whnf slot**: easy cases answer themselves before the memo (con-leche `whnfI`). -/
theorem whnfSlot_step (henv : EnvWF env) {eager : Bool} {body : Nat → Handle → RM Handle}
    (hbody : BodySpecS P env fe eager .whnf body) :
    BodySpec P env fe (fun d i => do
        if (← get).store.isWhnfEasy i then pure i
        else memoW fe eager body d i) (whnf .verified eager env) := by
  intro s₀ d i e hs hi hw
  refine triple_iff_run.mpr fun r s' hr => ?_
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.bind] at hr
  split at hr
  · rename_i he
    simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have heasy := Store.isWhnfEasy_decodeE hi he
    exact ⟨hs, Store.Ext.refl _, e, hi, hw, Cached.whnf_easy (mode := .verified) (eager := eager)
      (env := env) (d := d) heasy⟩
  · exact triple_iff_run.mp (memoW_stepS henv hbody s₀ d i e hs hi hw) r s' hr

/-! ## The chain store with the refresh (the machine's `kr_wcore_put` per key) -/

/-- The chain's loop: every key refreshed and put, in order, keeps `KOK`; the store changes only in
`res` and grows. -/
theorem KOK.forM_putUM (henv : EnvWF env) {eager : Bool} {v : Handle} {b : Expr} :
    ∀ {pend : List Handle} {s s' : RState}, KOK P env fe s → s.store.decodeE v = some b →
      (∀ k ∈ pend, ∃ a, s.store.decodeE k = some a ∧ (∃ d, Expr.WScoped d a) ∧
        ∀ d, Expr.wscopedB d a = true → whnfCore .verified eager env d a = .ok b) →
      (pend.forM fun k => putUM fe eager .whnfCore k v) s = .ok ((), s') →
      KOK P env fe s' ∧ s'.store = { s.store with res := s'.store.res } ∧ Store.Ext s.store s'.store
  | [], s, s', h, _, _, hr => by
    change (pure () : RM Unit) s = .ok ((), s') at hr
    cases hr
    exact ⟨h, rfl, Store.Ext.refl _⟩
  | k :: ks, s, s', h, hv, hp, hr => by
    change (putUM fe eager .whnfCore k v >>= fun _ => ks.forM fun k => putUM fe eager .whnfCore k v) s =
      .ok ((), s') at hr
    obtain ⟨u, s₁, h1, h2⟩ := rm_bind_run hr
    rw [putUM_run] at h1
    obtain ⟨a, ha, ⟨d₀, hw⟩, hop⟩ := hp k List.mem_cons_self
    cases hf : s.freshFor fe k with
    | none => simp only [hf] at h1; cases h1
    | some s₂ =>
      simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨hs₂, -, hm₂, hx₂, -⟩ := h.freshFor ha hf
      have hs₁ : KOK P env fe (s₂.putU fe eager .whnfCore k v) :=
        hs₂.putU henv (decodeE_ext hx₂ ha) (decodeE_ext hx₂ hv) hw hop
      have hst := RState.store_putU s₂ fe eager .whnfCore k v
      obtain ⟨hs', hm', hx'⟩ := KOK.forM_putUM henv hs₁ (by rw [hst]; exact decodeE_ext hx₂ hv)
        (fun k' hk' => by
          obtain ⟨a', ha', hw', hop'⟩ := hp k' (List.mem_cons_of_mem k hk')
          exact ⟨a', by rw [hst]; exact decodeE_ext hx₂ ha', hw', hop'⟩) h2
      rw [hst] at hm' hx'
      refine ⟨hs', ?_, hx₂.trans hx'⟩
      rw [hm', hm₂]

/-- **A finished chain with the refresh keeps `KOK`**: every key backed by the chain's answer; the
store changes only in `res` and grows. -/
theorem KOK.storeChainF {s s' : RState} (h : KOK P env fe s) (henv : EnvWF env) {eager cheap : Bool}
    {pend pendC : List Handle} {v : Handle} {b : Expr} (hv : s.store.decodeE v = some b)
    (hp : ∀ k ∈ pend, ∃ a, s.store.decodeE k = some a ∧ (∃ d, Expr.WScoped d a) ∧
      ∀ d, Expr.wscopedB d a = true → whnfCore .verified eager env d a = .ok b)
    (hr : storeChainFH fe eager cheap pend pendC v s = .ok ((), s')) :
    KOK P env fe s' ∧ s'.store = { s.store with res := s'.store.res } ∧
      Store.Ext s.store s'.store := by
  rw [storeChainFH_run] at hr
  split at hr
  · cases hr
    exact ⟨h, rfl, Store.Ext.refl _⟩
  · exact KOK.forM_putUM henv h hv hp hr

/-! ### The same over `KOKL` -/

/-- The chain's loop: every key refreshed and put, in order, keeps `KOK`; the store changes only in
`res` and grows. -/
theorem KOKL.forM_putUM (henv : EnvWF env) {eager : Bool} {v : Handle} {b : Expr} :
    ∀ {pend : List Handle} {s s' : RState}, KOKL P env fe s → s.store.decodeE v = some b →
      (∀ k ∈ pend, ∃ a, s.store.decodeE k = some a ∧ (∃ d, Expr.WScoped d a) ∧
        ∀ d, Expr.wscopedB d a = true → whnfCore .verified eager env d a = .ok b) →
      (pend.forM fun k => putUM fe eager .whnfCore k v) s = .ok ((), s') →
      KOKL P env fe s' ∧ s'.store = { s.store with res := s'.store.res } ∧ Store.Ext s.store s'.store
  | [], s, s', h, _, _, hr => by
    change (pure () : RM Unit) s = .ok ((), s') at hr
    cases hr
    exact ⟨h, rfl, Store.Ext.refl _⟩
  | k :: ks, s, s', h, hv, hp, hr => by
    change (putUM fe eager .whnfCore k v >>= fun _ => ks.forM fun k => putUM fe eager .whnfCore k v) s =
      .ok ((), s') at hr
    obtain ⟨u, s₁, h1, h2⟩ := rm_bind_run hr
    rw [putUM_run] at h1
    obtain ⟨a, ha, ⟨d₀, hw⟩, hop⟩ := hp k List.mem_cons_self
    cases hf : s.freshFor fe k with
    | none => simp only [hf] at h1; cases h1
    | some s₂ =>
      simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨hs₂, -, hm₂, hx₂, -⟩ := h.freshFor ha hf
      have hs₁ : KOKL P env fe (s₂.putU fe eager .whnfCore k v) :=
        hs₂.putU henv (decodeE_ext hx₂ ha) (decodeE_ext hx₂ hv) hw hop
      have hst := RState.store_putU s₂ fe eager .whnfCore k v
      obtain ⟨hs', hm', hx'⟩ := KOKL.forM_putUM henv hs₁ (by rw [hst]; exact decodeE_ext hx₂ hv)
        (fun k' hk' => by
          obtain ⟨a', ha', hw', hop'⟩ := hp k' (List.mem_cons_of_mem k hk')
          exact ⟨a', by rw [hst]; exact decodeE_ext hx₂ ha', hw', hop'⟩) h2
      rw [hst] at hm' hx'
      refine ⟨hs', ?_, hx₂.trans hx'⟩
      rw [hm', hm₂]

/-- **A finished chain with the refresh keeps `KOK`**: every key backed by the chain's answer; the
store changes only in `res` and grows. -/
theorem KOKL.storeChainF {s s' : RState} (h : KOKL P env fe s) (henv : EnvWF env) {eager cheap : Bool}
    {pend pendC : List Handle} {v : Handle} {b : Expr} (hv : s.store.decodeE v = some b)
    (hp : ∀ k ∈ pend, ∃ a, s.store.decodeE k = some a ∧ (∃ d, Expr.WScoped d a) ∧
      ∀ d, Expr.wscopedB d a = true → whnfCore .verified eager env d a = .ok b)
    (hr : storeChainFH fe eager cheap pend pendC v s = .ok ((), s')) :
    KOKL P env fe s' ∧ s'.store = { s.store with res := s'.store.res } ∧
      Store.Ext s.store s'.store := by
  rw [storeChainFH_run] at hr
  split at hr
  · cases hr
    exact ⟨h, rfl, Store.Ext.refl _⟩
  · exact KOKL.forM_putUM henv h hv hp hr

end ConLecheX86.Link
