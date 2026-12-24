-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
module

public import ConLecheX86.M3k.Memo
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M3a.LevelInstLink
public import ConLecheX86.Level.Exact
public import ConLecheX86.Level.FormEq

public section

namespace ConLecheX86.Link
open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV}

syntax "m3k_simp" ("[" Lean.Parser.Tactic.simpLemma,* "]")? ("at" Lean.Parser.Tactic.locationHyp)? : tactic
macro_rules
  | `(tactic| m3k_simp $[[$ls,*]]? $[at $loc]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    match loc with
    | some loc =>
      `(tactic| simp [$ls,*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, set,
        StateT.set, MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
        at $loc)
    | none =>
      `(tactic| simp [$ls,*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, set,
        StateT.set, MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet])

/-! ## The level equivalence of a level with itself -/

/-- con-leche's `Level.isEquiv` answers `true` on equal levels (its pointer-first disjunct). -/
theorem Level.isEquiv_self (l : Level) : Level.isEquiv l l = true := by
  simp [ConLeche.Level.isEquiv]

/-- A pointwise decode of a cons list: the head and the tail decode. -/
private theorem mapM_cons_eq_some' {α β : Type} {f : α → Option β} {a : α} {as : List α}
    {bs : List β} (h : (a :: as).mapM f = some bs) :
    ∃ b bs', f a = some b ∧ as.mapM f = some bs' ∧ bs = b :: bs' := by
  simp only [List.mapM_cons] at h
  cases ha : f a with
  | none => simp [ha] at h
  | some b =>
    cases has : as.mapM f with
    | none => simp [ha, has] at h
    | some bs' =>
      simp [ha, has] at h
      exact ⟨b, bs', rfl, rfl, h.symm⟩

/-! ## The level-equivalence memo -/

/-- **The law of T12's write** (a direct-mapped cell, overwritten): a probe after a put answers the
put entry or what it answered before (the overwritten key only stops answering). -/
theorem RState.eqv_putEqv {s : RState} {k k' : Handle × Handle} {b b' : Bool}
    (h : (s.putEqv k b).eqv.get? k' = some b') : (k = k' ∧ b = b') ∨ s.eqv.get? k' = some b' := by
  have e1 : (s.putEqv k b).eqv.get? k' =
      match (s.leqvC.insert (leqvSlot s.sideLog k) (k, b))[leqvSlot s.sideLog k']? with
      | some (k'', b'') => if k'' == k' then some b'' else none
      | none => none := rfl
  have e2 : s.eqv.get? k' =
      match s.leqvC[leqvSlot s.sideLog k']? with
      | some (k'', b'') => if k'' == k' then some b'' else none
      | none => none := rfl
  rw [e1] at h
  rw [e2]
  generalize leqvSlot s.sideLog k = i at h
  generalize leqvSlot s.sideLog k' = j at h ⊢
  rw [Std.HashMap.getElem?_insert] at h
  by_cases hij : (i == j) = true
  · rw [ite_eq_left hij] at h
    dsimp only at h
    by_cases hk : (k == k') = true
    · rw [ite_eq_left hk] at h
      cases h
      exact Or.inl ⟨eq_of_beq hk, rfl⟩
    · rw [ite_eq_right hk] at h
      cases h
  · rw [ite_eq_right hij] at h
    exact Or.inr h

/-- A put of a backed `eqv` entry keeps the invariant. -/
theorem KOK.putEqv {s : RState} (h : KOK P env fe s) {u v : Handle} {lu lv : Level} {b : Bool}
    (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some lv)
    (hb : Level.isEquiv lu lv = b) :
    KOK P env fe (s.putEqv (u, v) b) := by
  refine { h with eqv := ?_ }
  intro u' v' b' hget
  rcases RState.eqv_putEqv hget with ⟨hk, rfl⟩ | hget
  · cases hk; exact ⟨lu, lv, hu, hv, hb⟩
  · exact h.eqv u' v' b' hget

/-- A hit of the `eqv` memo at decoded keys answers `Level.isEquiv`. -/
theorem KOK.eqv_hit {s : RState} (h : KOK P env fe s) {u v : Handle} {lu lv : Level} {b : Bool}
    (hget : s.eqv.get? (u, v) = some b) (hu : s.store.decodeL u = some lu)
    (hv : s.store.decodeL v = some lv) : Level.isEquiv lu lv = b := by
  obtain ⟨lu', lv', hu', hv', hb⟩ := h.eqv u v b hget
  rw [hu] at hu'; cases hu'
  rw [hv] at hv'; cases hv'
  exact hb

/-! ## The instantiation memo -/

/-- A put of a backed `inst` entry keeps the invariant. -/
theorem KOK.putInst {s : RState} (h : KOK P env fe s) {k : Handle} {vs : List Handle} {d : Nat}
    {r : Handle} {e : Expr} {es : List Expr} (hk : s.store.decodeE k = some e)
    (hvs : s.store.decodeList vs = some es) (hr : s.store.decodeE r = some (Expr.instantiateList e es d)) :
    KOK P env fe { s with inst := s.inst.put (k, vs, d) r } := by
  refine { h with inst := ?_ }
  intro k' vs' d' r' hget
  rcases Memo.get?_put hget with ⟨hkey, rfl⟩ | hget
  · cases hkey; exact keptInst (G := s.store.ctx) h.wf hk hvs hr
  · exact h.inst k' vs' d' r' hget

/-- A hit of the `inst` memo at a decoded key answers `Expr.instantiateList` of the decodes. -/
theorem KOK.inst_hit {s : RState} (h : KOK P env fe s) {k : Handle} {vs : List Handle} {d : Nat}
    {r : Handle} {e : Expr} {es : List Expr} (hget : s.inst.get? (k, vs, d) = some r)
    (hk : s.store.decodeE k = some e) (hvs : s.store.decodeList vs = some es) :
    s.store.decodeE r = some (Expr.instantiateList e es d) := by
  obtain ⟨e', es', hk', hvs', hr⟩ : ∃ e es, s.store.decodeE k = some e ∧ s.store.decodeList vs = some es ∧
      s.store.decodeE r = some (Expr.instantiateList e es d) := h.inst k vs d r hget s.store.ctx
  rw [hk] at hk'; cases hk'
  rw [hvs] at hvs'; cases hvs'
  exact hr

/-- The run equation of `probeInst`. -/
theorem probeInst_run (k : Handle × List Handle × Nat) (s : RState) :
    probeInst k s = .ok (s.inst.get? k, s) := rfl

/-- The run equation of `putInst`. -/
theorem putInst_run (k : Handle × List Handle × Nat) (v : Handle) (s : RState) :
    putInst k v s = .ok ((), { s with inst := s.inst.put k v }) := rfl

/-! ## The level memos `lsimp` and `lnz` -/

/-- A put of a backed `lsimp` entry keeps the invariant. -/
theorem KOK.putLsimp {s : RState} (h : KOK P env fe s) {u v : Handle} {lu : Level}
    (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some (Level.simplify lu)) :
    KOK P env fe { s with lsimp := s.lsimp.put u v } := by
  refine { h with lsimp := ?_ }
  intro u' v' hget
  rcases Memo.get?_put hget with ⟨rfl, rfl⟩ | hget
  · exact ⟨lu, hu, hv⟩
  · exact h.lsimp u' v' hget

/-- A hit of the `lsimp` memo at a decoded key answers `Level.simplify` of the decode. -/
theorem KOK.lsimp_hit {s : RState} (h : KOK P env fe s) {u v : Handle} {lu : Level}
    (hget : s.lsimp.get? u = some v) (hu : s.store.decodeL u = some lu) :
    s.store.decodeL v = some (Level.simplify lu) := by
  obtain ⟨lu', hu', hv⟩ := h.lsimp u v hget
  rw [hu] at hu'; cases hu'
  exact hv

/-- A put of a backed `lnz` entry keeps the invariant. -/
theorem KOK.putLnz {s : RState} (h : KOK P env fe s) {u : Handle} {lu : Level} {b : Bool}
    (hu : s.store.decodeL u = some lu) (hb : b = Level.isNonZero lu) :
    KOK P env fe { s with lnz := s.lnz.put u b } := by
  refine { h with lnz := ?_ }
  intro u' b' hget
  rcases Memo.get?_put hget with ⟨rfl, rfl⟩ | hget
  · exact ⟨lu, hu, hb⟩
  · exact h.lnz u' b' hget

/-- A hit of the `lnz` memo at a decoded key answers `Level.isNonZero` of the decode. -/
theorem KOK.lnz_hit {s : RState} (h : KOK P env fe s) {u : Handle} {lu : Level} {b : Bool}
    (hget : s.lnz.get? u = some b) (hu : s.store.decodeL u = some lu) :
    b = Level.isNonZero lu := by
  obtain ⟨lu', hu', hb⟩ := h.lnz u b hget
  rw [hu] at hu'; cases hu'
  exact hb

/-! ## Run steps of `RM` (private; the forms the level walks unfold to) -/

private theorem lv_bind_ok {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {r : β}
    (h : StateT.bind x f s = .ok (r, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => obtain ⟨a, s₁⟩ := p; rw [hx] at h; exact ⟨a, s₁, rfl, h⟩

private theorem lv_get_bind {β : Type} (f : RState → RM β) (s : RState) :
    StateT.bind (StateT.get : RM RState) f s = f s s := rfl

private theorem lv_pure_ok {α : Type} {a r : α} {s s' : RState} (h : (pure a : RM α) s = .ok (r, s')) :
    r = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem lv_modify_ok {f : RState → RState} {a : PUnit} {s s' : RState}
    (h : (modify f : RM PUnit) s = .ok (a, s')) : s' = f s := by
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- A level handle that decodes has a level view. -/
theorem viewL_some_of_decodeL {st : Store} {h : Handle} {l : Level} (hd : st.decodeL h = some l) :
    ∃ w, st.viewL? h = some w := by
  cases hv : st.viewL? h with
  | none => rw [Store.decodeL.eq_def, hv] at hd; cases hd
  | some w => exact ⟨w, rfl⟩

/-! ## The level intern -/

/-- The run of `internLH`: M1's intern, its store put in the state. -/
theorem internLH_ok {v : NodeL} {s s' : RState} {h : Handle} (hr : internLH v s = .ok (h, s')) :
    ∃ st', s.store.intern (.l v) = some (h, st') ∧ s' = { s with store := st' } := by
  unfold internLH at hr
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.bind, modify, modifyGet, MonadStateOf.modifyGet, throw, throwThe,
    MonadExceptOf.throw] at hr
  cases hi : s.store.intern (.l v) with
  | none => rw [hi] at hr; cases hr
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hr
    simp only at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨st', rfl, rfl⟩

theorem intern_hit {st : Store} {v : Node} {h : Handle} (hf : st.index[v]? = some h) :
    st.intern v = some (h, st) := by
  delta Store.intern; rw [hf]

/-- **`internLH` on a hit leaves the whole state unchanged** (no counter, no table word). -/
theorem internLH_hit {v : NodeL} {s : RState} {h : Handle} (hf : s.store.index[Node.l v]? = some h) :
    internLH v s = .ok (h, s) := by
  unfold internLH
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.bind, modify, modifyGet, MonadStateOf.modifyGet, intern_hit hf]
  rfl

/-- **An intern of a level node whose children decode keeps the invariant and grows the store**. -/
theorem internLH_spec {v : NodeL} {s s' : RState} {h : Handle} (hk : KOK P env fe s)
    (hkid : s.store.KidsOK (.l v)) (hr : internLH v s = .ok (h, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.node? h = some (.l v) := by
  obtain ⟨st', hi, rfl⟩ := internLH_ok hr
  obtain ⟨hwf', -, hN, -⟩ := intern_spec hk.wf hkid hi
  exact ⟨hk.grow hwf' (Kept.intern_grows hk.wf hkid hi), Kept.intern_grows hk.wf hkid hi, hN⟩

theorem internLH_succ_spec {c : Handle} {l : Level} {s s' : RState} {h : Handle}
    (hk : KOK P env fe s) (hc : s.store.decodeL c = some l)
    (hr : internLH (.succ c) s = .ok (h, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.decodeL h = some (.succ l) := by
  have hkid : s.store.KidsOK (.l (.succ c)) := by simp only [Store.KidsOK, hc, Option.isSome_some]
  obtain ⟨hk', hg, -⟩ := internLH_spec hk hkid hr
  obtain ⟨st', hi, rfl⟩ := internLH_ok hr
  exact ⟨hk', hg, (mkLSucc_spec hk.wf hc hi).2.2⟩

theorem internLH_max_spec {a b : Handle} {la lb : Level} {s s' : RState} {h : Handle}
    (hk : KOK P env fe s) (ha : s.store.decodeL a = some la) (hb : s.store.decodeL b = some lb)
    (hr : internLH (.max a b) s = .ok (h, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.decodeL h = some (.max la lb) := by
  have hkid : s.store.KidsOK (.l (.max a b)) := by
    simp only [Store.KidsOK, ha, hb, Option.isSome_some, and_self]
  obtain ⟨hk', hg, -⟩ := internLH_spec hk hkid hr
  obtain ⟨st', hi, rfl⟩ := internLH_ok hr
  exact ⟨hk', hg, (mkLMax_spec hk.wf ha hb hi).2.2⟩

theorem internLH_imax_spec {a b : Handle} {la lb : Level} {s s' : RState} {h : Handle}
    (hk : KOK P env fe s) (ha : s.store.decodeL a = some la) (hb : s.store.decodeL b = some lb)
    (hr : internLH (.imax a b) s = .ok (h, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.decodeL h = some (.imax la lb) := by
  have hkid : s.store.KidsOK (.l (.imax a b)) := by
    simp only [Store.KidsOK, ha, hb, Option.isSome_some, and_self]
  obtain ⟨hk', hg, -⟩ := internLH_spec hk hkid hr
  obtain ⟨st', hi, rfl⟩ := internLH_ok hr
  exact ⟨hk', hg, (mkLIMax_spec hk.wf ha hb hi).2.2⟩

/-! ## `Level.combining` on handles -/

/-- The run equation of `combiningLH`. -/
theorem combiningLH_run (la : Level) (a b : Handle) (s : RState) :
    combiningLH la a b s = (match s.store.viewL? a, s.store.viewL? b with
      | some .zero, some _ => (pure b : RM Handle)
      | some _, some .zero => pure a
      | some (.succ x), some (.succ y) =>
        match la with
        | .succ la' => do let c ← combiningLH la' x y; internLH (.succ c)
        | _ => throw Stop.exhausted
      | some _, some _ => internLH (.max a b)
      | _, _ => throw Stop.exhausted) s := by
  rw [combiningLH]; rfl

/-- The `max` arm of `combiningLH` (neither side `zero`, not both `succ`). -/
private theorem combiningLH_max_arm {s s' : RState} {a b r : Handle} {la lb : Level}
    (hk : KOK P env fe s) (ha : s.store.decodeL a = some la) (hb : s.store.decodeL b = some lb)
    (hr : internLH (.max a b) s = .ok (r, s')) (hc : Level.combining la lb = .max la lb) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      s'.store.decodeL r = some (Level.combining la lb) := by
  obtain ⟨hk', hg', hd'⟩ := internLH_max_spec hk ha hb hr
  exact ⟨hk', hg', hc ▸ hd'⟩

private theorem combiningLH_spec_aux (la : Level) : ∀ {lb : Level} {s s' : RState} {a b r : Handle},
    KOK P env fe s → s.store.decodeL a = some la → s.store.decodeL b = some lb →
    combiningLH la a b s = .ok (r, s') →
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      s'.store.decodeL r = some (Level.combining la lb) := by
  induction la with
  | zero =>
    intro lb s s' a b r hk ha hb hr
    have hva : s.store.viewL? a = some .zero := decodeL_inv ha
    obtain ⟨w, hvb⟩ := viewL_some_of_decodeL hb
    rw [combiningLH_run] at hr
    simp only [hva, hvb] at hr
    obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
    exact ⟨hk, Kept.Grows.refl _, by simpa [Level.combining] using hb⟩
  | succ la' ih =>
    intro lb s s' a b r hk ha hb hr
    obtain ⟨x, hva, -, hx⟩ := decodeL_inv ha
    rw [combiningLH_run] at hr
    cases lb with
    | zero =>
      have hvb : s.store.viewL? b = some .zero := decodeL_inv hb
      simp only [hva, hvb] at hr
      obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
      exact ⟨hk, Kept.Grows.refl _, by simpa [Level.combining] using ha⟩
    | succ lb' =>
      obtain ⟨y, hvb, -, hy⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      obtain ⟨c, s₁, hc, hr₂⟩ := lv_bind_ok hr
      obtain ⟨hk₁, hg₁, hd₁⟩ := ih hk hx hy hc
      obtain ⟨hk₂, hg₂, hd₂⟩ := internLH_succ_spec hk₁ hd₁ hr₂
      exact ⟨hk₂, hg₁.trans hg₂, by simpa [Level.combining] using hd₂⟩
    | max p q =>
      obtain ⟨y, z, hvb, -, -, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | imax p q =>
      obtain ⟨y, z, hvb, -, -, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | param n =>
      obtain ⟨y, hvb, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
  | max p q _ _ =>
    intro lb s s' a b r hk ha hb hr
    obtain ⟨x, y, hva, -, -, -, -⟩ := decodeL_inv ha
    rw [combiningLH_run] at hr
    cases lb with
    | zero =>
      have hvb : s.store.viewL? b = some .zero := decodeL_inv hb
      simp only [hva, hvb] at hr
      obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
      exact ⟨hk, Kept.Grows.refl _, by simpa [Level.combining] using ha⟩
    | succ lb' =>
      obtain ⟨y, hvb, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | max p q =>
      obtain ⟨y, z, hvb, -, -, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | imax p q =>
      obtain ⟨y, z, hvb, -, -, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | param n =>
      obtain ⟨y, hvb, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
  | imax p q _ _ =>
    intro lb s s' a b r hk ha hb hr
    obtain ⟨x, y, hva, -, -, -, -⟩ := decodeL_inv ha
    rw [combiningLH_run] at hr
    cases lb with
    | zero =>
      have hvb : s.store.viewL? b = some .zero := decodeL_inv hb
      simp only [hva, hvb] at hr
      obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
      exact ⟨hk, Kept.Grows.refl _, by simpa [Level.combining] using ha⟩
    | succ lb' =>
      obtain ⟨y, hvb, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | max p q =>
      obtain ⟨y, z, hvb, -, -, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | imax p q =>
      obtain ⟨y, z, hvb, -, -, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | param n =>
      obtain ⟨y, hvb, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
  | param n =>
    intro lb s s' a b r hk ha hb hr
    obtain ⟨x, hva, -, -⟩ := decodeL_inv ha
    rw [combiningLH_run] at hr
    cases lb with
    | zero =>
      have hvb : s.store.viewL? b = some .zero := decodeL_inv hb
      simp only [hva, hvb] at hr
      obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
      exact ⟨hk, Kept.Grows.refl _, by simpa [Level.combining] using ha⟩
    | succ lb' =>
      obtain ⟨y, hvb, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | max p q =>
      obtain ⟨y, z, hvb, -, -, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | imax p q =>
      obtain ⟨y, z, hvb, -, -, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])
    | param n =>
      obtain ⟨y, hvb, -, -⟩ := decodeL_inv hb
      simp only [hva, hvb] at hr
      exact combiningLH_max_arm hk ha hb hr (by simp [Level.combining])

/-- **`combiningLH` is con-leche's `Level.combining` on the decodes** (any `la`, `lb`; the store
grows by the interned `succ`/`max` nodes). -/
theorem combiningLH_spec {s s' : RState} {a b r : Handle} {la lb : Level} (h : KOK P env fe s)
    (ha : s.store.decodeL a = some la) (hb : s.store.decodeL b = some lb)
    (hr : combiningLH la a b s = .ok (r, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      s'.store.decodeL r = some (Level.combining la lb) :=
  combiningLH_spec_aux la h ha hb hr

/-! ## `Level.simplify` on handles -/

/-- The run equation of `simpCallLH`: the memo `lsimp` first; on a miss the walk and the row. -/
theorem simpCallLH_run (l : Level) (u : Handle) (s : RState) :
    simpCallLH l u s = match s.lsimp.get? u with
      | some r => .ok (r, s)
      | none => match simpWalkLH l u s with
        | .ok (r, s₁) => .ok (r, { s₁ with lsimp := s₁.lsimp.put u r })
        | .error e => .error e := by
  rw [simpCallLH]
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.bind, modify, modifyGet, MonadStateOf.modifyGet]
  cases hg : s.lsimp.get? u with
  | some r => rfl
  | none =>
    simp only
    cases hw : simpWalkLH l u s with
    | error e => simp only [StateT.bind, hw]; rfl
    | ok p => simp only [StateT.bind, hw]; rfl

/-- The post of one simplification walk or call at the level `l`. -/
private def SimpPost (P env : Env) (fe : EnvV) (l : Level) (c : Handle → RM Handle) : Prop :=
  ∀ {s s' : RState} {u r : Handle}, KOK P env fe s → s.store.decodeL u = some l →
    c u s = .ok (r, s') →
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.decodeL r = some (Level.simplify l)

/-- A call is its walk under the memo `lsimp`: a hit is backed (`KOK.lsimp_hit`), a put of the walk's
answer keeps the invariant (`KOK.putLsimp`). -/
private theorem simpCallLH_of_walk {l : Level} (hw : SimpPost P env fe l (simpWalkLH l)) :
    SimpPost P env fe l (simpCallLH l) := by
  intro s s' u r hk hu hr
  rw [simpCallLH_run] at hr
  cases hg : s.lsimp.get? u with
  | some r' =>
    simp only [hg, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hk, Kept.Grows.refl _, hk.lsimp_hit hg hu⟩
  | none =>
    simp only [hg] at hr
    cases hw' : simpWalkLH l u s with
    | error e => rw [hw'] at hr; cases hr
    | ok p =>
      obtain ⟨r₁, s₁⟩ := p
      rw [hw'] at hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨hk₁, hg₁, hd₁⟩ := hw hk hu hw'
      exact ⟨hk₁.putLsimp (decodeL_ext hg₁.ext hu) hd₁, hg₁, hd₁⟩

/-- The walk and the call at every level: one induction on the level (a walk at `l` calls the
walk at a `succ`'s child and the CALL at a `max`/`imax` child; a call at `l` is its walk at `l`). -/
private theorem simpLH_spec (l : Level) :
    SimpPost P env fe l (simpCallLH l) ∧ SimpPost P env fe l (simpWalkLH l) := by
  suffices hw : SimpPost P env fe l (simpWalkLH l) from ⟨simpCallLH_of_walk hw, hw⟩
  induction l with
  | zero =>
    intro s s' u r hk hu hr
    have hv : s.store.viewL? u = some .zero := decodeL_inv hu
    rw [simpWalkLH] at hr
    simp only [bind, get, getThe, MonadStateOf.get] at hr
    rw [lv_get_bind] at hr
    simp only [hv] at hr
    obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
    exact ⟨hk, Kept.Grows.refl _, by simpa [Level.simplify] using hu⟩
  | param n =>
    intro s s' u r hk hu hr
    obtain ⟨nh, hv, -, -⟩ := decodeL_inv hu
    rw [simpWalkLH] at hr
    simp only [bind, get, getThe, MonadStateOf.get] at hr
    rw [lv_get_bind] at hr
    simp only [hv] at hr
    obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
    exact ⟨hk, Kept.Grows.refl _, by simpa [Level.simplify] using hu⟩
  | succ l' ih =>
    intro s s' u r hk hu hr
    obtain ⟨c, hv, -, hc⟩ := decodeL_inv hu
    rw [simpWalkLH] at hr
    simp only [bind, get, getThe, MonadStateOf.get] at hr
    rw [lv_get_bind] at hr
    simp only [hv] at hr
    obtain ⟨r₁, s₁, h₁, h₂⟩ := lv_bind_ok hr
    obtain ⟨hk₁, hg₁, hd₁⟩ := ih hk hc h₁
    obtain ⟨hk₂, hg₂, hd₂⟩ := internLH_succ_spec hk₁ hd₁ h₂
    exact ⟨hk₂, hg₁.trans hg₂, by simpa [Level.simplify] using hd₂⟩
  | max la lb iha ihb =>
    intro s s' u r hk hu hr
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hu
    rw [simpWalkLH] at hr
    simp only [bind, get, getThe, MonadStateOf.get] at hr
    rw [lv_get_bind] at hr
    simp only [hv] at hr
    obtain ⟨sa, s₁, h₁, hr₁⟩ := lv_bind_ok hr
    obtain ⟨hk₁, hg₁, hd₁⟩ := simpCallLH_of_walk iha hk ha h₁
    obtain ⟨sb, s₂, h₂, h₃⟩ := lv_bind_ok hr₁
    obtain ⟨hk₂, hg₂, hd₂⟩ := simpCallLH_of_walk ihb hk₁ (decodeL_ext hg₁.ext hb) h₂
    obtain ⟨hk₃, hg₃, hd₃⟩ := combiningLH_spec hk₂ (decodeL_ext hg₂.ext hd₁) hd₂ h₃
    exact ⟨hk₃, (hg₁.trans hg₂).trans hg₃, by simpa [Level.simplify] using hd₃⟩
  | imax la lb iha ihb =>
    intro s s' u r hk hu hr
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hu
    rw [simpWalkLH] at hr
    simp only [bind, get, getThe, MonadStateOf.get] at hr
    rw [lv_get_bind] at hr
    simp only [hv] at hr
    obtain ⟨sa, s₁, h₁, hr₁⟩ := lv_bind_ok hr
    obtain ⟨hk₁, hg₁, hd₁⟩ := simpCallLH_of_walk iha hk ha h₁
    obtain ⟨sb, s₂, h₂, h₃⟩ := lv_bind_ok hr₁
    obtain ⟨hk₂, hg₂, hd₂⟩ := simpCallLH_of_walk ihb hk₁ (decodeL_ext hg₁.ext hb) h₂
    have hd₁' := decodeL_ext hg₂.ext hd₁
    by_cases hc : (decide (Level.simplify la = Level.zero) || decide (Level.simplify la = Level.zero.succ)) = true
    ·
      simp only [hc, ↓reduceIte] at h₃
      obtain ⟨rfl, rfl⟩ := lv_pure_ok h₃
      refine ⟨hk₂, hg₁.trans hg₂, ?_⟩
      rw [hd₂]
      simp only [Level.simplify, hc, ↓reduceIte]
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h₃
      cases hrs : Level.simplify lb with
      | zero =>
        simp only [hrs] at h₃
        obtain ⟨rfl, rfl⟩ := lv_pure_ok h₃
        refine ⟨hk₂, hg₁.trans hg₂, ?_⟩
        rw [hd₂]
        simp only [Level.simplify, hc, hrs, Bool.false_eq_true, ↓reduceIte]
      | succ x =>
        simp only [hrs] at h₃
        rw [hrs] at hd₂
        obtain ⟨hk₃, hg₃, hd₃⟩ := combiningLH_spec hk₂ hd₁' hd₂ h₃
        refine ⟨hk₃, (hg₁.trans hg₂).trans hg₃, ?_⟩
        rw [hd₃]
        simp only [Level.simplify, hc, hrs, Bool.false_eq_true, ↓reduceIte]
      | max x y =>
        simp only [hrs] at h₃
        rw [hrs] at hd₂
        obtain ⟨hk₃, hg₃, hd₃⟩ := internLH_imax_spec hk₂ hd₁' hd₂ h₃
        refine ⟨hk₃, (hg₁.trans hg₂).trans hg₃, ?_⟩
        rw [hd₃]
        simp only [Level.simplify, hc, hrs, Bool.false_eq_true, ↓reduceIte]
      | imax x y =>
        simp only [hrs] at h₃
        rw [hrs] at hd₂
        obtain ⟨hk₃, hg₃, hd₃⟩ := internLH_imax_spec hk₂ hd₁' hd₂ h₃
        refine ⟨hk₃, (hg₁.trans hg₂).trans hg₃, ?_⟩
        rw [hd₃]
        simp only [Level.simplify, hc, hrs, Bool.false_eq_true, ↓reduceIte]
      | param n =>
        simp only [hrs] at h₃
        rw [hrs] at hd₂
        obtain ⟨hk₃, hg₃, hd₃⟩ := internLH_imax_spec hk₂ hd₁' hd₂ h₃
        refine ⟨hk₃, (hg₁.trans hg₂).trans hg₃, ?_⟩
        rw [hd₃]
        simp only [Level.simplify, hc, hrs, Bool.false_eq_true, ↓reduceIte]

/-- **One call of the simplification on handles** (memo `lsimp` at the call's key): it keeps the
invariant, grows the store, and answers a handle of con-leche's `Level.simplify` of the decode. -/
theorem simpCallLH_spec {s s' : RState} {u r : Handle} {l : Level} (h : KOK P env fe s)
    (hu : s.store.decodeL u = some l) (hr : simpCallLH l u s = .ok (r, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.decodeL r = some (Level.simplify l) :=
  (simpLH_spec l).1 h hu hr

/-- **The walk under one call** (no row of its own): the same post. -/
theorem simpWalkLH_spec {s s' : RState} {u r : Handle} {l : Level} (h : KOK P env fe s)
    (hu : s.store.decodeL u = some l) (hr : simpWalkLH l u s = .ok (r, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.decodeL r = some (Level.simplify l) :=
  (simpLH_spec l).2 h hu hr

/-- **`Level.simplify` of the level a handle denotes, as a handle.** -/
theorem simplifyLH_spec {s s' : RState} {u r : Handle} {lu : Level} (h : KOK P env fe s)
    (hu : s.store.decodeL u = some lu) (hr : simplifyLH u s = .ok (r, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.decodeL r = some (Level.simplify lu) := by
  unfold simplifyLH at hr
  simp only [bind, get, getThe, MonadStateOf.get] at hr
  rw [lv_get_bind] at hr
  simp only [hu] at hr
  exact simpCallLH_spec h hu hr

/-- **`Level.isNonZero` of the level a handle denotes** (no memo; the state is unchanged). -/
theorem isNonZeroLH_spec {s s' : RState} {u : Handle} {lu : Level} {b : Bool} (h : KOK P env fe s)
    (hu : s.store.decodeL u = some lu) (hr : isNonZeroLH u s = .ok (b, s')) :
    s' = s ∧ b = Level.isNonZero lu := by
  unfold isNonZeroLH at hr
  simp only [bind, get, getThe, MonadStateOf.get] at hr
  rw [lv_get_bind] at hr
  simp only [hu] at hr
  obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
  exact ⟨rfl, rfl⟩

/-! ## `Level.leqCore` on handles (frame v4) -/

private theorem lv_throw_ok {α : Type} {e : Stop} {r : α} {s s' : RState}
    (h : (throw e : RM α) s = .ok (r, s')) : False := by
  cases h

/-- A level view is `zero` iff the decode is. -/
theorem viewL_zero_iff {st : Store} {h : Handle} {l : Level} {v : NodeL}
    (hd : st.decodeL h = some l) (hv : st.viewL? h = some v) : v = .zero ↔ l = .zero := by
  cases l with
  | zero =>
    have h0 : st.viewL? h = some .zero := decodeL_inv hd
    rw [hv] at h0; cases h0; simp
  | succ l' =>
    obtain ⟨a, ha, -⟩ := decodeL_inv hd
    rw [hv] at ha; cases ha; simp
  | max u w =>
    obtain ⟨a, b, ha, -⟩ := decodeL_inv hd
    rw [hv] at ha; cases ha; simp
  | imax u w =>
    obtain ⟨a, b, ha, -⟩ := decodeL_inv hd
    rw [hv] at ha; cases ha; simp
  | param n =>
    obtain ⟨a, ha, -⟩ := decodeL_inv hd
    rw [hv] at ha; cases ha; simp

/-- The five shapes of a decoded level handle. -/
theorem decodeL_cases {st : Store} {h : Handle} {l : Level} (hd : st.decodeL h = some l) :
    (l = .zero ∧ st.viewL? h = some .zero) ∨
    (∃ c lc, l = .succ lc ∧ st.viewL? h = some (.succ c) ∧ st.decodeL c = some lc) ∨
    (∃ a b la lb, l = .max la lb ∧ st.viewL? h = some (.max a b) ∧ st.decodeL a = some la ∧
      st.decodeL b = some lb) ∨
    (∃ a b la lb, l = .imax la lb ∧ st.viewL? h = some (.imax a b) ∧ st.decodeL a = some la ∧
      st.decodeL b = some lb) ∨
    (∃ n ln, l = .param ln ∧ st.viewL? h = some (.param n) ∧ st.decodeN n = some ln) := by
  cases l with
  | zero => exact Or.inl ⟨rfl, decodeL_inv hd⟩
  | succ l' =>
    obtain ⟨c, hv, -, hc⟩ := decodeL_inv hd
    exact Or.inr (Or.inl ⟨c, l', rfl, hv, hc⟩)
  | max u w =>
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    exact Or.inr (Or.inr (Or.inl ⟨a, b, u, w, rfl, hv, ha, hb⟩))
  | imax u w =>
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, u, w, rfl, hv, ha, hb⟩)))
  | param n =>
    obtain ⟨nh, hv, -, hn⟩ := decodeL_inv hd
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨nh, n, rfl, hv, hn⟩)))

/-- The nine shapes `Level.imaxRules` tells apart: the five, with an `imax`'s right child split. -/
theorem decodeL_cases9 {st : Store} {h : Handle} {l : Level} (hd : st.decodeL h = some l) :
    (l = .zero ∧ st.viewL? h = some .zero) ∨
    (∃ c lc, l = .succ lc ∧ st.viewL? h = some (.succ c) ∧ st.decodeL c = some lc) ∨
    (∃ a b la lb, l = .max la lb ∧ st.viewL? h = some (.max a b) ∧ st.decodeL a = some la ∧
      st.decodeL b = some lb) ∨
    (∃ n ln, l = .param ln ∧ st.viewL? h = some (.param n) ∧ st.decodeN n = some ln) ∨
    (∃ a b la, l = .imax la .zero ∧ st.viewL? h = some (.imax a b) ∧ st.decodeL a = some la ∧
      st.viewL? b = some .zero) ∨
    (∃ a b la c lc, l = .imax la (.succ lc) ∧ st.viewL? h = some (.imax a b) ∧
      st.decodeL a = some la ∧ st.viewL? b = some (.succ c)) ∨
    (∃ a b la x y lx ly, l = .imax la (.max lx ly) ∧ st.viewL? h = some (.imax a b) ∧
      st.decodeL a = some la ∧ st.viewL? b = some (.max x y) ∧ st.decodeL b = some (.max lx ly) ∧
      st.decodeL x = some lx ∧ st.decodeL y = some ly) ∨
    (∃ a b la x y lx ly, l = .imax la (.imax lx ly) ∧ st.viewL? h = some (.imax a b) ∧
      st.decodeL a = some la ∧ st.viewL? b = some (.imax x y) ∧
      st.decodeL b = some (.imax lx ly) ∧ st.decodeL x = some lx ∧ st.decodeL y = some ly) ∨
    (∃ a b la n ln, l = .imax la (.param ln) ∧ st.viewL? h = some (.imax a b) ∧
      st.decodeL a = some la ∧ st.viewL? b = some (.param n) ∧ st.decodeL b = some (.param ln) ∧
      st.decodeN n = some ln) := by
  rcases decodeL_cases hd with ⟨rfl, hv⟩ | ⟨c, lc, rfl, hv, hc⟩ | ⟨a, b, la, lb, rfl, hv, ha, hb⟩ |
    ⟨a, b, la, lb, rfl, hv, ha, hb⟩ | ⟨n, ln, rfl, hv, hn⟩
  · exact Or.inl ⟨rfl, hv⟩
  · exact Or.inr (Or.inl ⟨c, lc, rfl, hv, hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, la, lb, rfl, hv, ha, hb⟩))
  · rcases decodeL_cases hb with ⟨rfl, hv'⟩ | ⟨c, lc, rfl, hv', hc⟩ |
      ⟨x, y, lx, ly, rfl, hv', hx, hy⟩ | ⟨x, y, lx, ly, rfl, hv', hx, hy⟩ | ⟨n, ln, rfl, hv', hn⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, la, rfl, hv, ha, hv'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, la, c, lc, rfl, hv, ha, hv'⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a, b, la, x, y, lx, ly, rfl, hv, ha, hv', hb, hx, hy⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a, b, la, x, y, lx, ly, rfl, hv, ha, hv', hb, hx, hy⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨a, b, la, n, ln, rfl, hv, ha, hv', hb, hn⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, ln, rfl, hv, hn⟩)))

/-- Name handles compare as their decodes. -/
theorem nameH_beq {st : Store} (hwf : st.WF) {a x : Handle} {na nx : Name}
    (ha : st.decodeN a = some na) (hx : st.decodeN x = some nx) : (a == x) = decide (na = nx) := by
  rw [← beq_decodeN hwf ha hx, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

/-- Level handles compare as their decodes. -/
theorem levelH_beq {st : Store} (hwf : st.WF) {a x : Handle} {la lx : Level}
    (ha : st.decodeL a = some la) (hx : st.decodeL x = some lx) : (a == x) = decide (la = lx) := by
  rw [← beq_decodeL hwf ha hx, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

/-- An intern of the `zero` node. -/
theorem internLH_zero_spec {s s' : RState} {h : Handle} (hk : KOK P env fe s)
    (hr : internLH .zero s = .ok (h, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ s'.store.decodeL h = some .zero := by
  obtain ⟨hk', hg, -⟩ := internLH_spec (v := .zero) hk trivial hr
  obtain ⟨st', hi, rfl⟩ := internLH_ok hr
  exact ⟨hk', hg, (mkLZero_spec hk.wf hi).2.2⟩

/-- **`substSimpLH`**: con-leche's `Level.simplify (Level.subst [p] [z] u)` on the decodes (M3a's
`substLW_spec`, then `simplifyLH_spec`). -/
theorem substSimpLH_spec {s s' : RState} {p z u r : Handle} {pn : Name} {lz lu : Level}
    (hk : KOK P env fe s) (hp : s.store.decodeN p = some pn) (hz : s.store.decodeL z = some lz)
    (hu : s.store.decodeL u = some lu) (hr : substSimpLH p z u s = .ok (r, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      s'.store.decodeL r = some (Level.simplify (Level.subst [pn] [lz] lu)) := by
  unfold substSimpLH at hr
  simp only [bind, get, getThe, MonadStateOf.get] at hr
  rw [lv_get_bind] at hr
  cases hw : substLW s.store [p] [z] u with
  | none => simp only [hw] at hr; exact (lv_throw_ok hr).elim
  | some q =>
    obtain ⟨h₁, st₁⟩ := q
    simp only [hw] at hr
    obtain ⟨_, s₁, hm, hr₂⟩ := lv_bind_ok hr
    obtain rfl := lv_modify_ok hm
    have hzs : s.store.decodeLList [z] = some [lz] := by
      simp [Store.decodeLList, hz, opt2]
    obtain ⟨hwf₁, hg₁, hd₁⟩ := substLW_spec lu u s.store h₁ st₁ hk.wf (.cons hp .nil) hzs hu hw
    have hk₁ : KOK P env fe { s with store := st₁ } := hk.grow hwf₁ hg₁
    obtain ⟨hk₂, hg₂, hd₂⟩ := simplifyLH_spec hk₁ hd₁ hr₂
    exact ⟨hk₂, hg₁.trans hg₂, hd₂⟩

/-- The post of `leqCoreLH` at one fuel. -/
private def LeqPost (P env : Env) (fe : EnvV) (fuel : Nat) : Prop :=
  ∀ {s s' : RState} {l r : Handle} {ll lr : Level} {diff : Int} {o : Option Bool},
    KOK P env fe s → s.store.decodeL l = some ll → s.store.decodeL r = some lr →
    leqCoreLH fuel l r diff s = .ok (o, s') →
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ o = Level.leqCore fuel ll lr diff

/-- `byCasesLH` is con-leche's `Level.byCases` (the parameter node `q` of name `p`). -/
private theorem byCasesLH_spec {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {q p l r : Handle} {pn : Name} {ll lr : Level} {diff : Int} {o : Option Bool}
    (hk : KOK P env fe s) (hq : s.store.decodeL q = some (.param pn))
    (hp : s.store.decodeN p = some pn)
    (hl : s.store.decodeL l = some ll) (hr : s.store.decodeL r = some lr)
    (hrun : byCasesLH fuel q p l r diff s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ o = Level.byCases fuel pn ll lr diff := by
  rw [byCasesLH] at hrun
  simp only [bind] at hrun
  obtain ⟨z, s₁, h₁, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₁, hg₁, hz⟩ := internLH_zero_spec hk h₁
  obtain ⟨l₀, s₂, h₂, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₂, hg₂, hl₀⟩ :=
    substSimpLH_spec hk₁ (decodeN_ext hg₁.ext hp) hz (decodeL_ext hg₁.ext hl) h₂
  have hg₁₂ := hg₁.trans hg₂
  obtain ⟨r₀, s₃, h₃, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₃, hg₃, hr₀⟩ := substSimpLH_spec hk₂ (decodeN_ext hg₁₂.ext hp)
    (decodeL_ext hg₂.ext hz) (decodeL_ext hg₁₂.ext hr) h₃
  have hg₁₃ := hg₁₂.trans hg₃
  obtain ⟨o₁, s₄, h₄, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₄, hg₄, ho₁⟩ := ih hk₃ (decodeL_ext hg₃.ext hl₀) hr₀ h₄
  have hg₁₄ := hg₁₃.trans hg₄
  rw [Level.byCases]
  cases o₁ with
  | none =>
    simp only at hrun
    obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
    exact ⟨hk₄, hg₁₄, by simp [← ho₁]⟩
  | some b₁ =>
    cases b₁ with
    | false =>
      simp only at hrun
      obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
      exact ⟨hk₄, hg₁₄, by simp [← ho₁]⟩
    | true =>
      simp only at hrun
      obtain ⟨sq, s₅, h₅, hrun⟩ := lv_bind_ok hrun
      obtain ⟨hk₅, hg₅, hsq⟩ := internLH_succ_spec hk₄ (decodeL_ext hg₁₄.ext hq) h₅
      have hg₁₅ := hg₁₄.trans hg₅
      obtain ⟨ls, s₆, h₆, hrun⟩ := lv_bind_ok hrun
      obtain ⟨hk₆, hg₆, hls⟩ :=
        substSimpLH_spec hk₅ (decodeN_ext hg₁₅.ext hp) hsq (decodeL_ext hg₁₅.ext hl) h₆
      have hg₁₆ := hg₁₅.trans hg₆
      obtain ⟨rs, s₇, h₇, hrun⟩ := lv_bind_ok hrun
      obtain ⟨hk₇, hg₇, hrs⟩ := substSimpLH_spec hk₆ (decodeN_ext hg₁₆.ext hp)
        (decodeL_ext hg₆.ext hsq) (decodeL_ext hg₁₆.ext hr) h₇
      obtain ⟨hk₈, hg₈, ho⟩ := ih hk₇ (decodeL_ext hg₇.ext hls) hrs hrun
      exact ⟨hk₈, (hg₁₆.trans hg₇).trans hg₈, by simp [← ho₁, ho]⟩

/-- `imaxRules`' left distribution over a nested `imax` (`imax a (imax x y)`). -/
private theorem imaxL_imax_arm {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {a b y r : Handle} {la lb ly lr : Level} {diff : Int} {o : Option Bool}
    (hk : KOK P env fe s) (ha : s.store.decodeL a = some la) (hy : s.store.decodeL y = some ly)
    (hb : s.store.decodeL b = some lb) (hr : s.store.decodeL r = some lr)
    (hrun : StateT.bind (internLH (.imax a y)) (fun t => StateT.bind (internLH (.max t b))
      (fun m => leqCoreLH fuel m r diff)) s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      o = Level.leqCore fuel (.max (.imax la ly) lb) lr diff := by
  obtain ⟨t, s₁, h₁, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₁, hg₁, ht⟩ := internLH_imax_spec hk ha hy h₁
  obtain ⟨m, s₂, h₂, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₂, hg₂, hm⟩ := internLH_max_spec hk₁ ht (decodeL_ext hg₁.ext hb) h₂
  have hg₁₂ := hg₁.trans hg₂
  obtain ⟨hk₃, hg₃, ho⟩ := ih hk₂ hm (decodeL_ext hg₁₂.ext hr) hrun
  exact ⟨hk₃, hg₁₂.trans hg₃, ho⟩

/-- `imaxRules`' left distribution over a nested `max` (`imax a (max x y)`), simplified. -/
private theorem imaxL_max_arm {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {a x y r : Handle} {la lx ly lr : Level} {diff : Int} {o : Option Bool}
    (hk : KOK P env fe s) (ha : s.store.decodeL a = some la) (hx : s.store.decodeL x = some lx)
    (hy : s.store.decodeL y = some ly) (hr : s.store.decodeL r = some lr)
    (hrun : StateT.bind (internLH (.imax a x)) (fun t₁ => StateT.bind (internLH (.imax a y))
      (fun t₂ => StateT.bind (internLH (.max t₁ t₂)) (fun m => StateT.bind (simplifyLH m)
        (fun ms => leqCoreLH fuel ms r diff)))) s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      o = Level.leqCore fuel (Level.simplify (.max (.imax la lx) (.imax la ly))) lr diff := by
  obtain ⟨t₁, s₁, h₁, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₁, hg₁, ht₁⟩ := internLH_imax_spec hk ha hx h₁
  obtain ⟨t₂, s₂, h₂, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₂, hg₂, ht₂⟩ :=
    internLH_imax_spec hk₁ (decodeL_ext hg₁.ext ha) (decodeL_ext hg₁.ext hy) h₂
  have hg₁₂ := hg₁.trans hg₂
  obtain ⟨m, s₃, h₃, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₃, hg₃, hm⟩ := internLH_max_spec hk₂ (decodeL_ext hg₂.ext ht₁) ht₂ h₃
  have hg₁₃ := hg₁₂.trans hg₃
  obtain ⟨ms, s₄, h₄, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₄, hg₄, hms⟩ := simplifyLH_spec hk₃ hm h₄
  have hg₁₄ := hg₁₃.trans hg₄
  obtain ⟨hk₅, hg₅, ho⟩ := ih hk₄ hms (decodeL_ext hg₁₄.ext hr) hrun
  exact ⟨hk₅, hg₁₄.trans hg₅, ho⟩

/-- `imaxRules`' right distribution over a nested `imax` (`imax x (imax j k)`). -/
private theorem imaxR_imax_arm {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {l x c k : Handle} {ll lx lc lk : Level} {diff : Int} {o : Option Bool}
    (hk : KOK P env fe s) (hl : s.store.decodeL l = some ll) (hx : s.store.decodeL x = some lx)
    (hkk : s.store.decodeL k = some lk) (hc : s.store.decodeL c = some lc)
    (hrun : StateT.bind (internLH (.imax x k)) (fun t => StateT.bind (internLH (.max t c))
      (fun m => leqCoreLH fuel l m diff)) s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      o = Level.leqCore fuel ll (.max (.imax lx lk) lc) diff := by
  obtain ⟨t, s₁, h₁, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₁, hg₁, ht⟩ := internLH_imax_spec hk hx hkk h₁
  obtain ⟨m, s₂, h₂, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₂, hg₂, hm⟩ := internLH_max_spec hk₁ ht (decodeL_ext hg₁.ext hc) h₂
  have hg₁₂ := hg₁.trans hg₂
  obtain ⟨hk₃, hg₃, ho⟩ := ih hk₂ (decodeL_ext hg₁₂.ext hl) hm hrun
  exact ⟨hk₃, hg₁₂.trans hg₃, ho⟩

/-- `imaxRules`' right distribution over a nested `max` (`imax x (max j k)`), simplified. -/
private theorem imaxR_max_arm {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {l x j k : Handle} {ll lx lj lk : Level} {diff : Int} {o : Option Bool}
    (hk : KOK P env fe s) (hl : s.store.decodeL l = some ll) (hx : s.store.decodeL x = some lx)
    (hj : s.store.decodeL j = some lj) (hkk : s.store.decodeL k = some lk)
    (hrun : StateT.bind (internLH (.imax x j)) (fun t₁ => StateT.bind (internLH (.imax x k))
      (fun t₂ => StateT.bind (internLH (.max t₁ t₂)) (fun m => StateT.bind (simplifyLH m)
        (fun ms => leqCoreLH fuel l ms diff)))) s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      o = Level.leqCore fuel ll (Level.simplify (.max (.imax lx lj) (.imax lx lk))) diff := by
  obtain ⟨t₁, s₁, h₁, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₁, hg₁, ht₁⟩ := internLH_imax_spec hk hx hj h₁
  obtain ⟨t₂, s₂, h₂, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₂, hg₂, ht₂⟩ :=
    internLH_imax_spec hk₁ (decodeL_ext hg₁.ext hx) (decodeL_ext hg₁.ext hkk) h₂
  have hg₁₂ := hg₁.trans hg₂
  obtain ⟨m, s₃, h₃, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₃, hg₃, hm⟩ := internLH_max_spec hk₂ (decodeL_ext hg₂.ext ht₁) ht₂ h₃
  have hg₁₃ := hg₁₂.trans hg₃
  obtain ⟨ms, s₄, h₄, hrun⟩ := lv_bind_ok hrun
  obtain ⟨hk₄, hg₄, hms⟩ := simplifyLH_spec hk₃ hm h₄
  have hg₁₄ := hg₁₃.trans hg₄
  obtain ⟨hk₅, hg₅, ho⟩ := ih hk₄ (decodeL_ext hg₁₄.ext hl) hms hrun
  exact ⟨hk₅, hg₁₄.trans hg₅, ho⟩

set_option maxHeartbeats 1000000 in
/-- `imaxRulesLH` is con-leche's `Level.imaxRules` on the decodes (81 shape pairs: the nine shapes
`imaxRules` tells apart on each side). -/
private theorem imaxRulesLH_spec {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {l r : Handle} {vl vr : NodeL} {ll lr : Level} {diff : Int} {o : Option Bool}
    (hk : KOK P env fe s) (hl : s.store.decodeL l = some ll) (hr : s.store.decodeL r = some lr)
    (hvl : s.store.viewL? l = some vl) (hvr : s.store.viewL? r = some vr)
    (hrun : imaxRulesLH fuel l r vl vr diff s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ o = Level.imaxRules fuel ll lr diff := by
  rw [imaxRulesLH] at hrun
  simp only [bind, get, getThe, MonadStateOf.get] at hrun
  rw [lv_get_bind] at hrun
  rw [Level.imaxRules.eq_def]
  rcases decodeL_cases9 hl with ⟨rfl, hv⟩ | ⟨c, lc, rfl, hv, hc⟩ |
      ⟨a, b, la, lb, rfl, hv, ha, hb⟩ | ⟨n, ln, rfl, hv, hn⟩ |
      ⟨a, b, la, rfl, hv, ha, hcl⟩ | ⟨a, b, la, c, lc, rfl, hv, ha, hcl⟩ |
      ⟨a, b, la, x, y, lx, ly, rfl, hv, ha, hcl, hb, hx, hy⟩ |
      ⟨a, b, la, x, y, lx, ly, rfl, hv, ha, hcl, hb, hx, hy⟩ |
      ⟨a, b, la, n, ln, rfl, hv, ha, hcl, hb, hn⟩ <;>
  rcases decodeL_cases9 hr with ⟨rfl, hv'⟩ | ⟨c', lc', rfl, hv', hc'⟩ |
      ⟨a', b', la', lb', rfl, hv', ha', hb'⟩ | ⟨n', ln', rfl, hv', hn'⟩ |
      ⟨a', b', la', rfl, hv', ha', hcr⟩ | ⟨a', b', la', c', lc', rfl, hv', ha', hcr⟩ |
      ⟨a', b', la', x', y', lx', ly', rfl, hv', ha', hcr, hb', hx', hy'⟩ |
      ⟨a', b', la', x', y', lx', ly', rfl, hv', ha', hcr, hb', hx', hy'⟩ |
      ⟨a', b', la', n', ln', rfl, hv', ha', hcr, hb', hn'⟩ <;>
  (obtain rfl := Option.some.inj (hvl.symm.trans hv)
   obtain rfl := Option.some.inj (hvr.symm.trans hv')) <;>
  (try simp only [hcl] at hrun) <;> (try simp only [hcr] at hrun) <;> (try simp only at hrun) <;>
  (try simp only) <;>
  first
  | exact byCasesLH_spec ih hk ‹_› ‹_› hl hr hrun
  | exact imaxL_imax_arm ih hk ‹_› ‹_› ‹_› hr hrun
  | exact imaxL_max_arm ih hk ‹_› ‹_› ‹_› hr hrun
  | exact imaxR_imax_arm ih hk hl ‹_› ‹_› ‹_› hrun
  | exact imaxR_max_arm ih hk hl ‹_› ‹_› ‹_› hrun
  | (obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun; exact ⟨hk, Kept.Grows.refl _, rfl⟩)

/-- `rest`'s `max` on the left: both halves below the right side (`some true` goes on). -/
private theorem leq_and_arm {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {a b r : Handle} {la lb lr : Level} {diff : Int} {o : Option Bool}
    {k : Option Bool → RM (Option Bool)}
    (hk : KOK P env fe s) (ha : s.store.decodeL a = some la) (hb : s.store.decodeL b = some lb)
    (hr : s.store.decodeL r = some lr)
    (hrun : StateT.bind (leqCoreLH fuel a r diff) k s = .ok (o, s'))
    (k1 : k (some true) = leqCoreLH fuel b r diff) (k2 : k (some false) = pure (some false))
    (k3 : k none = pure none) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      o = (do if ← Level.leqCore fuel la lr diff then Level.leqCore fuel lb lr diff else pure false) := by
  obtain ⟨o₁, s₁, h₁, h₂⟩ := lv_bind_ok hrun
  obtain ⟨hk₁, hg₁, ho₁⟩ := ih hk ha hr h₁
  cases o₁ with
  | none =>
    rw [k3] at h₂
    obtain ⟨rfl, rfl⟩ := lv_pure_ok h₂
    exact ⟨hk₁, hg₁, by simp [← ho₁]⟩
  | some b₁ =>
    cases b₁ with
    | false =>
      rw [k2] at h₂
      obtain ⟨rfl, rfl⟩ := lv_pure_ok h₂
      exact ⟨hk₁, hg₁, by simp [← ho₁]⟩
    | true =>
      rw [k1] at h₂
      obtain ⟨hk₂, hg₂, ho⟩ := ih hk₁ (decodeL_ext hg₁.ext hb) (decodeL_ext hg₁.ext hr) h₂
      exact ⟨hk₂, hg₁.trans hg₂, by simp [← ho₁, ho]⟩

/-- `rest`'s `max` on the right (left side `param` or `zero`): either half above the left side. -/
private theorem leq_or_arm {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {l x y : Handle} {ll lx ly : Level} {diff : Int} {o : Option Bool}
    {k : Option Bool → RM (Option Bool)}
    (hk : KOK P env fe s) (hl : s.store.decodeL l = some ll) (hx : s.store.decodeL x = some lx)
    (hy : s.store.decodeL y = some ly)
    (hrun : StateT.bind (leqCoreLH fuel l x diff) k s = .ok (o, s'))
    (k1 : k (some false) = leqCoreLH fuel l y diff) (k2 : k (some true) = pure (some true))
    (k3 : k none = pure none) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      o = (do if ← Level.leqCore fuel ll lx diff then pure true else Level.leqCore fuel ll ly diff) := by
  obtain ⟨o₁, s₁, h₁, h₂⟩ := lv_bind_ok hrun
  obtain ⟨hk₁, hg₁, ho₁⟩ := ih hk hl hx h₁
  cases o₁ with
  | none =>
    rw [k3] at h₂
    obtain ⟨rfl, rfl⟩ := lv_pure_ok h₂
    exact ⟨hk₁, hg₁, by simp [← ho₁]⟩
  | some b₁ =>
    cases b₁ with
    | true =>
      rw [k2] at h₂
      obtain ⟨rfl, rfl⟩ := lv_pure_ok h₂
      exact ⟨hk₁, hg₁, by simp [← ho₁]⟩
    | false =>
      rw [k1] at h₂
      obtain ⟨hk₂, hg₂, ho⟩ := ih hk₁ (decodeL_ext hg₁.ext hl) (decodeL_ext hg₁.ext hy) h₂
      exact ⟨hk₂, hg₁.trans hg₂, by simp [← ho₁, ho]⟩

/-- `rest`'s two `imax`s: equal children and `diff ≥ 0` answer at once. -/
private theorem leq_imax_arm {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {l r a b x y : Handle} {la lb lx ly : Level} {diff : Int} {o : Option Bool}
    (hk : KOK P env fe s) (hl : s.store.decodeL l = some (.imax la lb))
    (hr : s.store.decodeL r = some (.imax lx ly))
    (hvl : s.store.viewL? l = some (.imax a b)) (hvr : s.store.viewL? r = some (.imax x y))
    (ha : s.store.decodeL a = some la) (hb : s.store.decodeL b = some lb)
    (hx : s.store.decodeL x = some lx) (hy : s.store.decodeL y = some ly)
    (hrun : (if (a == x && b == y && decide (diff ≥ 0)) = true then pure (some true)
      else imaxRulesLH fuel l r (.imax a b) (.imax x y) diff) s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧
      o = (if (decide (la = lx) && decide (lb = ly) && decide (diff ≥ 0)) = true then some true
        else Level.imaxRules fuel (.imax la lb) (.imax lx ly) diff) := by
  rw [levelH_beq hk.wf ha hx, levelH_beq hk.wf hb hy] at hrun
  by_cases hc : (decide (la = lx) && decide (lb = ly) && decide (diff ≥ 0)) = true
  · simp only [hc, ↓reduceIte] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
    exact ⟨hk, Kept.Grows.refl _, rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    exact imaxRulesLH_spec ih hk hl hr hvl hvr hrun

/-- `restLH` is con-leche's `Level.rest` on the decodes. -/
private theorem restLH_spec {fuel : Nat} (ih : LeqPost P env fe fuel) {s s' : RState}
    {l r : Handle} {vl vr : NodeL} {ll lr : Level} {diff : Int} {o : Option Bool}
    (hk : KOK P env fe s) (hl : s.store.decodeL l = some ll) (hr : s.store.decodeL r = some lr)
    (hvl : s.store.viewL? l = some vl) (hvr : s.store.viewL? r = some vr)
    (hrun : restLH fuel l r vl vr diff s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ o = Level.rest fuel ll lr diff := by
  rw [restLH.eq_def] at hrun
  simp only [bind] at hrun
  rw [Level.rest.eq_def]
  rcases decodeL_cases hl with ⟨rfl, hv⟩ | ⟨c, lc, rfl, hv, hc⟩ | ⟨a, b, la, lb, rfl, hv, ha, hb⟩ |
      ⟨a, b, la, lb, rfl, hv, ha, hb⟩ | ⟨n, ln, rfl, hv, hn⟩ <;>
  rcases decodeL_cases hr with ⟨rfl, hv'⟩ | ⟨c', lc', rfl, hv', hc'⟩ |
      ⟨a', b', la', lb', rfl, hv', ha', hb'⟩ | ⟨a', b', la', lb', rfl, hv', ha', hb'⟩ |
      ⟨n', ln', rfl, hv', hn'⟩ <;>
  (obtain rfl := Option.some.inj (hvl.symm.trans hv)
   obtain rfl := Option.some.inj (hvr.symm.trans hv')) <;>
  (try simp only at hrun) <;> (try simp only) <;>
  first
  | exact ih hk hc hr hrun
  | exact ih hk hl hc' hrun
  | exact leq_and_arm ih hk ha hb hr hrun rfl rfl rfl
  | exact leq_or_arm ih hk hl ha' hb' hrun rfl rfl rfl
  | exact leq_imax_arm ih hk hl hr hvl hvr ha hb ha' hb' hrun
  | exact imaxRulesLH_spec ih hk hl hr hvl hvr hrun
  | (obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
     exact ⟨hk, Kept.Grows.refl _, by rw [nameH_beq hk.wf hn hn']⟩)
  | (obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun; exact ⟨hk, Kept.Grows.refl _, rfl⟩)

/-- `leqCoreLH` at every fuel: one induction on the fuel (each arm of `rest` / `imaxRules` /
`byCases` calls `leqCoreLH` at the same fuel, one below the call's). -/
private theorem leqLH_post : ∀ fuel, LeqPost P env fe fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' l r ll lr diff o hk hl hr hrun
    rw [leqCoreLH.eq_1] at hrun
    obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
    exact ⟨hk, Kept.Grows.refl _, by simp [Level.leqCore]⟩
  | succ fuel ih =>
    intro s s' l r ll lr diff o hk hl hr hrun
    rw [leqCoreLH.eq_2] at hrun
    simp only [bind, get, getThe, MonadStateOf.get] at hrun
    rw [lv_get_bind] at hrun
    obtain ⟨vl, hvl⟩ := viewL_some_of_decodeL hl
    obtain ⟨vr, hvr⟩ := viewL_some_of_decodeL hr
    simp only [hvl, hvr] at hrun
    have hzl := viewL_zero_iff hl hvl
    have hzr := viewL_zero_iff hr hvr
    rw [Level.leqCore.eq_2]
    by_cases c1 : ll = .zero ∧ diff ≥ 0
    · have c1' : vl = .zero ∧ diff ≥ 0 := ⟨hzl.2 c1.1, c1.2⟩
      simp only [c1', c1, and_self, ↓reduceIte] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
      exact ⟨hk, Kept.Grows.refl _, rfl⟩
    · have c1' : ¬ (vl = .zero ∧ diff ≥ 0) := fun h => c1 ⟨hzl.1 h.1, h.2⟩
      rw [ite_eq_right c1'] at hrun
      rw [ite_eq_right c1]
      by_cases c2 : lr = .zero ∧ diff < 0
      · have c2' : vr = .zero ∧ diff < 0 := ⟨hzr.2 c2.1, c2.2⟩
        rw [ite_eq_left c2'] at hrun
        rw [ite_eq_left c2]
        obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
        exact ⟨hk, Kept.Grows.refl _, rfl⟩
      · have c2' : ¬ (vr = .zero ∧ diff < 0) := fun h => c2 ⟨hzr.1 h.1, h.2⟩
        rw [ite_eq_right c2'] at hrun
        rw [ite_eq_right c2]
        exact restLH_spec ih hk hl hr hvl hvr hrun

/-- **`leqCoreLH` is con-leche's `Level.leqCore` on the decodes** (any fuel, any `diff`): it keeps
the invariant and grows the store (the levels it builds are interned, the ones it simplifies get
their `lsimp` rows). -/
theorem leqCoreLH_spec {s s' : RState} {l r : Handle} {ll lr : Level} {fuel : Nat} {diff : Int}
    {o : Option Bool} (h : KOK P env fe s) (hl : s.store.decodeL l = some ll)
    (hr : s.store.decodeL r = some lr) (hrun : leqCoreLH fuel l r diff s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ o = Level.leqCore fuel ll lr diff :=
  leqLH_post fuel h hl hr hrun

/-! ## The split on a guarding parameter -/

/-- `pivotLH` is `Level.pivot` on the decode: a node it answers is the `param` node of `Level.pivot`'s parameter, and
it answers none exactly where `Level.pivot` does. -/
theorem pivotLH_spec {st : Store} : ∀ {m : Bool} {l : Level} {u : Handle}, st.decodeL u = some l →
    match pivotLH st m l u with
    | none => Level.pivot m l = none
    | some q => ∃ n p, Level.pivot m l = some n ∧ st.viewL? q = some (.param p) ∧ st.decodeN p = some n ∧
        st.decodeL q = some (.param n) := by
  intro m l
  induction l generalizing m with
  | zero =>
    intro u hu
    simp [pivotLH, Level.pivot]
  | param n =>
    intro u hu
    obtain ⟨p, hv, -, hp⟩ := decodeL_inv hu
    cases m with
    | false => simp [pivotLH, Level.pivot]
    | true =>
      simp only [pivotLH, Level.pivot, ↓reduceIte, Option.some.injEq]
      exact ⟨n, p, rfl, hv, hp, hu⟩
  | succ l ih =>
    intro u hu
    obtain ⟨c, hv, -, hc⟩ := decodeL_inv hu
    simp only [pivotLH, hv, Level.pivot]
    exact ih hc
  | max la lb iha ihb =>
    intro u hu
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hu
    have ha := iha (m := m) ha
    have hb := ihb (m := m) hb
    simp only [pivotLH, hv, Level.pivot]
    cases h₁ : pivotLH st m la a with
    | none =>
      rw [h₁] at ha
      simp only at ha
      simpa only [ha, Option.none_or] using hb
    | some q =>
      rw [h₁] at ha
      simp only at ha
      obtain ⟨n, p, hn, hr⟩ := ha
      exact ⟨n, p, by rw [hn, Option.some_or], hr⟩
  | imax la lb iha ihb =>
    intro u hu
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hu
    have ha := iha (m := m) ha
    have hb := ihb (m := true) hb
    simp only [pivotLH, hv, Level.pivot]
    cases h₁ : pivotLH st true lb b with
    | none =>
      rw [h₁] at hb
      simp only at hb
      simpa only [hb, Option.none_or] using ha
    | some q =>
      rw [h₁] at hb
      simp only at hb
      obtain ⟨n, p, hn, hr⟩ := hb
      exact ⟨n, p, by rw [hn, Option.some_or], hr⟩

/-- The pivot of a pair, `l` first (`pivotAtLH` on both). -/
theorem pivotAtLH_or_spec {st : Store} {l r : Handle} {ll lr : Level} (hl : st.decodeL l = some ll)
    (hr : st.decodeL r = some lr) :
    match (pivotAtLH st l).or (pivotAtLH st r) with
    | none => (Level.pivot false ll).or (Level.pivot false lr) = none
    | some q => ∃ n p, (Level.pivot false ll).or (Level.pivot false lr) = some n ∧ st.viewL? q = some (.param p) ∧
        st.decodeN p = some n ∧ st.decodeL q = some (.param n) := by
  have h₁ := pivotLH_spec (m := false) hl
  have h₂ := pivotLH_spec (m := false) hr
  simp only [pivotAtLH, hl, hr]
  cases e₁ : pivotLH st false ll l with
  | none =>
    rw [e₁] at h₁
    simp only at h₁
    simpa only [h₁, Option.none_or] using h₂
  | some q =>
    rw [e₁] at h₁
    simp only at h₁
    obtain ⟨n, p, hn, hx⟩ := h₁
    exact ⟨n, p, by rw [hn, Option.some_or], hx⟩

/-- **`leqSplitLH` is `Level.leqSplit` on the decodes**, and it answers: it keeps the invariant and grows the store. -/
theorem leqSplitLH_spec : ∀ {fuel : Nat} {s s' : RState} {l r : Handle} {ll lr : Level} {o : Option Bool},
    KOK P env fe s → s.store.decodeL l = some ll → s.store.decodeL r = some lr →
    leqSplitLH fuel l r s = .ok (o, s') →
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ ∃ b, o = some b ∧ Level.leqSplit fuel ll lr = some b := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' l r ll lr o hk hl hr hrun
    unfold leqSplitLH at hrun
    simp only [bind] at hrun
    obtain ⟨c, s₁, h₁, hrun⟩ := lv_bind_ok hrun
    obtain ⟨hk₁, hg₁, hc⟩ := leqCoreLH_spec hk hl hr h₁
    cases c with
    | none => exact (lv_throw_ok hrun).elim
    | some b =>
      cases b with
      | true =>
        obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
        exact ⟨hk₁, hg₁, true, rfl, by unfold Level.leqSplit; rw [← hc]⟩
      | false =>
        simp only [get, getThe, MonadStateOf.get] at hrun
        rw [lv_get_bind] at hrun
        have hp := pivotAtLH_or_spec (decodeL_ext hg₁.ext hl) (decodeL_ext hg₁.ext hr)
        cases hq : (pivotAtLH s₁.store l).or (pivotAtLH s₁.store r) with
        | none =>
          rw [hq] at hp hrun
          simp only at hp hrun
          obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
          exact ⟨hk₁, hg₁, false, rfl, by unfold Level.leqSplit; rw [← hc]; simp only [hp]⟩
        | some q =>
          rw [hq] at hrun
          exact (lv_throw_ok hrun).elim
  | succ fuel ih =>
    intro s s' l r ll lr o hk hl hr hrun
    unfold leqSplitLH at hrun
    simp only [bind] at hrun
    rw [Level.leqSplit_succ]
    obtain ⟨c, s₁, h₁, hrun⟩ := lv_bind_ok hrun
    obtain ⟨hk₁, hg₁, hc⟩ := leqCoreLH_spec hk hl hr h₁
    cases c with
    | none => exact (lv_throw_ok hrun).elim
    | some b =>
      cases b with
      | true =>
        obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
        exact ⟨hk₁, hg₁, true, rfl, by rw [← hc]⟩
      | false =>
        simp only [get, getThe, MonadStateOf.get] at hrun
        rw [lv_get_bind] at hrun
        have hl₁ := decodeL_ext hg₁.ext hl
        have hr₁ := decodeL_ext hg₁.ext hr
        have hp := pivotAtLH_or_spec hl₁ hr₁
        cases hq : (pivotAtLH s₁.store l).or (pivotAtLH s₁.store r) with
        | none =>
          rw [hq] at hp hrun
          simp only at hp hrun
          obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
          exact ⟨hk₁, hg₁, false, rfl, by rw [← hc]; simp only [hp]⟩
        | some q =>
          rw [hq] at hp hrun
          simp only at hp hrun
          obtain ⟨n, p, hn, hvq, hdp, hdq⟩ := hp
          simp only [hvq] at hrun
          obtain ⟨z, s₂, h₂, hrun⟩ := lv_bind_ok hrun
          obtain ⟨hk₂, hg₂, hz⟩ := internLH_zero_spec hk₁ h₂
          obtain ⟨l₀, s₃, h₃, hrun⟩ := lv_bind_ok hrun
          obtain ⟨hk₃, hg₃, hl₀⟩ :=
            substSimpLH_spec hk₂ (decodeN_ext hg₂.ext hdp) hz (decodeL_ext hg₂.ext hl₁) h₃
          have hg₁₃ := hg₂.trans hg₃
          obtain ⟨r₀, s₄, h₄, hrun⟩ := lv_bind_ok hrun
          obtain ⟨hk₄, hg₄, hr₀⟩ := substSimpLH_spec hk₃ (decodeN_ext hg₁₃.ext hdp)
            (decodeL_ext hg₃.ext hz) (decodeL_ext hg₁₃.ext hr₁) h₄
          have hg₁₄ := hg₁₃.trans hg₄
          obtain ⟨o₁, s₅, h₅, hrun⟩ := lv_bind_ok hrun
          obtain ⟨hk₅, hg₅, b₁, rfl, hb₁⟩ := ih hk₄ (decodeL_ext hg₄.ext hl₀) hr₀ h₅
          have hg₁₅ := hg₁₄.trans hg₅
          rw [← hc]
          simp only [hn, hb₁]
          cases b₁ with
          | false =>
            simp only at hrun
            obtain ⟨rfl, rfl⟩ := lv_pure_ok hrun
            exact ⟨hk₅, hg₁.trans hg₁₅, false, rfl, rfl⟩
          | true =>
            simp only at hrun
            obtain ⟨sq, s₆, h₆, hrun⟩ := lv_bind_ok hrun
            obtain ⟨hk₆, hg₆, hsq⟩ := internLH_succ_spec hk₅ (decodeL_ext hg₁₅.ext hdq) h₆
            have hg₁₆ := hg₁₅.trans hg₆
            obtain ⟨ls, s₇, h₇, hrun⟩ := lv_bind_ok hrun
            obtain ⟨hk₇, hg₇, hls⟩ :=
              substSimpLH_spec hk₆ (decodeN_ext hg₁₆.ext hdp) hsq (decodeL_ext hg₁₆.ext hl₁) h₇
            have hg₁₇ := hg₁₆.trans hg₇
            obtain ⟨rs, s₈, h₈, hrun⟩ := lv_bind_ok hrun
            obtain ⟨hk₈, hg₈, hrs⟩ := substSimpLH_spec hk₇ (decodeN_ext hg₁₇.ext hdp)
              (decodeL_ext hg₇.ext hsq) (decodeL_ext hg₁₇.ext hr₁) h₈
            obtain ⟨hk₉, hg₉, b, rfl, hb⟩ := ih hk₈ (decodeL_ext hg₈.ext hls) hrs hrun
            exact ⟨hk₉, ((hg₁.trans hg₁₇).trans hg₈).trans hg₉, b, rfl, hb⟩

/-- `formAtLH` at two handles that decode. -/
theorem formAtLH_eq {st : Store} {u v : Handle} {l r : Level} (hu : st.decodeL u = some l) (hv : st.decodeL v = some r) :
    formAtLH st u v = Level.form l r := by
  unfold formAtLH; rw [hu, hv]

/-- **`leqLH` is con-leche's `Level.leq` on the decodes** (both sides simplified on handles, then their normal form, and
where there is none `leqSplitLH`), and it answers: it keeps the invariant and grows the store. -/
theorem leqLH_spec {s s' : RState} {u v : Handle} {lu lv : Level} {o : Option Bool}
    (h : KOK P env fe s) (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some lv)
    (hr : leqLH u v s = .ok (o, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ o = some (Level.leq lu lv) := by
  unfold leqLH at hr
  simp only [bind] at hr
  obtain ⟨u', s₁, h₁, hr⟩ := lv_bind_ok hr
  obtain ⟨hk₁, hg₁, hd₁⟩ := simplifyLH_spec h hu h₁
  obtain ⟨v', s₂, h₂, hr⟩ := lv_bind_ok hr
  obtain ⟨hk₂, hg₂, hd₂⟩ := simplifyLH_spec hk₁ (decodeL_ext hg₁.ext hv) h₂
  simp only [get, getThe, MonadStateOf.get] at hr
  rw [lv_get_bind, formAtLH_eq (decodeL_ext hg₂.ext hd₁) hd₂] at hr
  by_cases hc : Level.form (Level.simplify lu) (Level.simplify lv) ≠ 0
  · rw [ite_eq_left hc] at hr
    obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
    exact ⟨hk₂, hg₁.trans hg₂, by rw [Level.form_leq hc]⟩
  rw [ite_eq_right hc] at hr
  obtain ⟨hk₃, hg₃, b, rfl, hb⟩ := leqSplitLH_spec hk₂ (decodeL_ext hg₂.ext hd₁) hd₂ hr
  exact ⟨hk₃, (hg₁.trans hg₂).trans hg₃, by rw [Level.searchLe_eq (l := lu) (r := lv) hb]⟩

/-! ## The level comparison through the memo -/

/-- The end of a comparison: the verdict is put into the memo and answered. -/
private theorem putEqv_end {s s' : RState} {u v : Handle} {lu lv : Level} {b : Bool} {r : Option Bool}
    (hk : KOK P env fe s) (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some lv)
    (hb : Level.isEquiv lu lv = b)
    (ht : (do modify fun s => s.putEqv (u, v) b; pure (some b) : RM (Option Bool)) s = .ok (r, s')) :
    KOK P env fe s' ∧ s'.store = s.store ∧ r = some (Level.isEquiv lu lv) := by
  simp only [bind] at ht
  obtain ⟨_, s₁, hm, hp⟩ := lv_bind_ok ht
  obtain rfl := lv_modify_ok hm
  obtain ⟨rfl, rfl⟩ := lv_pure_ok hp
  exact ⟨hk.putEqv hu hv hb, rfl, by rw [hb]⟩

/-- **The level comparison through the memo** (the form M4a's `CoreSpec.isEquivL` asks): it keeps
the invariant, grows the store (the simplified levels and the levels the search builds are interned),
and answers con-leche's `Level.isEquiv` on the decodes. -/
theorem isEquivLH_spec {s s' : RState} {u v : Handle} {lu lv : Level} {r : Option Bool}
    (h : KOK P env fe s) (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some lv)
    (hr : isEquivLH u v s = .ok (r, s')) :
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ r = some (Level.isEquiv lu lv) := by
  unfold isEquivLH at hr
  by_cases huv : (u == v) = true
  ·
    obtain rfl : u = v := eq_of_beq huv
    rw [hu] at hv; cases hv
    simp only [huv, ↓reduceIte] at hr
    obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
    exact ⟨h, Kept.Grows.refl _, by rw [Level.isEquiv_self lu]⟩
  · simp only [huv, Bool.false_eq_true, ↓reduceIte] at hr
    simp only [bind, get, getThe, MonadStateOf.get] at hr
    rw [lv_get_bind] at hr
    have hne : (lu == lv) = false := by
      rw [beq_decodeL h.wf hu hv]; simpa using huv
    cases hg : s.eqv.get? (u, v) with
    | some b =>
      simp only [hg] at hr
      obtain ⟨rfl, rfl⟩ := lv_pure_ok hr
      exact ⟨h, Kept.Grows.refl _, by rw [h.eqv_hit hg hu hv]⟩
    | none =>
      simp only [hg] at hr
      obtain ⟨u', s₁, h₁, hr₁⟩ := lv_bind_ok hr
      obtain ⟨hk₁, hg₁, hd₁⟩ := simplifyLH_spec h hu h₁
      obtain ⟨v', s₂, h₂, h₃⟩ := lv_bind_ok hr₁
      obtain ⟨hk₂, hg₂, hd₂⟩ := simplifyLH_spec hk₁ (decodeL_ext hg₁.ext hv) h₂
      have hd₁' := decodeL_ext hg₂.ext hd₁
      have hg₁₂ := hg₁.trans hg₂
      have hsv : (Level.simplify lu == Level.simplify lv) = (u' == v') :=
        beq_decodeL hk₂.wf hd₁' hd₂
      by_cases hs : (u' == v') = true
      · simp only [hs, ↓reduceIte] at h₃
        obtain ⟨o, s₃, ho, ht⟩ := lv_bind_ok h₃
        obtain ⟨rfl, rfl⟩ := lv_pure_ok ho
        have hs' : Level.simplify lu = Level.simplify lv := by
          rw [← hsv] at hs; exact eq_of_beq hs
        obtain ⟨hk₃, hst, hrr⟩ := putEqv_end hk₂ (decodeL_ext hg₁₂.ext hu) (decodeL_ext hg₁₂.ext hv)
          (Level.searchEq_eq (by simp [Level.searchEq, hne, hs'])) ht
        exact ⟨hk₃, by rw [hst]; exact hg₁₂, hrr⟩
      ·
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at h₃
        have hs' : ¬ Level.simplify lu = Level.simplify lv := by
          intro he; apply hs; rw [← hsv, he]; exact beq_self_eq_true _
        rw [lv_get_bind, formAtLH_eq hd₁' hd₂] at h₃
        by_cases hc : Level.form (Level.simplify lu) (Level.simplify lv) ≠ 0
        · rw [ite_eq_left hc] at h₃
          obtain ⟨o, s₃, ho, ht⟩ := lv_bind_ok h₃
          obtain ⟨rfl, rfl⟩ := lv_pure_ok ho
          obtain ⟨hk₃, hst, hrr⟩ := putEqv_end hk₂ (decodeL_ext hg₁₂.ext hu) (decodeL_ext hg₁₂.ext hv)
            (Level.form_isEquiv hc).symm ht
          exact ⟨hk₃, by rw [hst]; exact hg₁₂, hrr⟩
        rw [ite_eq_right hc] at h₃
        obtain ⟨o₁, s₃, h₄, h₅⟩ := lv_bind_ok h₃
        obtain ⟨hk₃, hg₃, b₁, rfl, hb₁⟩ := leqSplitLH_spec hk₂ hd₁' hd₂ h₄
        have hb₁ : Level.searchLe lu lv = some b₁ := hb₁
        have hg₁₃ := hg₁₂.trans hg₃
        cases b₁ with
        | false =>
          simp only at h₅
          obtain ⟨o, s₄, h₆, ht⟩ := lv_bind_ok h₅
          obtain ⟨rfl, rfl⟩ := lv_pure_ok h₆
          obtain ⟨hk₄, hst, hrr⟩ := putEqv_end hk₃ (decodeL_ext hg₁₃.ext hu) (decodeL_ext hg₁₃.ext hv)
            (Level.searchEq_eq (by simp [Level.searchEq, hne, hs', hb₁])) ht
          exact ⟨hk₄, by rw [hst]; exact hg₁₃, hrr⟩
        | true =>
          simp only at h₅
          obtain ⟨o, s₄, h₆, ht⟩ := lv_bind_ok h₅
          obtain ⟨hk₄, hg₄, b₂, rfl, hb₂⟩ :=
            leqSplitLH_spec hk₃ (decodeL_ext hg₃.ext hd₂) (decodeL_ext hg₃.ext hd₁') h₆
          have hb₂ : Level.searchLe lv lu = some b₂ := hb₂
          have hg₁₄ := hg₁₃.trans hg₄
          obtain ⟨hk₅, hst, hrr⟩ := putEqv_end hk₄ (decodeL_ext hg₁₄.ext hu) (decodeL_ext hg₁₄.ext hv)
            (Level.searchEq_eq (by simp [Level.searchEq, hne, hs', hb₁, hb₂])) ht
          exact ⟨hk₅, by rw [hst]; exact hg₁₄, hrr⟩

/-- `isEquivLH_spec` in the exact form of M4a's `CoreSpec.isEquivL` (the store grown). -/
theorem isEquivLH_spec_ext {s s' : RState} {u v : Handle} {lu lv : Level} {r : Option Bool}
    (h : KOK P env fe s) (hu : s.store.decodeL u = some lu) (hv : s.store.decodeL v = some lv)
    (hr : isEquivLH u v s = .ok (r, s')) :
    KOK P env fe s' ∧ s.store.Ext s'.store ∧ r = some (Level.isEquiv lu lv) := by
  obtain ⟨h', hg, hr'⟩ := isEquivLH_spec h hu hv hr
  exact ⟨h', hg.ext, hr'⟩

/-- A pointwise decode survives a store growth. -/
private theorem mapM_decodeL_ext {st st' : Store} (hx : Store.Ext st st') {hs : List Handle}
    {ls : List Level} (h : hs.mapM st.decodeL = some ls) : hs.mapM st'.decodeL = some ls :=
  EnvGrow.mapM_some_mono (fun _ _ hd => decodeL_ext hx hd) h

/-- **Pointwise level comparison through the memo** answers con-leche's `Level.isEquivList`. -/
theorem isEquivListLH_spec {us vs : List Handle} {lus lvs : List Level} :
    ∀ {s s' : RState} {r : Option Bool}, KOK P env fe s →
    us.mapM s.store.decodeL = some lus → vs.mapM s.store.decodeL = some lvs →
    isEquivListLH us vs s = .ok (r, s') →
    KOK P env fe s' ∧ Kept.Grows s.store s'.store ∧ r = some (Level.isEquivList lus lvs) := by
  induction us generalizing vs lus lvs with
  | nil =>
    intro s s' r h hus hvs hr
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hus
    subst hus
    cases vs with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
      subst hvs
      simp only [isEquivListLH, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨h, Kept.Grows.refl _, rfl⟩
    | cons v vs =>
      obtain ⟨lv, lvs', hv, hvs', rfl⟩ := mapM_cons_eq_some' hvs
      simp only [isEquivListLH, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨h, Kept.Grows.refl _, rfl⟩
  | cons u us ih =>
    intro s s' r h hus hvs hr
    obtain ⟨lu, lus', hu, hus', rfl⟩ := mapM_cons_eq_some' hus
    cases vs with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
      subst hvs
      simp only [isEquivListLH, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨h, Kept.Grows.refl _, rfl⟩
    | cons v vs =>
      obtain ⟨lv, lvs', hv, hvs', rfl⟩ := mapM_cons_eq_some' hvs
      simp only [isEquivListLH, bind, StateT.bind] at hr
      cases h1 : isEquivLH u v s with
      | error x => rw [h1] at hr; cases hr
      | ok p =>
        obtain ⟨r₁, s₁⟩ := p
        obtain ⟨hs₁, hg₁, hr₁⟩ := isEquivLH_spec h hu hv h1
        rw [h1] at hr
        simp only [Except.bind] at hr
        subst hr₁
        cases he : Level.isEquiv lu lv with
        | false =>
          rw [he] at hr
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine ⟨hs₁, hg₁, ?_⟩
          simp [Level.isEquivList, he]
        | true =>
          rw [he] at hr
          simp only at hr
          obtain ⟨hs', hg', hr'⟩ :=
            ih hs₁ (mapM_decodeL_ext hg₁.ext hus') (mapM_decodeL_ext hg₁.ext hvs') hr
          refine ⟨hs', hg₁.trans hg', ?_⟩
          rw [hr']
          simp [Level.isEquivList, he]

end ConLecheX86.Link
