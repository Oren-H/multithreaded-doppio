import ConLecheX86.Prove.F11.Strict.Base
import ConLecheX86.M3k.Model
import ConLecheX86.M3k.Memo

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.OpenRun

namespace ConLecheX86.Prove.F11.Strict

section Rules
variable {d : Nat}

/-- A write that passes the flag by and leaves the context and the two lists. -/
structure Pass (f : RState → RState) : Prop where
  up : ∀ s, f (up s) = Strict.up (f s)
  strict : ∀ s, (f s).strict = s.strict
  ctx : ∀ s, (f s).store.ctx = s.store.ctx
  opened : ∀ s, (f s).opened = s.opened
  lows : ∀ s, (f s).lows = s.lows

theorem Pass.id : Pass (fun s => s) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem st_pass {f : RState → RState} (h : Pass f) : St d (modify f : RM Unit) := st_modify h.up h.strict h.ctx h.opened h.lows

theorem Pass.ite {p : RState → Prop} [∀ s, Decidable (p s)] {f g : RState → RState} (hp : ∀ s, p (Strict.up s) ↔ p s) (hf : Pass f) (hg : Pass g) :
    Pass fun s => if p s then f s else g s := by
  constructor <;> intro s <;> by_cases h : p s
  · show (if p (Strict.up s) then f (Strict.up s) else g (Strict.up s)) = Strict.up (if p s then f s else g s)
    rw [ite_eq_left ((hp s).mpr h), ite_eq_left h]; exact hf.up s
  · show (if p (Strict.up s) then f (Strict.up s) else g (Strict.up s)) = Strict.up (if p s then f s else g s)
    rw [ite_eq_right (fun h' => h ((hp s).mp h')), ite_eq_right h]; exact hg.up s
  · show (if p s then f s else g s).strict = _
    rw [ite_eq_left h]; exact hf.strict s
  · show (if p s then f s else g s).strict = _
    rw [ite_eq_right h]; exact hg.strict s
  · show (if p s then f s else g s).store.ctx = _
    rw [ite_eq_left h]; exact hf.ctx s
  · show (if p s then f s else g s).store.ctx = _
    rw [ite_eq_right h]; exact hg.ctx s
  · show (if p s then f s else g s).opened = _
    rw [ite_eq_left h]; exact hf.opened s
  · show (if p s then f s else g s).opened = _
    rw [ite_eq_right h]; exact hg.opened s
  · show (if p s then f s else g s).lows = _
    rw [ite_eq_left h]; exact hf.lows s
  · show (if p s then f s else g s).lows = _
    rw [ite_eq_right h]; exact hg.lows s

theorem pass_xPut (k : Handle) (g : XRec → XRec) : Pass (fun s => s.xPut k g) := by
  have h : ∀ s : RState, (s.xPut k g = s ∧ (up s).xPut k g = up s) ∨ ∃ m, s.xPut k g = { s with xrec := m } ∧ (up s).xPut k g = { up s with xrec := m } := fun s => by
    cases hx : s.xrec[k]? with
    | some x =>
      have hx' : (up s).xrec[k]? = some x := hx
      exact .inr ⟨s.xrec.insert k (g x), by unfold RState.xPut; rw [hx], by unfold RState.xPut; rw [hx']; rfl⟩
    | none =>
      have hx' : (up s).xrec[k]? = none := hx
      by_cases hc : s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim
      · exact .inr ⟨s.xrec.insert k (g {}), by unfold RState.xPut; rw [hx]; exact ite_eq_left hc, by unfold RState.xPut; rw [hx']; exact ite_eq_left hc⟩
      · exact .inl ⟨by unfold RState.xPut; rw [hx]; exact ite_eq_right hc, by unfold RState.xPut; rw [hx']; exact ite_eq_right hc⟩
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · show (up s).xPut k g = up (s.xPut k g)
    rcases h s with ⟨e, e'⟩ | ⟨m, e, e'⟩ <;> rw [e, e'] <;> rfl
  · rcases h s with ⟨e, -⟩ | ⟨m, e, -⟩ <;> exact (congrArg RState.strict e).trans rfl
  · rcases h s with ⟨e, -⟩ | ⟨m, e, -⟩ <;> exact (congrArg (fun t : RState => t.store.ctx) e).trans rfl
  · rcases h s with ⟨e, -⟩ | ⟨m, e, -⟩ <;> exact (congrArg RState.opened e).trans rfl
  · rcases h s with ⟨e, -⟩ | ⟨m, e, -⟩ <;> exact (congrArg RState.lows e).trans rfl

theorem pass_xPutW (q : Bool) (k : Handle) (g : XRec → XRec) : Pass (fun s => s.xPutW q k g) := by
  have h : ∀ s : RState, ∃ m m2, s.xPutW q k g = { s with xrec := m, xrec2 := m2 } ∧ (up s).xPutW q k g = { up s with xrec := m, xrec2 := m2 } := fun s => by
    refine ⟨(s.xPutW q k g).xrec, (s.xPutW q k g).xrec2, ConLecheX86.Link.RState.xPutW_eq s q k g, ?_⟩
    have h1 : ((up s).xPutW q k g).xrec = (s.xPutW q k g).xrec ∧ ((up s).xPutW q k g).xrec2 = (s.xPutW q k g).xrec2 := by
      unfold RState.xPutW RState.xPut2
      show (match s.xrec[k]? with | some x => _ | none => _ : RState).xrec = _ ∧ (match s.xrec[k]? with | some x => _ | none => _ : RState).xrec2 = _
      cases s.xrec[k]? with
      | some x => exact ⟨rfl, rfl⟩
      | none =>
        dsimp only
        by_cases hc : s.xRoom
        · rw [ite_eq_left hc, ite_eq_left (show (up s).xRoom from hc)]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hc, ite_eq_right (show ¬ (up s).xRoom from hc)]
          cases q
          · exact ⟨rfl, rfl⟩
          · rw [ite_eq_left rfl, ite_eq_left rfl]
            cases (g {}).whnfP with
            | none => exact ⟨rfl, rfl⟩
            | some v =>
              dsimp only
              by_cases h2 : s.x2Off = true
              · rw [ite_eq_left h2, ite_eq_left (show (up s).x2Off = true from h2)]; exact ⟨rfl, rfl⟩
              · rw [ite_eq_right h2, ite_eq_right (show ¬ (up s).x2Off = true from h2)]; exact ⟨rfl, rfl⟩
    rw [ConLecheX86.Link.RState.xPutW_eq (up s) q k g, h1.1, h1.2]
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · show (up s).xPutW q k g = up (s.xPutW q k g)
    obtain ⟨m, m2, e1, e2⟩ := h s
    rw [e1, e2]; rfl
  · obtain ⟨m, m2, e1, -⟩ := h s; exact (congrArg RState.strict e1).trans rfl
  · obtain ⟨m, m2, e1, -⟩ := h s; exact (congrArg (fun t : RState => t.store.ctx) e1).trans rfl
  · obtain ⟨m, m2, e1, -⟩ := h s; exact (congrArg RState.opened e1).trans rfl
  · obtain ⟨m, m2, e1, -⟩ := h s; exact (congrArg RState.lows e1).trans rfl

/-! The pairs' table is written with no look at the flag. -/

theorem up_put2 (s : RState) (k : PairKey) (r : Bool) : (up s).put2 k r = up (s.put2 k r) := rfl

theorem up_aside (s : RState) (w : Way) : (up s).aside w = up (s.aside w) := by
  unfold RState.aside
  split
  · rfl
  · exact up_put2 _ _ _

theorem up_putOver (s : RState) (i : Nat) (w₀ : Option Way) (w : Way) (k : PairKey) (r : Bool) : (up s).putOver i w₀ w k r = up (s.putOver i w₀ w k r) := by
  unfold RState.putOver
  rw [up_aside, up_put2]
  rfl

theorem up_putWay (s : RState) (e ph : Bool) (k : Handle × Handle) (r : Bool) : (up s).putWay e ph k r = up (s.putWay e ph k r) := by
  unfold RState.putWay
  have hp : (up s).pair[pairSet (up s).pairLog k]? = s.pair[pairSet s.pairLog k]? := rfl
  dsimp only
  rw [hp]
  rcases s.pair[pairSet s.pairLog k]? with _ | ⟨w₀, _ | w₁⟩
  · rfl
  · rfl
  · dsimp only
    by_cases h : w₁.num = s.pnum
    · have h' : w₁.num = (up s).pnum := h
      rw [if_pos h', if_pos h]
      by_cases ht : s.tight = true
      · have ht' : (up s).tight = true := ht
        rw [if_pos ht', if_pos ht]
        rfl
      · have ht' : ¬ (up s).tight = true := ht
        rw [if_neg ht', if_neg ht]
        exact up_putOver s _ w₀ w₁ _ r
    · have h' : ¬ w₁.num = (up s).pnum := h
      rw [if_neg h', if_neg h]
      rfl

theorem pass_putWay (e ph : Bool) (k : Handle × Handle) (r : Bool) : Pass (fun s => s.putWay e ph k r) := by
  have h := fun s : RState => ConLecheX86.Link.RState.putWay_only s e ph k r
  refine ⟨fun s => up_putWay s e ph k r, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact (congrArg RState.strict (h s)).trans rfl
  · exact (congrArg (fun t : RState => t.store.ctx) (h s)).trans rfl
  · exact (congrArg RState.opened (h s)).trans rfl
  · exact (congrArg RState.lows (h s)).trans rfl

theorem pass_putB (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) : Pass (fun s => s.putB fe e a b r) :=
  Pass.ite (p := fun s => (s.store.resBit a && s.store.resBit b) = true) (fun _ => Iff.rfl) (pass_putWay e false (a, b) r)
    (Pass.ite (p := fun _ => (!fe.ovl.isEmpty) = true) (fun _ => Iff.rfl) (pass_putWay e true (a, b) r) Pass.id)

/-! ### Writes -/

/-- The refresh of an R bit changes the bits alone. -/
theorem fresh_same {fe : EnvV} {s t : RState} {k : Handle} (h : RState.freshFor fe s k = some t) :
    t.store.ctx = s.store.ctx ∧ t.strict = s.strict ∧ t.opened = s.opened ∧ t.lows = s.lows := by
  unfold RState.freshFor at h
  split at h
  · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl, rfl⟩
  · unfold RState.fresh at h
    split at h
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨?_, rfl, rfl, rfl⟩
      unfold resMarkH at hp
      split at hp
      · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hp; rfl
      · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hp; rfl
    · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem st_freshH (fe : EnvV) (k : Handle) : St d (freshH fe k) := fun s s' a hs h => by
  have hf : (match RState.freshFor fe s k with | some t => (set t : RM Unit) | none => throw Stop.exhausted) s = .ok (a, s') := h
  have key : RState.freshFor fe (up s) k = (RState.freshFor fe s k).map up := by
    unfold RState.freshFor
    show (if s.store.resBit k then some (up s) else RState.fresh fe (up s) k) = _
    split
    · rfl
    · unfold RState.fresh
      show (if fe.ovl.isEmpty then (ConLecheX86.Model.resMarkH s.store fe s.store.natRes s.store.strRes k).map _ else some (up s)) = _
      split
      · cases ConLecheX86.Model.resMarkH s.store fe s.store.natRes s.store.strRes k <;> rfl
      · rfl
  cases ht : RState.freshFor fe s k with
  | none => rw [ht] at hf; exact nomatch hf
  | some t =>
    rw [ht] at hf
    have he : (((), t) : Unit × RState) = (a, s') := Except.ok.inj hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hc, hsh⟩ := fresh_same ht
    refine ⟨⟨hsh.1.trans hs, by rw [hsh.2.1]; exact .refl _ _, by rw [hsh.2.2]; exact .refl _ _⟩, fun _ => ⟨?_, hc⟩⟩
    show (match RState.freshFor fe (up s) k with | some t => (set t : RM Unit) | none => throw Stop.exhausted) (up s) = _
    rw [key, ht]; rfl

theorem st_putConstTy (k v : Handle) : St d (putConstTy k v) := by
  unfold putConstTy
  exact st_pass (Pass.ite (p := fun s => s.store.resBit k = true) (fun _ => Iff.rfl) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ Pass.id)

theorem st_markConstTy (k : Handle) : St d (markConstTy k) := by
  unfold markConstTy
  exact st_pass ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem st_putConstVal (k v : Handle) : St d (putConstVal k v) := by
  unfold putConstVal
  exact st_pass (Pass.ite (p := fun s => s.store.resBit k = true) (fun _ => Iff.rfl) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ Pass.id)

theorem pass_putRule (k : Handle × Handle × Handle) (v : Handle) : Pass (fun s => s.putRule k v) := by
  have hu : ∀ s : RState, (up s).putRule k v = up (s.putRule k v) := fun s => by
    unfold RState.putRule RState.dropRule RState.sleep
    show ({ (match s.ruleC[ruleSlot s.sideLog k]? with | some (k₀, v₀) => _ | none => _ : RState) with ruleC := _ } : RState) = _
    cases s.ruleC[ruleSlot s.sideLog k]? with
    | none => rfl
    | some e =>
      obtain ⟨k₀, v₀⟩ := e
      dsimp only
      by_cases h0 : k₀ = k
      · rw [ite_eq_left h0, ite_eq_left h0]; rfl
      · rw [ite_eq_right h0, ite_eq_right h0]
        show ({ (match RuleSpare.keep s.spareC k₀ v₀ 16 (RuleSpare.start (ruleSlot s.sideLog k)) with | some t => _ | none => _ : RState) with ruleC := _ } : RState) = _
        cases RuleSpare.keep s.spareC k₀ v₀ 16 (RuleSpare.start (ruleSlot s.sideLog k)) <;> rfl
  have he := fun s : RState => ConLecheX86.Link.RState.putRule_eq s k v
  exact ⟨hu, fun s => (congrArg RState.strict (he s)).trans rfl, fun s => (congrArg (fun t : RState => t.store.ctx) (he s)).trans rfl,
    fun s => (congrArg RState.opened (he s)).trans rfl, fun s => (congrArg RState.lows (he s)).trans rfl⟩

theorem st_putRuleBody (fe : EnvV) (k : Handle × Handle × Handle) (v : Handle) : St d (putRuleBody fe k v) := by
  unfold putRuleBody
  exact st_pass (Pass.ite (p := fun s => fe.base.declared s.store k.1 = true) (fun _ => Iff.rfl) (pass_putRule k v) Pass.id)

/-! ### Probes -/

theorem st_probeU (fe : EnvV) (e : Bool) (sl : Slot) (k : Handle) : St d (probeU fe e sl k) := by
  unfold probeU
  refine st_get_bind (fun s => ?_) (fun s => ?_)
  · cases e <;> cases sl <;> rfl
  · split
    · exact st_pure _
    · split <;> exact st_pure _

theorem st_probeB (fe : EnvV) (e : Bool) (a b : Handle) : St d (probeB fe e a b) := by
  unfold probeB
  refine st_get_bind (fun s => rfl) (fun s => ?_)
  split
  · exact st_pure _
  · split <;> exact st_pure _

theorem st_probeConstTyAt (k : Handle) : St d (probeConstTyAt k) := by unfold probeConstTyAt; exact st_get_pure fun _ => rfl
theorem st_constTyFirst (fe : EnvV) (k : Handle) : St d (constTyFirst fe k) := by unfold constTyFirst; exact st_get_pure fun _ => rfl
theorem st_probeConstVal (k : Handle) : St d (probeConstVal k) := by unfold probeConstVal; exact st_get_pure fun _ => rfl
theorem st_probeRuleBody (k : Handle × Handle × Handle) : St d (probeRuleBody k) := by unfold probeRuleBody; exact st_get_pure fun _ => rfl

theorem st_whnfCoreLookupH (fe : EnvV) (e c : Bool) (h : Handle) : St d (whnfCoreLookupH fe e c h) := by
  unfold whnfCoreLookupH
  exact st_ite (st_pure _) (st_probeU _ _ _ _)

/-! ### Wrappers -/

theorem st_putBM (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) : St d (putBM fe e a b r) := by
  unfold putBM
  refine st_bind (st_freshH fe a) (fun _ => ?_)
  refine st_get_bind (fun _ => rfl) (fun _ => ?_)
  exact st_ite (st_bind (st_freshH fe b) (fun _ => st_pass (pass_putB fe e a b r))) (st_pass (pass_putB fe e a b r))

theorem st_putConstTyF (fe : EnvV) (k v : Handle) : St d (putConstTyF fe k v) := by
  unfold putConstTyF; exact st_bind (st_freshH fe k) (fun _ => st_putConstTy k v)

theorem st_putConstValF (fe : EnvV) (k v : Handle) : St d (putConstValF fe k v) := by
  unfold putConstValF; exact st_bind (st_freshH fe k) (fun _ => st_putConstVal k v)

theorem st_forM {α : Type} {f : α → RM Unit} (hf : ∀ x, St d (f x)) : ∀ l : List α, St d (l.forM f)
  | [] => st_pure _
  | x :: l => st_bind (hf x) (fun _ => st_forM hf l)

theorem st_memoB (fe : EnvV) (e : Bool) {body : Nat → Handle → Handle → RM Bool} (hb : ∀ d a b, St d (body d a b)) (d : Nat) (a b : Handle) :
    St d (memoB fe e body d a b) := by
  unfold memoB
  split
  · exact st_pure _
  · refine st_bind (st_probeB fe e a b) (fun o => ?_)
    split
    · exact st_pure _
    · refine st_get_bind (fun _ => rfl) (fun s => ?_)
      exact st_bind (hb d a b) (fun r => st_ite (st_bind (st_pass (pass_putWay e false (a, b) r)) (fun _ => st_pure _)) (st_bind (st_putBM fe e a b r) (fun _ => st_pure _)))

theorem st_constTyAtFH (fe : EnvV) {compute : Handle → RM Handle} (hc : ∀ k, St d (compute k)) (k : Handle) : St d (constTyAtFH fe compute k) := by
  unfold constTyAtFH
  refine st_bind (st_probeConstTyAt k) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_bind (hc k) (fun i => st_bind (st_putConstTyF fe k i) (fun _ => st_pure _))

theorem st_constValAtFH (fe : EnvV) {compute : Handle → RM Handle} (hc : ∀ k, St d (compute k)) (k : Handle) : St d (constValAtFH fe compute k) := by
  unfold constValAtFH
  refine st_bind (st_probeConstVal k) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_bind (hc k) (fun i => st_bind (st_putConstValF fe k i) (fun _ => st_pure _))

theorem st_ruleBodyAtH (fe : EnvV) {compute : Handle × Handle × Handle → RM Handle} (hc : ∀ k, St d (compute k)) (k : Handle × Handle × Handle) :
    St d (ruleBodyAtH fe compute k) := by
  unfold ruleBodyAtH
  refine st_bind (st_probeRuleBody k) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_bind (hc k) (fun i => st_bind (st_putRuleBody fe k i) (fun _ => st_pure _))

end Rules

/-! ## The knot -/

/-- **Every entry of a knot has the law at the depth it is asked at.** -/
structure StKnot (K : KnotH) : Prop where
  whnfCore : ∀ c d i, St d (K.whnfCore c d i)
  whnf : ∀ d i, St d (K.whnf d i)
  infer : ∀ d i, St d (K.infer d i)
  inferIO : ∀ d i, St d (K.inferIO d i)
  defeq : ∀ d a b, St d (K.defeq d a b)
  defeqE : ∀ d a b, St d (K.defeqE d a b)

/-- **What the bodies must give**, each for a knot one level down that has the law. -/
structure StBodies (B : Bodies) : Prop where
  whnfCore : ∀ e K, StKnot K → ∀ c d i, St d (B.whnfCore e K c d i)
  whnf : ∀ e K, StKnot K → ∀ d i, St d (B.whnf e K d i)
  infer : ∀ e K, StKnot K → ∀ d i, St d (B.infer e K d i)
  inferIO : ∀ e K, StKnot K → ∀ d i, St d (B.inferIO e K d i)
  defeq : ∀ e K, StKnot K → ∀ d a b, St d (B.defeq e K d a b)
  inferW : ∀ e K, StKnot K → ∀ d i p, St d (B.inferW e K d i p)

theorem stKnot_exhausted : StKnot KnotH.exhausted where
  whnfCore := fun _ _ _ => st_throw _
  whnf := fun _ _ => st_throw _
  infer := fun _ _ => st_throw _
  inferIO := fun _ _ => st_throw _
  defeq := fun _ _ _ => st_throw _
  defeqE := fun _ _ _ => st_throw _

end ConLecheX86.Prove.F11.Strict
