import ConLecheX86.Prove.F7.Knot
import ConLecheX86.M3c.Whnf
import ConLecheX86.M3b.Ops

open Kraken.X64

open ConLecheX86.Model ConLeche

namespace ConLecheX86.Prove.F7.Whnf

/-- The whnf slot in the text's order: an easy node is the answer; else the memo; on a miss the loop and a put. -/
def slotH (probe : Handle → RM (Option Handle)) (put : Handle → Handle → RM Unit) (loop : Handle → RM Handle)
    (i : Handle) : RM Handle := do
  if (← get).store.isWhnfEasy i then pure i else
  match ← probe i with
  | some r => pure r
  | none => do
    let r ← loop i
    put i r
    pure r

theorem today_slot (fe : EnvV) (B : Bodies) (hB : B.whnf = M3c.whnfBodyH fe) (f : Nat) (e : Bool) (d : Nat)
    (i : Handle) :
    (knotH fe B (f + 1) e).whnf d i =
      slotH (probeU fe e .whnf) (putUM fe e .whnf) (fun i => M3c.whnfLoopH (knotH fe B f e) fe d whnfLoopFuel i) i := by
  obtain ⟨wc, w, inf, infIO, dq⟩ := B
  change w = _ at hB
  subst hB
  cases e <;> rfl

/-! ## The runs of `slotH` -/

theorem slotH_easy {probe : Handle → RM (Option Handle)} {put : Handle → Handle → RM Unit}
    {loop : Handle → RM Handle} {i : Handle} {σ : RState} (h : σ.store.isWhnfEasy i = true) :
    slotH probe put loop i σ = .ok (i, σ) := by
  simp [slotH, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind]

theorem slotH_hit {probe : Handle → RM (Option Handle)} {put : Handle → Handle → RM Unit}
    {loop : Handle → RM Handle} {i r : Handle} {σ σ' : RState} (h : σ.store.isWhnfEasy i = false)
    (hp : probe i σ = .ok (some r, σ')) :
    slotH probe put loop i σ = .ok (r, σ') := by
  simp [slotH, h, hp, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind]

/-! ## One iteration of the loop -/

section Loop

variable {k : KnotH} {fe : EnvV} {d mf : Nat} {cur e₁ r : Handle} {σ σ₁ σ₂ σ₃ : RState}

/-- Fuel 0 stops. -/
theorem loop_zero : M3c.whnfLoopH k fe d 0 cur σ = .error .exhausted := rfl

/-- A computed literal is the answer. -/
theorem loop_lit (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatH k fe d e₁ σ₁ = .ok (some r, σ₂)) (h3 : M3c.isLitH r σ₂ = .ok (true, σ₂)) :
    M3c.whnfLoopH k fe d (mf + 1) cur σ = .ok (r, σ₂) := by
  simp [M3c.whnfLoopH, h1, h2, h3, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

/-- A computed non-literal goes on. -/
theorem loop_nat (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatH k fe d e₁ σ₁ = .ok (some r, σ₂)) (h3 : M3c.isLitH r σ₂ = .ok (false, σ₂)) :
    M3c.whnfLoopH k fe d (mf + 1) cur σ = M3c.whnfLoopH k fe d mf r σ₂ := by
  simp [M3c.whnfLoopH, h1, h2, h3, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

/-- One delta unfolding goes on. -/
theorem loop_unfold (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatH k fe d e₁ σ₁ = .ok (none, σ₂))
    (h3 : M3c.unfoldDefinitionH fe e₁ σ₂ = .ok (some r, σ₃)) :
    M3c.whnfLoopH k fe d (mf + 1) cur σ = M3c.whnfLoopH k fe d mf r σ₃ := by
  simp [M3c.whnfLoopH, h1, h2, h3, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

/-- No step: the whnfCore answer is the answer. -/
theorem loop_stuck (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatH k fe d e₁ σ₁ = .ok (none, σ₂))
    (h3 : M3c.unfoldDefinitionH fe e₁ σ₂ = .ok (none, σ₃)) :
    M3c.whnfLoopH k fe d (mf + 1) cur σ = .ok (e₁, σ₃) := by
  simp [M3c.whnfLoopH, h1, h2, h3, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

end Loop

/-- `isLitH` reads the node's kind and leaves the state. -/
theorem isLitH_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    M3c.isLitH h σ = .ok ((match v with | .natLit _ | .strLit _ => true | _ => false), σ) := by
  cases v <;> simp [M3c.isLitH, viewE, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind]

/-- The loop's fuel is 2^62 (`whnfLoopFuel` is irreducible in con-leche). -/
theorem whnfLoopFuel_eq : whnfLoopFuel = fuelTop := by
  unfold whnfLoopFuel; rfl

/-- The rest of the whnf slot's run from the loop head: the loop from `cur` with fuel `mf`, then the put. -/
def tailH (k : KnotH) (fe : EnvV) (d : Nat) (put : Handle → Handle → RM Unit) (i : Handle) (mf : Nat)
    (cur : Handle) : RM Handle := do
  let r ← M3c.whnfLoopH k fe d mf cur
  put i r
  pure r

theorem slot_miss_tail {probe : Handle → RM (Option Handle)} {put : Handle → Handle → RM Unit} {k : KnotH}
    {fe : EnvV} {d : Nat} {i : Handle} {σ σ₁ : RState} (h : σ.store.isWhnfEasy i = false)
    (hp : probe i σ = .ok (none, σ₁)) :
    slotH probe put (fun i => M3c.whnfLoopH k fe d whnfLoopFuel i) i σ = tailH k fe d put i whnfLoopFuel i σ₁ := by
  simp [slotH, h, hp, tailH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind]

/-- The put and the answer. -/
def putRet (put : Handle → Handle → RM Unit) (i r : Handle) : RM Handle := do
  put i r
  pure r

theorem putRet_run {put : Handle → Handle → RM Unit} {i r : Handle} {σ σ' : RState}
    (h : put i r σ = .ok ((), σ')) : putRet put i r σ = .ok (r, σ') := by
  simp [putRet, h, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

theorem tailH_eq {k : KnotH} {fe : EnvV} {d : Nat} {put : Handle → Handle → RM Unit} {i : Handle} {mf : Nat}
    {cur : Handle} {σ : RState} :
    tailH k fe d put i mf cur σ =
      (match M3c.whnfLoopH k fe d mf cur σ with
       | .ok (r, σ') => putRet put i r σ'
       | .error e => .error e) := by
  simp only [tailH, putRet, bind, StateT.bind, Except.bind]
  rcases M3c.whnfLoopH k fe d mf cur σ with _ | ⟨r, σ'⟩ <;> rfl

section Tail

variable {k : KnotH} {fe : EnvV} {d mf : Nat} {put : Handle → Handle → RM Unit} {i cur e₁ r : Handle}
  {σ σ₁ σ₂ σ₃ : RState}

theorem tail_nat (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatH k fe d e₁ σ₁ = .ok (some r, σ₂)) (h3 : M3c.isLitH r σ₂ = .ok (false, σ₂)) :
    tailH k fe d put i (mf + 1) cur σ = tailH k fe d put i mf r σ₂ := by
  rw [tailH_eq, tailH_eq, loop_nat h1 h2 h3]

theorem tail_lit (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatH k fe d e₁ σ₁ = .ok (some r, σ₂)) (h3 : M3c.isLitH r σ₂ = .ok (true, σ₂)) :
    tailH k fe d put i (mf + 1) cur σ = putRet put i r σ₂ := by
  rw [tailH_eq, loop_lit h1 h2 h3]

theorem tail_unfold (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatH k fe d e₁ σ₁ = .ok (none, σ₂))
    (h3 : M3c.unfoldDefinitionH fe e₁ σ₂ = .ok (some r, σ₃)) :
    tailH k fe d put i (mf + 1) cur σ = tailH k fe d put i mf r σ₃ := by
  rw [tailH_eq, tailH_eq, loop_unfold h1 h2 h3]

theorem tail_stuck (h1 : k.whnfCore false d cur σ = .ok (e₁, σ₁))
    (h2 : M3c.reduceNatH k fe d e₁ σ₁ = .ok (none, σ₂))
    (h3 : M3c.unfoldDefinitionH fe e₁ σ₂ = .ok (none, σ₃)) :
    tailH k fe d put i (mf + 1) cur σ = putRet put i e₁ σ₃ := by
  rw [tailH_eq, loop_stuck h1 h2 h3]

end Tail

end ConLecheX86.Prove.F7.Whnf
