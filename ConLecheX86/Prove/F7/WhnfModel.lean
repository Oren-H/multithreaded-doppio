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

/-! ## The runs of `slotH` -/

def slotW (probe : Handle → RM (Option Handle)) (put : BitVec 64 → Handle → Handle → RM Unit) (loop : Handle → RM Handle) (i : Handle) : RM Handle := do
  if (← get).store.isWhnfEasy i then pure i else
  match ← probe i with
  | some r => pure r
  | none => do
    let s ← get
    let r ← loop i
    put s.hm.w.deepSeen i r
    pure r

theorem slotW_easy {probe : Handle → RM (Option Handle)} {put : BitVec 64 → Handle → Handle → RM Unit} {loop : Handle → RM Handle} {i : Handle} {σ : RState}
    (h : σ.store.isWhnfEasy i = true) : slotW probe put loop i σ = .ok (i, σ) := by
  simp [slotW, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]

theorem slotW_hit {probe : Handle → RM (Option Handle)} {put : BitVec 64 → Handle → Handle → RM Unit} {loop : Handle → RM Handle} {i r : Handle} {σ σ' : RState}
    (h : σ.store.isWhnfEasy i = false) (hp : probe i σ = .ok (some r, σ')) : slotW probe put loop i σ = .ok (r, σ') := by
  simp [slotW, h, hp, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]

theorem slotW_miss {probe : Handle → RM (Option Handle)} {put : BitVec 64 → Handle → Handle → RM Unit} {loop : Handle → RM Handle} {i : Handle} {σ σ' : RState}
    (hp : probe i σ = .ok (none, σ')) : slotW probe put loop i σ = slotH probe (put σ'.hm.w.deepSeen) loop i σ := by
  cases h : σ.store.isWhnfEasy i <;>
    simp [slotW, slotH, h, hp, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]

/-! ## One iteration of the loop -/

section Loop

variable {k : KnotH} {fe : EnvV} {d mf : Nat} {cur e₁ r : Handle} {σ σ₁ σ₂ σ₃ : RState}

end Loop

/-- `isLitH` reads the node's kind and leaves the state. -/
theorem isLitH_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    M3c.isLitH h σ = .ok ((match v with | .natLit _ | .strLit _ => true | _ => false), σ) := by
  cases v <;> simp [M3c.isLitH, viewE, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind]

/-- The loop of `whnf`'s own runs on half of it. -/
theorem ownRounds_two : fuelTop = 2 * ConLecheX86.Link.RoundBudget.ownRounds := by
  rw [ConLecheX86.Link.RoundBudget.ownRounds_eq]; rfl

/-- The put and the answer. -/
def putRet (put : Handle → Handle → RM Unit) (i r : Handle) : RM Handle := do
  put i r
  pure r

theorem putRet_run {put : Handle → Handle → RM Unit} {i r : Handle} {σ σ' : RState}
    (h : put i r σ = .ok ((), σ')) : putRet put i r σ = .ok (r, σ') := by
  simp [putRet, h, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

section Tail

variable {k : KnotH} {fe : EnvV} {d mf : Nat} {put : Handle → Handle → RM Unit} {i cur e₁ r : Handle}
  {σ σ₁ σ₂ σ₃ : RState}

end Tail

end ConLecheX86.Prove.F7.Whnf
