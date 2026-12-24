module

public import ConLecheX86.M3a.RedBase

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

def hgtE : Expr → Nat
  | .app f a => max (hgtE f) (hgtE a) + 1
  | .lam t b => max (hgtE t) (hgtE b) + 1
  | .forallE t b => max (hgtE t) (hgtE b) + 1
  | .letE t v b => max (max (hgtE t) (hgtE v)) (hgtE b) + 2
  | .proj _ _ e => hgtE e + 1
  | _ => 1

def deepT (st : Store) (h : Handle) : Bool :=
  match st.decodeE h with
  | some E => decide (15 ≤ hgtE E)
  | none => false

@[inline] def asks {α : Type} (m : RM α) : RM α := do
  modify RState.asked
  m

@[inline] def asksIf {α : Type} (b : Bool) (m : RM α) : RM α := if b then asks m else m

def askGot {α : Type} (m : RM (Option α)) : RM (Option α) := do
  match ← m with
  | some a => asks (pure (some a))
  | none => pure none

def askRangeH (t : Handle) (args : Array Handle) (s i : Nat) : RM Handle := do
  let st ← get
  asksIf (deepT st.store t) (Red.instRevRange t args s i)

def askBetaH (e t : Handle) (args : Array Handle) (s i : Nat) : RM Handle := do
  let st ← get
  asksIf (st.store.lbr e != 0 || deepT st.store t) (Red.instRevRange t args s i)

theorem askGot_none {α : Type} {m : RM (Option α)} {σ : RState} (h : m σ = .ok (none, σ)) : askGot m σ = .ok (none, σ) := by
  show (m σ >>= fun q => _) = _
  rw [h]; rfl

theorem askGot_some {α : Type} {m : RM (Option α)} {σ : RState} {a : α} (h : m σ = .ok (some a, σ)) : askGot m σ = .ok (some a, σ.asked) := by
  show (m σ >>= fun q => _) = _
  rw [h]; rfl

@[simp] theorem asked_store (s : RState) : s.asked.store = s.store := rfl

theorem asks_run {α : Type} (m : RM α) (s : RState) : asks m s = m s.asked := rfl

theorem asks_bind {α β : Type} (m : RM α) (f : α → RM β) (s : RState) : (asks m >>= f) s = (m >>= f) s.asked := rfl

theorem asksIf_run {α : Type} (b : Bool) (m : RM α) (s : RState) : asksIf b m s = m (if b then s.asked else s) := by cases b <;> rfl

theorem askRangeH_run (t : Handle) (args : Array Handle) (s i : Nat) (σ : RState) :
    askRangeH t args s i σ = (Red.instRevRange t args s i) (if deepT σ.store t then σ.asked else σ) := asksIf_run _ _ σ

theorem askBetaH_run (e t : Handle) (args : Array Handle) (s i : Nat) (σ : RState) :
    askBetaH e t args s i σ = (Red.instRevRange t args s i) (if σ.store.lbr e != 0 || deepT σ.store t then σ.asked else σ) := asksIf_run _ _ σ

def RState.cnt (s : RState) (n : BitVec 64) : RState := { s with hm := { s.hm with w := { s.hm.w with deepSeen := n } } }

theorem asked_cnt (s : RState) : s.asked = s.cnt (s.hm.w.deepSeen + 1#64) := rfl

theorem cnt_self (s : RState) : s.cnt s.hm.w.deepSeen = s := rfl

@[simp] theorem cnt_store (s : RState) (n : BitVec 64) : (s.cnt n).store = s.store := rfl

theorem askRangeH_ok {t : Handle} {args : Array Handle} {s i : Nat} {σ σ' : RState} {r : Handle} (h : askRangeH t args s i σ = .ok (r, σ')) :
    ∃ n, (Red.instRevRange t args s i) (σ.cnt n) = .ok (r, σ') := by
  rw [askRangeH_run] at h
  split at h
  · exact ⟨_, h⟩
  · exact ⟨σ.hm.w.deepSeen, h⟩

end ConLecheX86.Model
