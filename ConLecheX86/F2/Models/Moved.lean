module

public import ConLecheX86.F2.Models.DefeqG
public import ConLecheX86.M3a.CloseH
public import ConLecheX86.M3a.OpenH

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

def mqNodes : Nat := 32

def mqMost : Nat := 2048

def mqAgain : Nat := 2 ^ 19

def mqRoom : Nat := 2 ^ 20

/-! ## The walk that only looks -/

structure MqW where
  ok : Bool
  x : H
  left : Nat

/-- **`mq_walk`**: over the nodes below `e` that hold a variable, not into the variables' types. -/
def Store.mqWalk (st : Store) (y : H) : Nat → H → H → Nat → MqW
  | 0, _, x, _ => ⟨false, x, 0⟩
  | f + 1, e, x, n =>
    if st.hasFV e = false then ⟨true, x, n⟩ else
    match n with
    | 0 => ⟨false, x, 0⟩
    | n + 1 =>
      match st.viewE? e with
      | some (.app g a) =>
        let r := st.mqWalk y f a x n
        if r.ok then st.mqWalk y f g r.x r.left else r
      | some (.lam t b) =>
        let r := st.mqWalk y f t x n
        if r.ok then st.mqWalk y f b r.x r.left else r
      | some (.forallE t b) =>
        let r := st.mqWalk y f t x n
        if r.ok then st.mqWalk y f b r.x r.left else r
      | some (.letE t v b) =>
        let r := st.mqWalk y f t x n
        if r.ok then
          let r := st.mqWalk y f v r.x r.left
          if r.ok then st.mqWalk y f b r.x r.left else r
        else r
      | some (.proj _ _ s) => st.mqWalk y f s x n
      | some (.fvar i t) =>
        if e = y ∨ st.hasFV t = true ∨ i < nameBase then ⟨false, x, n⟩
        else if i < mqName then ⟨true, x, n⟩
        else if x = 0 ∨ x = e then ⟨true, e, n⟩
        else ⟨false, x, n⟩
      | _ => ⟨false, x, n⟩

/-- Both sides, one after the other. -/
def Store.mqLook (st : Store) (y a b : H) (n : Nat) : MqW :=
  let r := st.mqWalk y (a + 1) a 0 n
  if r.ok then st.mqWalk y (b + 1) b r.x r.left else r

/-- The place of `x` among the names given, the first place of its type, and the variable there. -/
def RState.mqFirst (s : RState) (x : H) : Option (Nat × Nat × H) :=
  match s.opened.idxOf? x, s.store.varTy x with
  | some p, some T =>
    match s.opened.findIdx? (fun v => decide (s.store.varTy v = some T)) with
    | some q => some (p, q, s.opened[q]?.getD 0)
    | none => none
  | _, _ => none

def mqSetPlace (p : BitVec 32) : RM Unit := modify fun s => { s with hm := { s.hm with w := { s.hm.w with mqPlace := p } } }

def mqSetGate (g : BitVec 64) : RM Unit := modify fun s => { s with hm := { s.hm with w := { s.hm.w with mqGate := g } } }

def mqSetCred (c : BitVec 64) : RM Unit := modify fun s => { s with hm := { s.hm with w := { s.hm.w with mqCred := c } } }

/-- No look before `mqAgain` more units are made. -/
def mqShutH : RM Unit := do
  let s ← get
  mqSetGate (BitVec.ofNat 64 (s.store.top + mqAgain))

structure MqAsk where
  p : Nat
  q : Nat
  x : H
  x' : H

/-- `x`, at the place `p`, out of `e`, and `x'` in. -/
def mqPutH (p : Nat) (x x' e : H) : RM H := do
  let r ← closeH p [x] e
  inst1H r x'

/-- **What `mq_move` decides**: `none`: the question is asked as it is. -/
def mqMoveH (d : Nat) (a b : H) : RM (Option MqAsk) := do
  let s ← get
  if s.mqStands s.hm.w.mqPlace.toNat = false then do
    mqSetPlace (-1)
    pure none
  else if d ≤ s.hm.w.mqPlace.toNat then pure none
  else do
    let c := s.hm.w.mqCred + BitVec.ofNat 64 mqNodes
    mqSetCred c
    if s.store.top < s.hm.w.mqGate.toNat ∨ s.store.cap < s.store.top + mqRoom ∨ s.store.lbr a ≠ 0 ∨ s.store.lbr b ≠ 0 ∨ 2 ^ 29 < d then pure none
    else do
      let n := min c.toNat mqMost
      let r := s.store.mqLook 0 a b n
      mqSetCred (c - BitVec.ofNat 64 (n - r.left))
      if r.ok = false then do
        mqShutH
        pure none
      else if r.x = 0 then pure none
      else
        match s.mqFirst r.x with
        | none => do
          mqShutH
          pure none
        | some (p, q, x') =>
          if (s.store.mqLook x' a b n).ok = false then do
            mqShutH
            pure none
          else pure (some ⟨p, q, r.x, x'⟩)

/-- The two new sides. -/
def mqSidesH (m : MqAsk) (a b : H) : RM (H × H) := do
  let a' ← mqPutH m.p m.x m.x' a
  let b' ← mqPutH m.p m.x m.x' b
  pure (a', b')

/-- `x'` stands open at the place `q` while `c` runs; behind it what is open is as before. The machine does nothing for it. -/
def withSet {α : Type} (q : Nat) (x' : H) (c : RM α) : RM α := do
  let s ← get
  setCtx (s.store.ctx.set q x')
  let r ← c
  setCtx s.store.ctx
  pure r

def mqRestH (rest : RM Bool) : RM Bool := do
  mqSetGate (-1)
  let r ← rest
  mqSetGate 0
  pure r

def movedH (fe : EnvV) (eager : Bool) (d : Nat) (a b : H) (rest : RM Bool) : RM Bool := do
  let s ← get
  if s.hm.w.mqPlace = -1 then rest else
  match ← mqMoveH d a b with
  | none => rest
  | some m => do
    let n ← withSet m.q m.x' (mqSidesH m a b)
    memoB fe eager (fun _ _ _ => mqRestH rest) d n.1 n.2

end ConLecheX86.Model
