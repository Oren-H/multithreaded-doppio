module

public import ConLecheX86.F2.Models.Head.Area
public import ConLecheX86.F2.Models.Head.Order
public import ConLecheX86.Hand.Model.ProjLazy

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model

/-- The handles of the environment's `n` slots below the top `e`, in the order of the area: the variable `n - 1` first. -/
def Area.hsBelow (A : Area) (e n : Nat) : Array Handle := ((List.range n).map (fun k => A.h (e - n + k))).toArray

section

variable (lr : Handle → Handle → Array Handle → RM Handle)

mutual

/-- The node of the slot `i`. -/
def wmForceH (A : Area) (i : Nat) : RM (Handle × Area) := do
  if A.h i ≠ 0 then pure (A.h i, A)
  else if A.rh (A.p i) ≠ 0 then pure (A.rh (A.p i), A.setH i (A.rh (A.p i)))
  else do
    let r ← if A.rl (A.p i) = 0 then wmInstH A (A.rt (A.p i)) (Area.ix (A.rtop (A.p i)))
      else wmInstLH A (A.rt (A.p i)) (Area.ix (A.rtop (A.p i))) (A.rl (A.p i))
    pure (r.1, (r.2.setR (A.p i) 2 r.1).setH i r.1)
partial_fixpoint

/-- The `n` slots below `e` built, the lowest one first. -/
def wmSlotsH (A : Area) (e n : Nat) : RM Area := do
  match n with
  | 0 => pure A
  | n + 1 => do
    if A.h (e - (n + 1)) ≠ 0 then wmSlotsH A e n
    else do
      let r ← wmForceH A (e - (n + 1))
      wmSlotsH r.2 e n
partial_fixpoint

/-- The node of `t` under the environment with the top `e`. -/
def wmInstH (A : Area) (t : Handle) (e : Nat) : RM (Handle × Area) := do
  let n := (← get).store.lbr t
  if n = 0 then pure (t, A)
  else do
    let A' ← wmSlotsH A e n
    let r ← askRangeH t (A'.hsBelow e n) 0 n
    pure (r, A')
partial_fixpoint

/-- The node of `t` with the levels of the constant at `L`, under the environment with the top `e`. -/
def wmInstLH (A : Area) (t : Handle) (e : Nat) (L : Handle) : RM (Handle × Area) := do
  let n := (← get).store.lbr t
  let A' ← wmSlotsH A e n
  let r ← asks (lr L t (A'.hsBelow e n))
  pure (r, A')
partial_fixpoint

end

/-- The equation of `wmForceH`. -/
theorem wmForceH_eq (A : Area) (i : Nat) : wmForceH lr A i = (do
    if A.h i ≠ 0 then pure (A.h i, A)
    else if A.rh (A.p i) ≠ 0 then pure (A.rh (A.p i), A.setH i (A.rh (A.p i)))
    else do
      let r ← if A.rl (A.p i) = 0 then wmInstH lr A (A.rt (A.p i)) (Area.ix (A.rtop (A.p i)))
        else wmInstLH lr A (A.rt (A.p i)) (Area.ix (A.rtop (A.p i))) (A.rl (A.p i))
      pure (r.1, (r.2.setR (A.p i) 2 r.1).setH i r.1)) := wmForceH.eq_1 lr A i

theorem wmSlotsH_zero (A : Area) (e : Nat) : wmSlotsH lr A e 0 = pure A := wmSlotsH.eq_1 lr A e

theorem wmSlotsH_succ (A : Area) (e n : Nat) : wmSlotsH lr A e (n + 1) = (do
    if A.h (e - (n + 1)) ≠ 0 then wmSlotsH lr A e n
    else do
      let r ← wmForceH lr A (e - (n + 1))
      wmSlotsH lr r.2 e n) := wmSlotsH.eq_2 lr A e n

/-- The equation of `wmInstH`. -/
theorem wmInstH_eq (A : Area) (t : Handle) (e : Nat) : wmInstH lr A t e = (do
    let n := (← get).store.lbr t
    if n = 0 then pure (t, A)
    else do
      let A' ← wmSlotsH lr A e n
      let r ← askRangeH t (A'.hsBelow e n) 0 n
      pure (r, A')) := wmInstH.eq_1 lr A t e

/-- The equation of `wmInstLH`. -/
theorem wmInstLH_eq (A : Area) (t : Handle) (e : Nat) (L : Handle) : wmInstLH lr A t e L = (do
    let n := (← get).store.lbr t
    let A' ← wmSlotsH lr A e n
    let r ← asks (lr L t (A'.hsBelow e n))
    pure (r, A')) := wmInstLH.eq_1 lr A t e L

end

/-- The levels of the constant at `L` put into `t`. -/
def wmLvH (fe : EnvV) (t L : Handle) : RM Handle := Hand.Model.ProjLazy.constInstH fe L t

end ConLecheX86.Link.Head
