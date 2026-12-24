module
public import ConLecheX86.Hand.Model.ProjLazy

@[expose] public section

namespace ConLecheX86.Hand.Model.SeenBy

open ConLeche
open ConLecheX86.Model

/-- The mark that the asker `i` leaves. -/
def markOf (i : Nat) : Nat := (i + 3) % 2 ^ 32

theorem markOf_lt (i : Nat) : markOf i < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- The answer of `kr_x_seen_by(pe, i)` at `s`. -/
def seenByAns (s : RState) (pe : Handle) (i : Nat) : Nat :=
  if s.store.resBit pe then
    match s.xrec[pe]? with
    | some x => if x.whnfP.isSome then 2 else if x.seen = 0 then 0 else if x.seen = markOf i then 1 else 2
    | none => if s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim then 0 else 2
  else 2

/-- The key's record answers without a write: it keeps the plain `whnf`, or somebody has left a mark. -/
def markStays (s : RState) (pe : Handle) : Bool :=
  match s.xrec[pe]? with
  | some x => x.whnfP.isSome || x.seen != 0
  | none => false

def seenByPut (s : RState) (pe : Handle) (i : Nat) : RState :=
  if s.store.resBit pe = true ∧ markStays s pe = false then s.xPut pe fun x => { x with seen := markOf i } else s

/-- **The model of `kr_x_seen_by(pe, i)`**: the answer `seenByAns` and the write `seenByPut`. -/
def xSeenByH (pe : Handle) (i : Nat) : RM Nat := do
  let s ← get
  set (seenByPut s pe i)
  pure (seenByAns s pe i)

def askSeenByH (pe : Handle) (i : Nat) : RM Nat := do
  let a ← xSeenByH pe i
  if a = 0 then asks (pure a) else pure a

/-- `xSeenByH` as a state function. -/
theorem xSeenByH_run (pe : Handle) (i : Nat) (s : RState) :
    xSeenByH pe i s = .ok (seenByAns s pe i, seenByPut s pe i) := rfl

end ConLecheX86.Hand.Model.SeenBy
