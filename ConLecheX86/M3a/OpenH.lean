module

public import ConLecheX86.M3a.RedBase

@[expose] public section

namespace ConLecheX86.Model

/-- The first `d` places of `l`; 0 where `l` ends. -/
def padTo (l : List Handle) (d : Nat) : List Handle := l.take d ++ List.replicate (d - l.length) 0

/-- What is open, set. -/
def setCtx (G : List Handle) : RM Unit := modify fun s => { s with store := s.store.withCtx G }

/-- The variable number `r` of the type `T`, where number 0 is the node `v₀`. -/
def nameNode (T v₀ : Handle) (r : Nat) : RM Handle := if r = 0 then pure v₀ else Red.mkE (.fvar (nameBase + r) T)

def mqName : Nat := nameBase + 1073741823

/-- `v` is a variable whose number is `mqName` or more. -/
def _root_.ConLecheX86.Model.Store.mqHigh (st : Store) (v : Handle) : Bool :=
  match st.viewE? v with
  | some (.fvar i _) => decide (mqName ≤ i)
  | _ => false

/-- The place `p` of the names given has such a variable. -/
def _root_.ConLecheX86.Model.Store.mqStandsAt (st : Store) (opened : List Handle) (p : Nat) : Bool :=
  match opened[p]? with
  | some v => st.mqHigh v
  | none => false

def RState.mqStands (s : RState) (p : Nat) : Bool := s.store.mqStandsAt s.opened p

/-- **The least place of such a variable** (`S_MQ_PLACE`), behind the opening of `v` at the depth `d`: the one known stays where it is below `d` and still has one. -/
def _root_.ConLecheX86.Model.Store.mqPlaceAt (st : Store) (opened : List Handle) (mq : BitVec 32) (d : Nat) (v : Handle) : BitVec 32 :=
  if st.mqHigh v = true ∧ ¬ (mq.toNat < d ∧ st.mqStandsAt opened mq.toNat = true) then BitVec.ofNat 32 d else mq

/-- What is open and which names are given, behind the opening of `v` at the depth `d`; `first`: the first variable of its nest. -/
def putName (first : Bool) (d : Nat) (v : Handle) : RM Unit := modify fun s =>
  { s with store := s.store.withCtx (padTo s.store.ctx d ++ [v]), opened := padTo s.opened d ++ [v],
           lows := padTo s.lows d ++ [if first then v else min v (s.lows[d - 1]?.getD 0)], hm := { s.hm with w := { s.hm.w with mqPlace := s.store.mqPlaceAt s.opened s.hm.w.mqPlace d v } } }

/-- What is open behind an opening at the depth `d` that gives no name: the place is empty. -/
def putHole (d : Nat) : RM Unit := modify fun s => { s with store := s.store.withCtx (padTo s.store.ctx d ++ [0]) }

/-- **The variable of a binder of the type `T` at the depth `d`.** Below the depth 65,536 its number counts the earlier names of its type (the first of them is
made on the way); from there on it is the depth itself, as in con-leche. -/
def openH (d : Nat) (T : Handle) (first : Bool := true) : RM Handle := do
  if d < 65536 then
    let v₀ ← Red.mkE (.fvar nameBase T)
    let s ← get
    let v ← nameNode T v₀ (nameCount s.store s.opened d T)
    putName first d v
    pure v
  else if d < 2 ^ 29 then
    let v ← Red.mkE (.fvar d T)
    putHole d
    pure v
  else throw .exhausted

/-- **`body` under a binder of the type `T` at the depth `d`**: what is open above `d` is cut off (a strict run stops there), and stands again behind it. -/
def withOpen {α : Type} (d : Nat) (T : Handle) (body : Handle → RM α) (first : Bool := true) : RM α := do
  let s ← get
  if s.store.ctx.length ≤ d ∨ s.strict = false then
    let v ← openH d T first
    let r ← body v
    setCtx s.store.ctx
    pure r
  else throw .exhausted

end ConLecheX86.Model
