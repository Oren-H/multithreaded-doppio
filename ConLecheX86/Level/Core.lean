-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLeche.Kernel.Level

@[expose] public section

namespace ConLecheX86.Level

open ConLeche (Level Name)
open ConLeche.Level (subst)

/-- `max` of two simplified levels, pulling out common `succ`s. -/
def combining : Level → Level → Level
  | .zero, r => r
  | l, .zero => l
  | .succ l, .succ r => .succ (combining l r)
  | l, r => .max l r

/-- A level of the same value with `max` and `imax` resolved where possible. -/
def simplify : Level → Level
  | .zero => .zero
  | .param n => .param n
  | .succ l => .succ (simplify l)
  | .max l r => combining (simplify l) (simplify r)
  | .imax l r =>
    let ls := simplify l
    let rs := simplify r
    if ls = .zero || ls = .succ .zero then rs
    else match rs with
      | .zero => .zero
      | .succ _ => combining ls rs
      | _ => .imax ls rs

mutual

/-- Decide `eval l ≤ eval r + diff` on the budget `fuel`. -/
def leqCore (fuel : Nat) (l r : Level) (diff : Int) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if l = .zero ∧ diff ≥ 0 then some true
    else if r = .zero ∧ diff < 0 then some false
    else rest fuel l r diff

/-- The cases after the two short cuts at `zero`. -/
def rest (fuel : Nat) (l r : Level) (diff : Int) : Option Bool :=
  match l, r with
  | .param a, .param x => some (a = x && diff ≥ 0)
  | .param _, .zero => some false
  | .zero, .param _ => some (diff ≥ 0)
  | .succ s, _ => leqCore fuel s r (diff - 1)
  | _, .succ s => leqCore fuel l s (diff + 1)
  | .max a b, _ => do
    if ← leqCore fuel a r diff then leqCore fuel b r diff else pure false
  | .param _, .max x y => do
    if ← leqCore fuel l x diff then pure true else leqCore fuel l y diff
  | .zero, .max x y => do
    if ← leqCore fuel l x diff then pure true else leqCore fuel l y diff
  | _, _ =>
    match l, r with
    | .imax a b, .imax x y =>
      if a = x && b = y && diff ≥ 0 then some true else imaxRules fuel l r diff
    | _, _ => imaxRules fuel l r diff

/-- The `imax` rules: split on a parameter in guard position, or distribute a nested `max` or `imax` on the right of
an `imax`. -/
def imaxRules (fuel : Nat) (l r : Level) (diff : Int) : Option Bool :=
  match l, r with
  | .imax _ (.param p), _ => byCases fuel p l r diff
  | _, .imax _ (.param p) => byCases fuel p l r diff
  | .imax a (.imax x y), _ => leqCore fuel (.max (.imax a y) (.imax x y)) r diff
  | .imax a (.max x y), _ => leqCore fuel (simplify (.max (.imax a x) (.imax a y))) r diff
  | _, .imax x (.imax j k) => leqCore fuel l (.max (.imax x k) (.imax j k)) diff
  | _, .imax x (.max j k) => leqCore fuel l (simplify (.max (.imax x j) (.imax x k))) diff
  | _, _ => none

/-- Split on the parameter `p` being zero or positive. -/
def byCases (fuel : Nat) (p : Name) (l r : Level) (diff : Int) : Option Bool := do
  let l0 := simplify (subst [p] [.zero] l)
  let r0 := simplify (subst [p] [.zero] r)
  if ← leqCore fuel l0 r0 diff then
    let ls := simplify (subst [p] [.succ (.param p)] l)
    let rs := simplify (subst [p] [.succ (.param p)] r)
    leqCore fuel ls rs diff
  else pure false

end

/-- The budget of one `leqCore`. -/
def defaultFuel : Nat := 1048576

/-- A parameter in guard position: with `m = true` the level is itself (part of) the right side of an `imax`, and any
parameter that is not under a `succ` counts; with `m = false` only those of an `imax` inside. The right side of an
`imax` is searched first. -/
def pivot (m : Bool) : Level → Option Name
  | .zero => none
  | .param n => if m then some n else none
  | .succ u => pivot false u
  | .max a b => (pivot m a).or (pivot m b)
  | .imax a b => (pivot true b).or (pivot m a)

/-- The budget of splits on one path. -/
def splitFuel : Nat := 10000

/-- Decide `eval l ≤ eval r`: `leqCore` first; where it says `some false` and a parameter guards an `imax` of `l` or
of `r`, both sides with that parameter `zero`, then both with it a successor. -/
def leqSplit : Nat → Level → Level → Option Bool
  | fuel, l, r =>
    match leqCore defaultFuel l r 0 with
    | none => none
    | some true => some true
    | some false =>
      match (pivot false l).or (pivot false r) with
      | none => some false
      | some p =>
        match fuel with
        | 0 => none
        | fuel + 1 =>
          match leqSplit fuel (simplify (subst [p] [.zero] l)) (simplify (subst [p] [.zero] r)) with
          | some true =>
            leqSplit fuel (simplify (subst [p] [.succ (.param p)] l)) (simplify (subst [p] [.succ (.param p)] r))
          | o => o

/-- Decide `l ≤ r` at every assignment; `none`: a budget ran out. -/
def searchLe (l r : Level) : Option Bool :=
  leqSplit splitFuel (simplify l) (simplify r)

/-- Decide `l = r` at every assignment; `none`: a budget ran out. -/
def searchEq (l r : Level) : Option Bool := do
  if l == r then pure true
  else if simplify l = simplify r then pure true
  else if ← searchLe l r then searchLe r l else pure false

end ConLecheX86.Level
