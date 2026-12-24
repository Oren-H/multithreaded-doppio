module

public import ConLecheX86.Level.Core

@[expose] public section

namespace ConLecheX86.Level.Flat

open ConLeche (Level Name)

/-- The largest offset of `L` is at most that of `R`. -/
def ConstLe (L R : List (Option Name × Nat)) : Prop := ∀ p ∈ L, ∃ q ∈ R, p.2 ≤ q.2

/-- The parameter `x` stands in `L` with an offset of `k` or more. -/
def Has (L : List (Option Name × Nat)) (x : Name) (k : Nat) : Prop := ∃ s, (some x, s) ∈ L ∧ k ≤ s

/-- Every set of `L` lies in the set of `R`. -/
def ParamLe (L R : List (Option Name × Nat)) : Prop := ∀ x k, Has L x k → Has R x k

/-- `ConstLe` as a test. -/
def constLe (L R : List (Option Name × Nat)) : Bool := L.all fun p => R.any fun q => decide (p.2 ≤ q.2)

/-- `ParamLe` as a test. -/
def paramLe (L R : List (Option Name × Nat)) : Bool :=
  L.all fun p => match p.1 with
    | none => true
    | some x => R.any fun q => decide (q.1 = some x) && decide (p.2 ≤ q.2)

/-- **The walk.** `S`: its stack (levels with their offsets), then the steps left, the leaves noted `N`, the parameters met `P` (both sides'). It ends with the leaves and the parameters, or
stops: at an imax, at a parameter with an offset above 7, at the 64th parameter, at a max or a succ where no step is left. -/
def walk : List (Level × Nat) → Nat → List (Option Name × Nat) → List Name → Option (List (Option Name × Nat) × List Name)
  | [], _, N, P => some (N, P)
  | (.zero, s) :: S, n, N, P => walk S n ((none, s) :: N) P
  | (.param x, s) :: S, n, N, P =>
    if 7 < s then none
    else if x ∈ P then walk S n ((some x, s) :: N) P
    else if 63 ≤ P.length then none
    else walk S n ((some x, s) :: N) (x :: P)
  | (.succ a, s) :: S, n + 1, N, P => walk ((a, s + 1) :: S) n N P
  | (.max a b, s) :: S, n + 1, N, P => walk ((a, s) :: (b, s) :: S) n N P
  | (.succ _, _) :: _, 0, _, _ => none
  | (.max _ _, _) :: _, 0, _, _ => none
  | (.imax _ _, _) :: _, _, _, _ => none
termination_by S n => (n, S.length)

/-- **The answer**: `0` where a walk stops, else `4`, one more where `l <= r`, two more where `r <= l`. The second walk goes on with the parameters of the first. -/
def flatCode (l r : Level) : Nat :=
  match walk [(l, 0)] 600 [] [] with
  | none => 0
  | some (L, P) => match walk [(r, 0)] 600 [] P with
    | none => 0
    | some (R, _) => 4 + (constLe L R && paramLe L R).toNat + 2 * (constLe R L && paramLe R L).toNat

end ConLecheX86.Level.Flat
