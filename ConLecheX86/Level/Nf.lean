module

public import ConLecheX86.Level.Core

@[expose] public section

namespace ConLecheX86.Level.Nf
open ConLeche (Level Name)
open ConLeche.Level (eval leq)

/-! ## Pieces -/

structure Piece where
  g0 : BitVec 64
  g1 : BitVec 64
  g2 : BitVec 64
  g3 : BitVec 64
  x : Nat
  k : Nat
  deriving DecidableEq

/-- Parameter number `i` is in the piece's set. -/
def Piece.has (p : Piece) (i : Nat) : Bool :=
  if i < 64 then p.g0.getLsbD i else if i < 128 then p.g1.getLsbD (i - 64) else if i < 192 then p.g2.getLsbD (i - 128) else p.g3.getLsbD (i - 192)

/-- The set of `p` lies in the set of `q`. -/
def Piece.sub (p q : Piece) : Bool := (p.g0 &&& ~~~q.g0 == 0#64) && (p.g1 &&& ~~~q.g1 == 0#64) && (p.g2 &&& ~~~q.g2 == 0#64) && (p.g3 &&& ~~~q.g3 == 0#64)

/-- `p` is below `q`: at every assignment `p`'s value is at most `q`'s. Without a parameter against one with: `k - 1` of `p` in 32 bits, as the text asks it. -/
def Piece.below (p q : Piece) : Bool := q.sub p && (if p.x = q.x then decide (p.k ≤ q.k) else decide (p.x = 0) && decide ((p.k + 4294967295) % 4294967296 ≤ q.k))

/-- `p` with the set of `c` added. -/
def Piece.join (p c : Piece) : Piece := { p with g0 := p.g0 ||| c.g0, g1 := p.g1 ||| c.g1, g2 := p.g2 ||| c.g2, g3 := p.g3 ||| c.g3 }

/-- The set alone: a condition. -/
def Piece.cond (p : Piece) : Piece := { p with x := 0, k := 0 }

/-- One more, in 32 bits. -/
def Piece.up (p : Piece) : Piece := { p with k := (p.k + 1) % 4294967296 }

/-- The empty set with `k`. -/
def Piece.num (k : Nat) : Piece := ⟨0#64, 0#64, 0#64, 0#64, 0, k⟩

/-- Parameter number `i`: its own set, itself, 0. -/
def Piece.par (i : Nat) : Piece :=
  ⟨if i / 64 = 0 then 1#64 <<< (i % 64) else 0#64, if i / 64 = 1 then 1#64 <<< (i % 64) else 0#64, if i / 64 = 2 then 1#64 <<< (i % 64) else 0#64,
    if i / 64 = 3 then 1#64 <<< (i % 64) else 0#64, i + 1, 0⟩

/-- A piece's value; `ν i` is the value of parameter number `i`. -/
def Piece.val (ν : Nat → Nat) (p : Piece) : Nat := if (List.range 256).all fun i => !p.has i || decide (ν i ≠ 0) then p.k + (if p.x = 0 then 0 else ν (p.x - 1)) else 0

/-- A list's value. -/
def valL (ν : Nat → Nat) (L : List Piece) : Nat := L.foldr (fun p n => max (p.val ν) n) 0

/-! ## The lists' routines; `b` counts the comparisons left -/

/-- Is `e` below a piece of the list? -/
def insOne (e : Piece) : List Piece → Nat → Option (Bool × Nat)
  | [], b => some (false, b)
  | _ :: _, 0 => none
  | q :: L, b + 1 => if e.below q then some (true, b) else insOne e L b

/-- The pieces below `e` go, `e` comes last. -/
def insTwo (e : Piece) : List Piece → Nat → Option (List Piece × Nat)
  | [], b => some ([e], b)
  | _ :: _, 0 => none
  | o :: L, b + 1 => match insTwo e L b with
    | none => none
    | some (M, b') => some (if o.below e then M else o :: M, b')

/-- **`lvl_nf_ins`.** -/
def ins (L : List Piece) (e : Piece) (b : Nat) : Option (List Piece × Nat) :=
  match insOne e L b with
  | none => none
  | some (true, b') => some (L, b')
  | some (false, b') => insTwo e L b'

/-- **`lvl_nf_add`**: every piece of `src` with `c`'s set, into the list that begins at place `s`. A place for one more piece is asked before each one and at the end. -/
def addL (s : Nat) (c : Piece) : List Piece → List Piece → Nat → Option (List Piece × Nat)
  | acc, [], b => if s + acc.length < 5200 then some (acc, b) else none
  | acc, p :: src, b => if s + acc.length < 5200 then
      match ins acc (p.join c) b with
      | none => none
      | some (acc', b') => addL s c acc' src b'
    else none

/-- Is `p` below a piece of the list? -/
def belowOne (p : Piece) : List Piece → Nat → Option (Bool × Nat)
  | [], b => some (false, b)
  | _ :: _, 0 => none
  | q :: L, b + 1 => if p.below q then some (true, b) else belowOne p L b

/-- **`lvl_nf_below`**: is every piece of the first list below one of the second? -/
def belowL (B : List Piece) : List Piece → Nat → Option (Bool × Nat)
  | [], b => some (true, b)
  | p :: A, b => match belowOne p B b with
    | none => none
    | some (false, b') => some (false, b')
    | some (true, b') => belowL B A b'

/-! ## The levels' run -/

/-- The run's state: the pieces' pool (its length is the first free place), the kept lists, the parameters met, the lists that may still be kept, the comparisons left. -/
structure St where
  pool : List Piece
  memo : List (Level × Nat × Nat)
  par : List Name
  left : Nat
  b : Nat

/-- The pieces from place `f` up to `e`. -/
def St.slice (σ : St) (f e : Nat) : List Piece := (σ.pool.drop f).take (e - f)

/-- The kept list of a level. -/
def St.get (σ : St) (l : Level) : Option (Nat × Nat) := (σ.memo.find? fun q => q.1 == l).map (·.2)

def St.keep (σ : St) (l : Level) (r : Nat × Nat) : Option ((Nat × Nat) × St) :=
  match σ.left with
  | 0 => none
  | n + 1 => some (r, { σ with memo := (l, r) :: σ.memo, left := n })

def isMax : Level → Bool
  | .max _ _ => true
  | _ => false

/-- **`lvl_nf_side`**: of a max's two sides, the part beside the spine and the spine's next node: the right side if it is a max, else the left one if it is, else the right one. -/
def side (a c : Level) : Level × Level := if isMax c then (a, c) else if isMax a then (c, a) else (a, c)

theorem side_lt (a c : Level) : sizeOf (side a c).2 < sizeOf (Level.max a c) := by
  unfold side
  split
  · simp only [Level.max.sizeOf_spec]; omega
  · split <;> (simp only [Level.max.sizeOf_spec]; omega)

/-- **`lvl_nf_have`**: a list that stands already. -/
def St.have (σ : St) : Level → Option (List Piece)
  | .zero => some []
  | l => (σ.get l).map fun r => σ.slice r.1 r.2

def first (goD : Level → St → Option ((Nat × Nat) × St)) : Level → St → Option St
  | .max a c, σ => match goD (side a c).1 σ with
    | none => none
    | some (_, σ₁) => if isMax (side a c).2 then first goD (side a c).2 σ₁ else (goD (side a c).2 σ₁).map (·.2)
  | _, σ => some σ
termination_by l => sizeOf l
decreasing_by exact side_lt a c

def second (σ : St) : Level → List Piece → Nat → Option (List Piece × Nat)
  | .max a c, acc, b => match σ.have (side a c).1 with
    | none => none
    | some L => match addL σ.pool.length (Piece.num 0) acc L b with
      | none => none
      | some (acc', b') => if isMax (side a c).2 then second σ (side a c).2 acc' b' else
        match σ.have (side a c).2 with
        | none => none
        | some L' => addL σ.pool.length (Piece.num 0) acc' L' b'
  | _, acc, b => some (acc, b)
termination_by l => sizeOf l
decreasing_by exact side_lt a c

def conds (s : Nat) : List Piece → List Piece → Nat → Option (List Piece × Nat)
  | acc, [], b => if s + acc.length < 5200 then some (acc, b) else none
  | acc, p :: src, b => if s + acc.length < 5200 then
      match ins acc p.cond b with
      | none => none
      | some (acc', b') => conds s acc' src b'
    else none

def each (s : Nat) (A : List Piece) : List Piece → List Piece → Nat → Option (List Piece × Nat)
  | acc, [], b => some (acc, b)
  | acc, c :: C, b => match addL s c acc A b with
    | none => none
    | some (acc', b') => each s A acc' C b'

/-- **`lvl_nf_go`** with `d` levels of nesting left: the list of a level, as the places of its first piece and behind its last. -/
def go : Nat → Level → St → Option ((Nat × Nat) × St)
  | _, .zero, σ => some ((σ.pool.length, σ.pool.length), σ)
  | 0, l, σ => (σ.get l).map (·, σ)
  | d + 1, l, σ => match σ.get l with
    | some r => some (r, σ)
    | none => match l with
      | .zero => some ((σ.pool.length, σ.pool.length), σ)
      | .succ a => match go d a σ with
        | none => none
        | some (r, σ₁) =>
          let s := σ₁.pool.length
          let L := (σ₁.slice r.1 r.2).map Piece.up
          if s + L.length < 5200 then
            match ins L (Piece.num 1) σ₁.b with
            | none => none
            | some (M, b') => St.keep { σ₁ with pool := σ₁.pool ++ M, b := b' } l (s, s + M.length)
          else none
      | .param x =>
        let s := σ.pool.length
        if σ.par.length < 256 ∧ s < 5200 then
          St.keep { σ with pool := σ.pool ++ [Piece.par σ.par.length], par := σ.par ++ [x] } l (s, s + 1)
        else none
      | .max a c => match first (go d) (.max a c) σ with
        | none => none
        | some σ₁ => match second σ₁ (.max a c) [] σ₁.b with
          | none => none
          | some (M, b') => St.keep { σ₁ with pool := σ₁.pool ++ M, b := b' } l (σ₁.pool.length, σ₁.pool.length + M.length)
      | .imax a c => match go d c σ with
        | none => none
        | some (rc, σ₁) =>
          if rc.1 = rc.2 then St.keep σ₁ l rc
          else match go d a σ₁ with
            | none => none
            | some (ra, σ₂) =>
              if ra.1 = ra.2 ∨ ra.1 = rc.1 then St.keep σ₂ l rc
              else
                let A := σ₂.slice ra.1 ra.2
                let C := σ₂.slice rc.1 rc.2
                let s := σ₂.pool.length
                match conds s [] C σ₂.b with
                | none => none
                | some (D, b₁) =>
                  if s + D.length + C.length < 5200 then
                    match each (s + D.length) A C D b₁ with
                    | none => none
                    | some (M, b₂) => St.keep { σ₂ with pool := σ₂.pool ++ D ++ M, b := b₂ } l (s + D.length, s + D.length + M.length)
                  else none

/-- The state at the entry. -/
def St.init : St := ⟨[], [], [], 1000, 4194304⟩

/-- **`lvl_nf`**: 0 for no form, else 4, one more where every piece of `l`'s list is below one of `r`'s, two more for the converse. -/
def nfCode (l r : Level) : Nat :=
  match go 1000 l St.init with
  | none => 0
  | some (p, σ₁) => match go 1000 r σ₁ with
    | none => 0
    | some (q, σ₂) => match belowL (σ₂.slice q.1 q.2) (σ₂.slice p.1 p.2) σ₂.b with
      | none => 0
      | some (x, b) => match belowL (σ₂.slice p.1 p.2) (σ₂.slice q.1 q.2) b with
        | none => 0
        | some (y, _) => 4 + x.toNat + 2 * y.toNat

end ConLecheX86.Level.Nf
