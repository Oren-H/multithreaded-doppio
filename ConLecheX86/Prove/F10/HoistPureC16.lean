-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F10.HoistSpecC16

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.HoistC16

/-! ## H1: the name index, FP, the op positions -/

def ixF (xs : Array DeclH) (p : Nat) (nm : List Handle) (n : Handle) : Option Nat :=
  match (List.range p).find? (fun i => (namesH xs[i]!).contains n) with
  | some i => some i
  | none => if nm.contains n then some p else none

/-- The index the model builds (`hoistTargetsH`'s `idx`). -/
abbrev idxH (xs : Array DeclH) : Std.HashMap Handle Nat := idxLoop xs.size (fun i => namesH xs[i]!)

def fpF (st : Store) (xs : Array DeclH) (p : Nat) (nm : List Handle) (g : Nat) : Option Nat :=
  (findN? st (opName g)).bind (ixF xs p nm)

/-- The op positions `< p`, increasing (con-leche's `isNatOpRecord`). -/
def opsF (st : Store) (xs : Array DeclH) (p : Nat) : List Nat :=
  (List.range p).filter (fun i => (isNatOpH st xs[i]!).isSome)

/-- The op number of position `i` (its index in `opNames`). -/
def opkF (st : Store) (xs : Array DeclH) (i : Nat) : Nat :=
  opNames.idxOf ((isNatOpH st xs[i]!).getD .anonymous)

/-- A cell `0` = none, `1 + v` = some `v` (FP, T, the IX value). -/
def enc : Option Nat → Nat
  | none => 0
  | some v => v + 1

/-! ## H2: the walk of a record (`usedH`) -/

/-- The roots `usedH` walks, in its order: AX the type; DEF THM OPQ the type, the value; QUOT none; IND per
member its type, then (a recursor) each rule's right-hand side. -/
def rootsH : DeclH → List Handle
  | .axiomDecl cv => [cv.type]
  | .defnDecl cv v _ | .thmDecl cv v | .opaqueDecl cv v => [cv.type, v]
  | .quotDecl .. => []
  | .indDecl block _ => block.flatMap fun ci => ci.cv.type :: (match ci with
      | .recInfo _ _ _ _ rules => rules.map (·.rhs)
      | _ => [])

def walkF (st : Store) (p : Std.HashSet Handle × Array Handle) (hs : List Handle) :
    Std.HashSet Handle × Array Handle :=
  hs.foldl (fun q h => usedGoH st q.1 q.2 h) p

/-! ## H2: the DFS of one op (the model's `while` loop of `targetLoop`) -/

/-- The pushes of one expansion of `k` during op `i`: the positions `m` (`some m` of the edge list) with
`m > i` and `m ≠ k`, in order (the model's `for om in edgeF k` loop). -/
def pushAll (i k : Nat) (stack : Array Nat) (es : Array (Option Nat)) : Array Nat :=
  es.foldl (fun s om => match om with
    | some m => if m > i && m != k then s.push m else s
    | none => s) stack

/-- **The DFS of op `i` as a relation**: from the targets `t` and the stack, the loop ends with the targets
`r`. One constructor per turn of the model's `while` loop: the stack empty; the top `k` already has a target
`≤ i` (skip); else `k` gets the target `i` and the pushes of its edges. -/
inductive DfsR (i : Nat) (edgeF : Nat → Array (Option Nat)) :
    Std.HashMap Nat Nat → Array Nat → Std.HashMap Nat Nat → Prop
  | nil (t : Std.HashMap Nat Nat) : DfsR i edgeF t #[] t
  | skip (t : Std.HashMap Nat Nat) (s : Array Nat) (r : Std.HashMap Nat Nat) (tk : Nat)
      (hs : 0 < s.size) (ht : t[s.back!]? = some tk) (hti : tk ≤ i) (h : DfsR i edgeF t s.pop r) :
      DfsR i edgeF t s r
  | step (t : Std.HashMap Nat Nat) (s : Array Nat) (r : Std.HashMap Nat Nat) (hs : 0 < s.size)
      (ht : ∀ tk, t[s.back!]? = some tk → i < tk)
      (h : DfsR i edgeF (t.insert s.back! i) (pushAll i s.back! s.pop (edgeF s.back!)) r) :
      DfsR i edgeF t s r

def dfsW (i : Nat) (edgeF : Nat → Array (Option Nat)) (target : Std.HashMap Nat Nat) (stack : Array Nat) :
    Std.HashMap Nat Nat := Id.run do
  let mut target := target
  let mut stack := stack
  while h : stack.size > 0 do
    let k := stack[stack.size - 1]
    stack := stack.pop
    match target[k]? with
    | some t => if t ≤ i then continue
    | none => pure ()
    target := target.insert k i
    for om in edgeF k do
      if let some m := om then
        if m > i && m != k then stack := stack.push m
  return target

/-- One dependency `g` of op `i` (the model's `for g in natOpDeps c` body). -/
def depStep (i : Nat) (gndF : Name → Option Nat) (edgeF : Nat → Array (Option Nat))
    (target : Std.HashMap Nat Nat) (g : Name) : Std.HashMap Nat Nat :=
  match gndF g with
  | some j => if j > i then dfsW i edgeF target #[j] else target
  | none => target

/-- One position `i` (the model's `for i in [0:N]` body). -/
def opStep (opF : Nat → Option Name) (gndF : Name → Option Nat) (edgeF : Nat → Array (Option Nat))
    (target : Std.HashMap Nat Nat) (i : Nat) : Std.HashMap Nat Nat :=
  match opF i with
  | some c => (natOpDeps c).foldl (depStep i gndF edgeF) target
  | none => target

/-- The model's three functions of `hoistTargetsH st xs`. -/
abbrev opFH (st : Store) (xs : Array DeclH) : Nat → Option Name := fun i => isNatOpH st xs[i]!
abbrev gndFH (st : Store) (xs : Array DeclH) : Name → Option Nat := fun g => (findN? st g).bind ((idxH xs)[·]?)
abbrev edgeFH (st : Store) (xs : Array DeclH) : Nat → Array (Option Nat) :=
  fun k => (usedH st xs[k]!).map ((idxH xs)[·]?)

/-- The rest of op `i`'s dependencies from the `gi`-th on. -/
def restDeps (st : Store) (xs : Array DeclH) (i : Nat) (c : Name) (gi : Nat) (t : Std.HashMap Nat Nat) :
    Std.HashMap Nat Nat :=
  ((natOpDeps c).drop gi).foldl (depStep i (gndFH st xs) (edgeFH st xs)) t

/-- The rest of the op positions from the `o`-th on. -/
def restOps (st : Store) (xs : Array DeclH) (o : Nat) (t : Std.HashMap Nat Nat) : Std.HashMap Nat Nat :=
  ((opsF st xs xs.size).drop o).foldl (opStep (opFH st xs) (gndFH st xs) (edgeFH st xs)) t

/-! ## H3: the merge -/

/-- The block of position `p` in the merged order: the positions `q > p` whose target is `p`, increasing, then
`p` itself if it has no target. -/
def mergeAt (n : Nat) (target : Std.HashMap Nat Nat) (p : Nat) : List Nat :=
  (List.range' (p + 1) (n - (p + 1))).filter (fun q => target[q]? == some p) ++
    (if target[p]? = none then [p] else [])

/-- The machine's merged order of positions `0 .. n - 1`. -/
def mergeList (n : Nat) (target : Std.HashMap Nat Nat) : List Nat :=
  (List.range n).flatMap (mergeAt n target)

end ConLecheX86.Prove.F10.HoistC16
