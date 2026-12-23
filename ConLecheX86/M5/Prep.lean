-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M1.Store
public import ConLecheX86.M4a.Env
public import ConLecheX86.M4a.Exit
public import ConLeche.Frontend.Prepare

@[expose] public section

namespace ConLecheX86.Model.Prep

open ConLeche ConLeche.Frontend ConLecheX86.Model

/-! ## Names a record declares, on handles -/

/-- con-leche's `Declaration.names` on handles: the NAME handles a record declares. -/
def namesH : DeclH → List Handle
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. => [cv.name]
  | .quotDecl _ cv => [cv.name]
  | .indDecl block _ => block.map (·.cv.name)

/-- con-leche's `declares` on handles. -/
def declaresH (n : Handle) (d : DeclH) : Bool := (namesH d).contains n

def keyH (p : DeclH) : Option Handle := (namesH p).head?

/-- The keys of the prelude records, in prelude order; a record without a name gives up. -/
def keysH (pre : List DeclH) : Except Exit (List Handle) :=
  pre.mapM fun p => match keyH p with
    | some k => .ok k
    | none => .error .exhausted

/-! ## The picks and the front -/

/-- `PICK[k]` for each key: the smallest input index whose record declares it. -/
def picksH (keys : List Handle) (ds : List DeclH) : List (Option Nat) :=
  keys.map fun k => ds.findIdx? (declaresH k)

/-- A pick collision: one input index picked for two slots. -/
def collides (ps : List (Option Nat)) : Bool := !decide (ps.filterMap id).Nodup

/-- The front: slot by slot, the picked input record, else the prelude record. -/
def frontList {α : Type} (ds : List α) : List α → List (Option Nat) → List α
  | p :: pre, o :: ps => ((o.bind (ds[·]?)).getD p) :: frontList ds pre ps
  | _, _ => []

/-- The input records in order, those whose index (counted from `n`) is in `S` left out. -/
def dropIdx {α : Type} (S : List Nat) : List α → Nat → List α
  | [], _ => []
  | d :: ds, n => if S.contains n then dropIdx S ds (n + 1) else d :: dropIdx S ds (n + 1)

/-! ## The used constants of a record, on handles (con-leche's `usedConstsGo`, `usedConsts`) -/

set_option linter.unusedVariables false in
/-- con-leche's `usedConstsGo` on handles: the NAME handles of the `const` nodes and of the `proj`
structure names under an expression handle, each node visited once (a seen set of handles: by L-HC a
handle is seen iff its decoded term is). A child that is not smaller than its parent stops the walk
there (never on a decoding handle). -/
def usedGoH (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle) (h : Handle) :
    Std.HashSet Handle × Array Handle :=
  if seen.contains h then (seen, acc) else
  let seen := seen.insert h
  match st.viewE? h with
  | some (.const n _) => (seen, acc.push n)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      let (seen, acc) := usedGoH st seen acc f
      usedGoH st seen acc a
    else (seen, acc) else (seen, acc)
  | some (.lam ty b) =>
    if hty : ty < h then if hb : b < h then
      let (seen, acc) := usedGoH st seen acc ty
      usedGoH st seen acc b
    else (seen, acc) else (seen, acc)
  | some (.forallE ty b) =>
    if hty : ty < h then if hb : b < h then
      let (seen, acc) := usedGoH st seen acc ty
      usedGoH st seen acc b
    else (seen, acc) else (seen, acc)
  | some (.letE ty v b) =>
    if hty : ty < h then if hv : v < h then if hb : b < h then
      let (seen, acc) := usedGoH st seen acc ty
      let (seen, acc) := usedGoH st seen acc v
      usedGoH st seen acc b
    else (seen, acc) else (seen, acc) else (seen, acc)
  | some (.proj sn _ x) =>
    if hx : x < h then usedGoH st seen (acc.push sn) x else (seen, acc)
  | some (.fvar _ ty) =>
    if hty : ty < h then usedGoH st seen acc ty else (seen, acc)
  | _ => (seen, acc)
termination_by h

/-- con-leche's `Declaration.usedConsts` on handles. -/
def usedH (st : Store) : DeclH → Array Handle
  | .axiomDecl cv => (usedGoH st {} #[] cv.type).2
  | .defnDecl cv v _ | .thmDecl cv v | .opaqueDecl cv v =>
    let (seen, acc) := usedGoH st {} #[] cv.type
    (usedGoH st seen acc v).2
  | .indDecl block _ =>
    (block.foldl (init := (({} : Std.HashSet Handle), (#[] : Array Handle)))
      fun (seen, acc) ci =>
        let (seen, acc) := usedGoH st seen acc ci.cv.type
        match ci with
        | .recInfo _ _ _ _ rules =>
          rules.foldl (fun (seen, acc) r => usedGoH st seen acc r.rhs) (seen, acc)
        | _ => (seen, acc)).2
  | .quotDecl .. => #[]

/-! ## The pinned `Nat` operations and the store's name lookup -/

def isNatOpH (st : Store) : DeclH → Option Name
  | .defnDecl cv .. =>
    match st.decodeN cv.name with
    | some n => if natDivModNames.contains n || natOpNames.contains n then some n else none
    | none => none
  | _ => none

/-- The handle of a name in the store, if the store holds it (a FIND, never an add: the intern
index read along the name's spine). On the machine: the well-known name handles `bi_init` interned. -/
def findN? (st : Store) : Name → Option Handle
  | .anonymous => st.index[Node.n .anonymous]?
  | .str p s =>
    match findN? st p with
    | some hp =>
      match st.index[Node.s s]? with
      | some hs => st.index[Node.n (.str hp hs)]?
      | none => none
    | none => none
  | .num p k =>
    match findN? st p with
    | some hp => st.index[Node.n (.num hp k)]?
    | none => none

/-! ## The hoist: con-leche's `hoistTargets`, its two loops apart -/

def idxLoop {κ : Type} [BEq κ] [Hashable κ] (N : Nat) (namesF : Nat → List κ) :
    Std.HashMap κ Nat := Id.run do
  let mut idx : Std.HashMap κ Nat := {}
  for i in [0:N] do
    for n in namesF i do
      if !idx.contains n then idx := idx.insert n i
  return idx

def targetLoop (N : Nat) (opF : Nat → Option Name) (gndF : Name → Option Nat)
    (edgeF : Nat → Array (Option Nat)) : Std.HashMap Nat Nat := Id.run do
  let mut target : Std.HashMap Nat Nat := {}
  for i in [0:N] do
    let some c := opF i | continue
    for g in natOpDeps c do
      let some j := gndF g | continue
      unless j > i do continue
      let mut stack : Array Nat := #[j]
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

/-- con-leche's `hoistTargets` on handles. -/
def hoistTargetsH (st : Store) (xs : Array DeclH) : Std.HashMap Nat Nat :=
  let idx := idxLoop xs.size (fun i => namesH xs[i]!)
  targetLoop xs.size (fun i => isNatOpH st xs[i]!) (fun g => (findN? st g).bind (idx[·]?))
    (fun k => (usedH st xs[k]!).map (idx[·]?))

def orderOf (n : Nat) (target : Std.HashMap Nat Nat) : List Nat :=
  let key : Nat → Nat × Nat × Nat := fun k =>
    match target[k]? with
    | some t => (t, 0, k)
    | none => (k, 1, k)
  let lt : Nat → Nat → Bool := fun a b =>
    let (ta, sa, ka) := key a
    let (tb, sb, kb) := key b
    ta < tb || (ta == tb && (sa < sb || (sa == sb && ka < kb)))
  (List.range n).mergeSort (fun a b => !lt b a)

def applyHoistH (xs : Array DeclH) (target : Std.HashMap Nat Nat) : Array DeclH :=
  ((orderOf xs.size target).map (xs[·]!)).toArray

def hoistH (st : Store) (xs : Array DeclH) : Array DeclH :=
  let target := hoistTargetsH st xs
  if target.isEmpty then xs else applyHoistH xs target

/-! ## The preparation -/

/-- **con-leche's `preparePrelude` on handles**: the picks, the front, the input without the picked
records, the ground hoist. Gives up on a pick collision (`.decline`) and on a nameless prelude record
(`.exhausted`). -/
def prepH (st : Store) (pre ds : Array DeclH) : Except Exit (Array DeclH) := do
  let keys ← keysH pre.toList
  let ps := picksH keys ds.toList
  if collides ps then throw .decline
  let front := frontList ds.toList pre.toList ps
  let rest := dropIdx (ps.filterMap id) ds.toList 0
  pure (hoistH st (front ++ rest).toArray)

end ConLecheX86.Model.Prep
