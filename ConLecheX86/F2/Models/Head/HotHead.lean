module

public import ConLecheX86.F2.Models.Head.Machine

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c

/-! ## What is read of a term -/

/-- The spine of `e`, at most `n` applications: the head, the arguments in front of `as`, and how many of the applications hold a variable, over `m`. An application holds one where a part of it
does, so these are the outermost ones. -/
def headSpine (st : Store) : Nat → Handle → List Handle → Nat → Option (Handle × List Handle × Nat)
  | 0, e, as, m =>
    match st.viewE? e with
    | some (.app _ _) => none
    | _ => some (e, as, m)
  | n + 1, e, as, m =>
    match st.viewE? e with
    | some (.app f a) => headSpine st n f (a :: as) (if st.hasFV e then m + 1 else m)
    | _ => some (e, as, m)

/-- The constant `h` is a definition, met by its name's link, no operation on numbers (`num` below 8), at as many levels as it has names. -/
def headDefn (fe : EnvV) (num : Handle → Nat) (st : Store) (h : Handle) : Bool :=
  match st.viewE? h with
  | some (.const n us) =>
    if 8 ≤ num n then false else
    match fe.base.findH st n with
    | some (.defnInfo cv _ _) => decide (st.lsLen? us = some cv.lps.length)
    | _ => false
  | _ => false

/-- **The next step's piece**: the head constant, the arguments of the longest piece that holds no variable, the arguments behind it. -/
def headPiece (fe : EnvV) (num : Handle → Nat) (st : Store) (E : Handle) : Option (Handle × List Handle × List Handle) :=
  match headSpine st 8 E [] 0 with
  | none => none
  | some (h, as, m) =>
    if as.length = 0 then none
    else if headDefn fe num st h then some (h, as.take (as.length - m), as.drop (as.length - m))
    else none

/-- At most `m` lambdas in front of `w` taken off: what stands under them, and how many they were. -/
def takeLams (st : Store) : Nat → Handle → Handle × Nat
  | 0, w => (w, 0)
  | m + 1, w =>
    match st.viewE? w with
    | some (.lam _ b) => ((takeLams st m b).1, (takeLams st m b).2 + 1)
    | _ => (w, 0)

/-! ## The steps -/

/-- The answer `W` of a step's question, a term of the range 0, takes of the arguments `bs` behind the piece as many as it has lambdas in front; the rest goes behind. -/
def headTakeH (W : Handle) (bs : List Handle) : RM Handle := do
  let r := takeLams (← get).store bs.length W
  let e ← instListRevH r.1 (bs.take r.2).toArray
  Red.mkAppRange e (bs.drop r.2).toArray 0 (bs.drop r.2).length

/-- At most `n` steps from `E`, the questions at the depth `D`. A step: the constant's value on the arguments `as`, asked; the answer on the arguments `bs`. A value or an answer with a loose
variable ends it before the step; at a term under way with one there is no form (`none`). -/
def headLoopH (fe : EnvV) (num : Handle → Nat) (k : KnotH) (D : Nat) : Nat → Handle → RM (Option Handle)
  | 0, E => do if (← lbrM E) ≠ 0 then pure none else pure (some E)
  | n + 1, E => do
    if (← lbrM E) ≠ 0 then pure none
    else
    match headPiece fe num (← get).store E with
    | none => pure (some E)
    | some (c, as, bs) => do
      let v ← constValH fe c
      if (← lbrM v) ≠ 0 then pure (some E)
      else do
        let C ← Red.mkAppRange v as.toArray 0 as.length
        let W ← k.whnfCore false D C
        if (← lbrM W) ≠ 0 then pure (some E)
        else do
          let E' ← headTakeH W bs
          headLoopH fe num k D n E'

/-- `fun (_ : t1) .. (_ : tn) => b`, made from the inside. -/
def headLamsH : List Handle → Handle → RM Handle
  | [], b => pure b
  | ty :: ts, b => do
    let b' ← headLamsH ts b
    mkLamH ty b'

/-- The lambdas over `c`, their types `ts` as they stand in `R`; `R` itself where the form has a loose variable or a free one. -/
def headFormOf (R : Handle) (ts : List Handle) (c : Handle) : RM Handle := do
  let Q ← headLamsH ts c
  let st := (← get).store
  if st.lbr Q = 0 ∧ st.hasFV Q = false then pure Q else pure R

/-- **The end**: the binders `vs` closed over the last term; `R` where there is none. -/
def headEndH (d : Nat) (R : Handle) (ts vs : List Handle) : Option Handle → RM Handle
  | none => pure R
  | some E => do
    let c ← closeH d vs E
    headFormOf R ts c

/-- **Under the open binders** `vs`: the body with them, the steps, the end. -/
def headBodyH (fe : EnvV) (num : Handle → Nat) (k : KnotH) (d : Nat) (R b : Handle) (ts vs : List Handle) : RM Handle := do
  let E₀ ← instListRevH b vs.toArray
  let o ← headLoopH fe num k (d + vs.length) 8 E₀
  headEndH d R ts vs o

def headOpenH (fe : EnvV) (num : Handle → Nat) (k : KnotH) (d : Nat) (R : Handle) : Nat → Handle → List Handle → List Handle → RM Handle
  | 0, b, ts, vs => headBodyH fe num k d R b ts vs
  | n + 1, b, ts, vs => do
    match (← get).store.viewE? b with
    | some (.lam ty body) => do
      let tyo ← instListRevH ty vs.toArray
      withOpen (d + vs.length) tyo (fun v => headOpenH fe num k d R n body (ts ++ [ty]) (vs ++ [v])) (first := vs.isEmpty)
    | _ => headBodyH fe num k d R b ts vs

/-- The head form of `P`, `nk` arguments waiting behind it, or 0. -/
def headFormH (fe : EnvV) (num : Handle → Nat) (k : KnotH) (d : Nat) (P : Handle) (nk : Nat) : RM Handle := do
  let R ← k.whnfCore false d P
  let st := (← get).store
  match st.viewE? R with
  | some (.lam _ _) => if st.lbr R = 0 ∧ st.hasFV R = false then headOpenH fe num k d R (min nk 4) R [] [] else pure 0
  | _ => pure 0

/-- The state with the word that says whether a head form is being made. -/
def headOnS (v : BitVec 64) (s : RState) : RState := { s with hm := { s.hm with w := { s.hm.w with headOn := v } } }

def headOnM (v : BitVec 64) : RM Unit := modify (headOnS v)

/-- **The head form** of `P` at the depth `d`, `nk` arguments waiting behind it, if it has one. No other is made below it (`headOnM`). -/
def wmHeadH (fe : EnvV) (num : Handle → Nat) (k : KnotH) (P : Handle) (d nk : Nat) : RM (Option Handle) := do
  headOnM 1
  let r ← headFormH fe num k d P nk
  headOnM 0
  pure (if r = 0 then none else some r)

end ConLecheX86.Link.Head
