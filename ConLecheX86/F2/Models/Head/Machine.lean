module

public import ConLecheX86.M3c.Whnf
public import ConLecheX86.M3a.WhnfCore
public import ConLecheX86.Hand.Model.ProjLazy
public import ConLecheX86.F2.Models.Head.Area
public import ConLecheX86.F2.Models.Head.Order
public import ConLecheX86.F2.Models.AliasM3

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Hand.Model.ProjLazy ConLecheX86.Model.WhnfCoreH

/-- The answer of the iota step on the major alone: no reduct whatever the other arguments are; the whole rule decides; or the rule's body, the major as a
constructor's application, and the number of its fields. -/
inductive IotaAns where
  | no
  | ask
  | fire (body major : Handle) (nf : Nat)

/-- **The functions the machine calls** beside the knot's. -/
structure WmFns where
  /-- `wm_force`: the handle of the slot `i`, built if it is a record and written back. -/
  force : Area → Nat → RM (Handle × Area)
  /-- `wm_inst`: the term with the values under the top `e` put in. -/
  inst : Area → Handle → Nat → RM (Handle × Area)
  lv : Handle → Handle → RM Handle
  /-- `wm_iota`: recursor `c`, its levels `us`, its record, the major, built. -/
  iota : Nat → Handle → Handle → CInfoH → Handle → RM IotaAns
  /-- `iota_rec`: the same on all the arguments up to the major. -/
  iotaRec : Nat → Handle → Handle → CInfoH → List Handle → RM (Option Handle)
  /-- `kr_x_seen_by`. -/
  seenBy : Handle → Nat → RM Nat
  askRaw : Handle → RM Bool
  /-- The room of the explicit stack: an area is taken (`true`), or there is none; the area is given back. -/
  enter : RM Bool
  leave : RM Unit
  /-- The number of a name: 0 to 7 no operation, 8 to 24 an operation's, above 24 another name that a rule asks for. -/
  num : Handle → Nat

/-- What a run is given. -/
structure WmP where
  fe : EnvV
  eager : Bool
  k : KnotH
  C : WmFns
  /-- the bound of the free variables -/
  d : Nat
  want : Bool := false
  sn : Handle := 0
  i : Nat := 0
  /-- only a definition above this rank is unfolded without a unit left (mode 1); `2 ^ 64 - 1`: none -/
  rank : Nat := 0

/-- **The machine's state.** -/
structure MS where
  A : Area
  t : Handle
  L : Handle := 0
  /-- the top of the head's environment: the variable `j` has the slot `e - 1 - j` -/
  e : Nat
  /-- the first argument, the end of the arguments -/
  a : Nat
  sb : Nat
  /-- the steps left (`48(%rbp)`), the unfoldings left (`112(%rbp)`) -/
  c : Nat
  u : Nat
  /-- `104(%rbp)`: 0 no frame; 1 `whnf_core`'s mode; else the last frame's place -/
  mode : Nat
  /-- the units left for the rounds: a round takes 32,768, an old round 1 (a bound of the number of rounds; `S_FUEL` is never above it) -/
  n : Nat := whnfLoopFuel

inductive Lab where
  | round | disp | ldisp | clink | lim | recr | ctor | pk
  | halt | stopT | hand | handT | old | again | frStop | frHand
  | ret (f : Bool)
  deriving DecidableEq

/-- `halt` under the label's name: the head is built and given its arguments. -/
@[match_pattern] abbrev Lab.stop : Lab := .halt

abbrev Next := Lab × MS

/-! ## Reads -/

/-- The stored range of a term; it has level names. -/
@[inline] def lbrM (h : Handle) : RM Nat := do pure ((← get).store.lbr h)
@[inline] def hasLPM (h : Handle) : RM Bool := do pure ((← get).store.hasLP h)

/-- The record of a name by its LINK: only a constant of the table has one, none of an overlay. -/
@[inline] def linkC (fe : EnvV) (n : Handle) : RM (Option CInfoH) := do pure (fe.base.findH (← get).store n)

/-- The projection table by the structure's link. -/
@[inline] def linkT (fe : EnvV) (n : Handle) : RM (Option ProjTableH) := do pure (fe.base.findTableH (← get).store n)

/-- The value kept at a constant's node. -/
@[inline] def keptVal (c : Handle) : RM (Option Handle) := probeConstVal c

/-- The rank of a definition as the lazy loop compares it, a word. -/
def rankOf : ReducibilityHint → Nat
  | .opaque => 1
  | .regular h => (2 ^ 32 + h) % 2 ^ 64
  | .abbrev => 2 * 2 ^ 32

/-! ## Writes of more than one slot -/

namespace Area

/-- `n` slots, both words, downwards: `i - 1, i - 2, ..` from `j - 1, j - 2, ..`. -/
def copyDown (A : Area) (i j : Nat) : Nat → Area
  | 0 => A
  | n + 1 => (A.copy (i - 1) (j - 1)).copyDown (i - 1) (j - 1) n

/-- `n` slots, both words, upwards: `i, i + 1, ..` from `j, j + 1, ..`. -/
def copyUp (A : Area) (i j : Nat) : Nat → Area
  | 0 => A
  | n + 1 => (A.copy i j).copyUp (i + 1) (j + 1) n

def setRec (A : Area) (i o : Nat) : Area := (A.setH i 0).setP i o

/-- **A frame's record** at the next place: the frame before, the projection, its first argument's slot, its end of the arguments. -/
def newFrame (A : Area) (mode : Nat) (K : Handle) (a sb : Nat) : Area :=
  { (((A.setR A.nx 0 mode).setR A.nx 1 K).setR A.nx 2 (off a)).setR A.nx 3 (off sb) with nx := A.nx + 16 }

/-- A frame's words. -/
def fMode (A : Area) (o : Nat) : Nat := A.r o 0
def fK (A : Area) (o : Nat) : Handle := A.r o 1
def fA (A : Area) (o : Nat) : Nat := ix (A.r o 2)
def fSB (A : Area) (o : Nat) : Nat := ix (A.r o 3)

/-- The area with no word written. -/
def zero : Area := ⟨List.replicate 2048 0, List.replicate 4140 0, recLo⟩

end Area

section Steps

variable (P : WmP)

/-! ## R2: an application; R14: the same with levels to come -/

def rApp (s : MS) (f x : Handle) : RM Next := do
  if s.a = 0 then pure (.hand, s) else
  let b := s.a - 1
  if (← lbrM x) = 0 then pure (.disp, { s with A := s.A.setH b x, a := b, t := f })
  else match ← Red.view x with
  | .bvar j => pure (.disp, { s with A := s.A.copy b (s.e - 1 - j), a := b, t := f })
  | _ =>
    if s.A.room then pure (.disp, { s with A := (s.A.newRec x s.e 0).setRec b s.A.nx, a := b, t := f })
    else do
      let (v, A) ← P.C.inst s.A x s.e
      pure (.disp, { s with A := A.setH b v, a := b, t := f })

/-- The levels go into the head, which goes on without them. -/
def rLconv (s : MS) : RM Next := do
  let v ← P.C.lv s.t s.L
  pure (.disp, { s with t := v })

def rLapp (s : MS) (f x : Handle) : RM Next := do
  if s.a = 0 then rLconv P s else
  let b := s.a - 1
  let wait (L : Handle) : RM Next :=
    if s.A.room then pure (.ldisp, { s with A := (s.A.newRec x s.e L).setRec b s.A.nx, a := b, t := f }) else rLconv P s
  if ← hasLPM x then wait s.L
  else if (← lbrM x) = 0 then pure (.ldisp, { s with A := s.A.setH b x, a := b, t := f })
  else match ← Red.view x with
  | .bvar j => pure (.ldisp, { s with A := s.A.copy b (s.e - 1 - j), a := b, t := f })
  | _ => wait 0

/-! ## R3: a variable -/

def rBvar (s : MS) (j : Nat) : RM Next := do
  let i := s.e - 1 - j
  if s.A.h i ≠ 0 then pure (.disp, { s with t := s.A.h i }) else
  let o := s.A.p i
  if s.A.rh o ≠ 0 then pure (.disp, { s with t := s.A.rh o })
  else if s.A.rl o = 0 then pure (.disp, { s with t := s.A.rt o, e := Area.ix (s.A.rtop o) })
  else pure (.ldisp, { s with t := s.A.rt o, L := s.A.rl o, e := Area.ix (s.A.rtop o) })

/-! ## R4: a constant whose value is kept, a number's operation -/

/-- The operation `c` on the arguments `a`, `b`, without the application (`reduce_nat2`): the binary arm of `reduceNatH`, its literal made as in the site
form `reduceNatHMk`. -/
def natTwoH (k : KnotH) (fe : EnvV) (depth : Nat) (c a b : Handle) : RM (Option Handle) := do
  match ← viewE c with
  | .const c us =>
    if !(← levelsNilQH us) then pure none else
    match natBinOpOfH? fe c with
    | some op => do
      let w₁ ← k.whnf depth a
      match ← rawNatLitH? fe w₁ with
      | some n₁ => do
        let w₂ ← k.whnf depth b
        match ← rawNatLitH? fe w₂ with
        | some n₂ => do
          let maxNatSize ← maxNatSizeH
          match natOpRefusal maxNatSize op n₁ n₂ with
          | some err => failE err
          | none =>
            match natBinOpValue op n₁ n₂ with
            | .inl x =>
              if natResultRefused maxNatSize op (.lit (.natVal x)) then
                failE natNumeralTooBig
              let r ← (if natModZero op n₂ then mkNatLitH x else mkNatLitHMk x)
              pure (some r)
            | .inr t =>
              let r ← mkConstWk fe (if t then .boolTrueName else .boolFalseName) (← lsNil)
              pure (some r)
        | none => pure none
      | none => pure none
    | none => pure none
  | _ => pure none

/-- The value kept at the constant's node, one unfolding paid. -/
def rCval (s : MS) (n : Handle) : RM Next := do
  match ← keptVal s.t with
  | none => pure (.clink, s)
  | some v =>
    if (← linkC P.fe n).isNone then pure (.hand, s)
    else if (← lbrM v) ≠ 0 then pure (.hand, s)
    else if s.u = 0 then pure (.lim, s)
    else pure (.disp, { s with t := v, u := s.u - 1 })

/-- An operation on numbers with its two arguments. -/
def rNat (s : MS) (q : Nat) : RM Next := do
  if s.sb - s.a > 2 then pure (.clink, s)
  else if s.sb - s.a < 2 then pure (.hand, s)
  else if q > 22 then pure (.hand, s)
  else if s.mode ≠ 0 then pure (.hand, s)
  else do
    let (x, A) ← P.C.force s.A s.a
    let (y, A) ← P.C.force A (s.a + 1)
    match ← natTwoH P.k P.fe P.d s.t x y with
    | none => pure (.clink, { s with A := A })
    | some v =>
      if ← isLitH v then pure (.ret false, { s with A := A, t := v })
      else pure (.again, { s with A := A, t := v })

def rConst (s : MS) (n : Handle) : RM Next := do
  let q := P.C.num n
  if q ≤ 8 then rCval P s n
  else if q > 24 then pure (.clink, s)
  else rNat P s q

/-! ## R5, R6: a constant by its link -/

/-- The value `v` at the levels: the next head. -/
def rDefnV (s : MS) (v : Handle) : RM Next := do
  if (← lbrM v) ≠ 0 then pure (.hand, s) else pure (.disp, { s with t := v })

def rDefnX (s : MS) (x : Handle) : RM Next := do
  let copy : RM Next := do
    let v ← constValH P.fe s.t
    rDefnV s v
  if (← hasLPM x) ∧ (← lbrM x) = 0 then do
    if ← P.C.askRaw s.t then pure (.ldisp, { s with t := x, L := s.t }) else copy
  else copy

def rDefn (s : MS) (us : Handle) (cv : CValH) (x : Handle) : RM Next := do
  if (← Red.lsLen us) ≠ cv.lps.length then pure (.stop, s)
  else if s.u = 0 then pure (.lim, s)
  else
    let s := { s with u := s.u - 1 }
    match ← keptVal s.t with
    | some v => rDefnV s v
    | none => rDefnX P s x

/-- No unfolding left. In `whnf_core`'s mode the definitions above the rank `rank`, applied, are unfolded, a step each. -/
def rLim (s : MS) : RM Next := do
  match ← Red.view s.t with
  | .const n us =>
    if s.mode ≠ 1 then pure (.hand, s)
    else if s.a = s.sb then pure (.stop, s)
    else if 8 ≤ P.C.num n then pure (.stop, s)
    else match ← linkC P.fe n with
    | some (.defnInfo cv x hint) =>
      if rankOf hint ≤ P.rank then pure (.stop, s)
      else if (← Red.lsLen us) ≠ cv.lps.length then pure (.stop, s)
      else if s.c = 0 then pure (.hand, s)
      else
        let s := { s with c := s.c - 1 }
        match ← keptVal s.t with
        | some v => rDefnV s v
        | none => rDefnX P s x
    | _ => pure (.hand, s)
  | _ => throw .exhausted

/-! ## R7: a recursor -/

/-- The fields: `n` slots downwards from `i - 1`, from the constructor's application `m`, its last argument first. -/
def putFields (A : Area) (i : Nat) (m : Handle) : Nat → RM Area
  | 0 => pure A
  | n + 1 => do
    match ← Red.view m with
    | .app f x => putFields (A.setH (i - 1) x) (i - 1) f n
    | _ => throw .exhausted

/-- The slots `i, i + 1, .. ` built, `n` of them; their handles. -/
def forceAll (A : Area) (i : Nat) : Nat → RM (List Handle × Area)
  | 0 => pure ([], A)
  | n + 1 => do
    let (x, A) ← P.C.force A i
    let (xs, A) ← forceAll A (i + 1) n
    pure (x :: xs, A)

/-- A closed term is the next head; anything else is handed over with its arguments. -/
def rEnter (s : MS) : RM Next := do
  if (← lbrM s.t) = 0 then pure (.disp, s) else pure (.handT, s)

/-- The rule's body `body` over its environment: the first `p` arguments and the constructor's `nf` fields; the arguments behind the major stay. -/
def rFire (s : MS) (m p : Nat) (body major : Handle) (nf : Nat) : RM Next := do
  let q := p + nf
  let rest := s.sb - (s.a + m)
  if q < (← lbrM body) ∨ min s.sb (s.a + q) < q + rest ∨ s.c = 0 then pure (.hand, s)
  else do
    let b := min (s.sb - q) s.a
    let A := s.A.copyDown b s.sb rest
    let A := if b = s.a then A else A.copyUp b s.a p
    let A ← putFields A (b + q) major nf
    pure (.disp, { s with A := A, t := body, e := b + q, a := b - rest, sb := b, c := s.c - 1 })

/-- The whole rule on its built arguments. -/
def rRecOld (s : MS) (c us : Handle) (ci : CInfoH) (m : Nat) : RM Next := do
  let (args, A) ← forceAll P s.A s.a m
  match ← P.C.iotaRec P.d c us ci args with
  | none => pure (.stop, { s with A := A, e := s.a + m })
  | some r =>
    let s' := { s with A := A, t := r, e := s.a + m, a := s.a + m, c := s.c - 1 }
    if s.c = 0 then pure (.handT, s') else rEnter s'

/-- **R7: a recursor.** -/
def rRec (s : MS) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) : RM Next := do
  if (← Red.lsLen us) ≠ cv.lps.length then pure (.stop, s)
  else if s.sb - s.a < mI + 1 then pure (.stop, s)
  else do
    let ci : CInfoH := .recInfo cv mI rP isK rules
    let (x, A) ← P.C.force s.A (s.a + mI)
    let s := { s with A := A }
    match ← P.C.iota P.d c us ci x with
    | .no => pure (.stop, s)
    | .ask => rRecOld P s c us ci (mI + 1)
    | .fire body major nf =>
      if (← lbrM major) ≠ 0 then rRecOld P s c us ci (mI + 1)
      else rFire s (mI + 1) (min rP (mI + 1)) body major nf

/-- **R5: the constant's record chooses.** -/
def rClink (s : MS) : RM Next := do
  match ← Red.view s.t with
  | .const n us =>
    match ← linkC P.fe n with
    | none => pure (.hand, s)
    | some (.defnInfo cv x _) => rDefn P s us cv x
    | some (.recInfo ..) => pure (.recr, s)
    | some (.ctorInfo ..) =>
      if wkIs P.fe n .natSuccName then
        if s.sb - s.a = 1 then pure (.hand, s) else pure (.stop, s)
      else if 1 < s.mode ∨ P.want then pure (.ctor, s)
      else pure (.stop, s)
    | some _ => pure (.stop, s)
  | _ => throw .exhausted

def rRecr (s : MS) : RM Next := do
  match ← Red.view s.t with
  | .const n us =>
    match ← linkC P.fe n with
    | some (.recInfo cv mI rP isK rules) => rRec P s n us cv mI rP isK rules
    | _ => throw .exhausted
  | _ => throw .exhausted

/-! ## R8: lambdas; R9: a let; R14: the same with levels to come -/

/-- The bodies under at most `n` lambdas, a slot of the environment each. -/
def peelTo : Nat → Handle → Nat → RM (Handle × Nat)
  | 0, t, e => pure (t, e)
  | n + 1, t, e => do
    match ← Red.view t with
    | .lam _ b => peelTo n b (e + 1)
    | _ => pure (t, e)

def lamStep (next : Lab) (s : MS) (no full : MS → RM Next) : RM Next := do
  let n ← lbrM s.t
  if n ≠ 0 ∧ s.a < n then no s else
  let A := s.A.copyDown s.a s.e n
  let b := s.a - n
  let (t, e) ← peelTo (s.sb - s.a) s.t s.a
  if e = s.sb then pure (next, { s with A := A, t := t, e := e, a := b, sb := b })
  else if b < s.sb - e then full { s with A := A, t := t, e := e, a := e }
  else pure (next, { s with A := A.copyDown b s.sb (s.sb - e), t := t, e := e, a := b - (s.sb - e), sb := b })

def rLam (s : MS) : RM Next := do
  if s.a = s.sb then pure (.stop, s)
  else if s.c = 0 then pure (.hand, s)
  else lamStep .disp { s with c := s.c - 1 } (fun s => pure (.hand, s)) (fun s => pure (.hand, s))

def rLlam (s : MS) : RM Next := do
  if s.a = s.sb then rLconv P s
  else if s.c = 0 then rLconv P s
  else lamStep .ldisp { s with c := s.c - 1 } (rLconv P) (fun s => do
    let v ← P.C.lv s.t s.L
    pure (.hand, { s with t := v }))

/-- A let's step behind its tests: one slot for the value, the visible environment below it, the arguments below that. `A`: the area with the value's slot. -/
def letStep (next : Lab) (s : MS) (A : Area) (n : Nat) (b : Handle) : Next :=
  let A := A.copyDown (s.a - 1) s.e n
  let top := s.a - 1 - n
  (next, { s with A := A.copyDown top s.sb (s.sb - s.a), t := b, e := s.a, a := top - (s.sb - s.a), sb := top })

/-- Room for a let: its slot, the environment, the arguments again; and a record. -/
def letRoom (s : MS) (n : Nat) : Bool := decide (s.sb - s.a + 1 + n ≤ s.a) && s.A.room

def rLet (s : MS) (v b : Handle) : RM Next := do
  let n ← lbrM s.t
  if !letRoom s n ∨ s.c = 0 then pure (.hand, s) else
  let i := s.a - 1
  let A := if (← lbrM v) = 0 then s.A.setH i v else (s.A.newRec v s.e 0).setRec i s.A.nx
  pure (letStep .disp { s with c := s.c - 1 } A n b)

def rLlet (s : MS) (v b : Handle) : RM Next := do
  let n ← lbrM s.t
  if !letRoom s n ∨ s.c = 0 then rLconv P s else
  let i := s.a - 1
  let lp ← hasLPM v
  let A := if !lp ∧ (← lbrM v) = 0 then s.A.setH i v else (s.A.newRec v s.e (if lp then s.L else 0)).setRec i s.A.nx
  pure (letStep .ldisp { s with c := s.c - 1 } A n b)

/-! ## R10, R11: a projection -/

/-- **The field that a constructor's application answers**: `n` arguments on the constructor `c us`, asked for the field `i` of `S`: the arguments of the
application before the field. The tests of `reduceProjCoreH`, by the links. -/
def ctorField (fe : EnvV) (S : Handle) (i : Nat) (c us : Handle) (n : Nat) : RM (Option Nat) := do
  match ← linkC fe c, ← linkC fe S, ← linkT fe S with
  | some (.ctorInfo cvC _ _ _), some (.indInfo cvS _), some T =>
    if (← Red.lsLen us) = cvS.lps.length ∧ T.ctor = c ∧ n = T.numParams + T.numFields ∧ i < T.numFields ∧
        (Red.peelPisS (← get).store n cvC.type).isSome then
      pure (some (T.numParams + i))
    else pure none
  | _, _, _ => pure none

/-- The structure as it stands: a variable is followed into its slot, a record without levels to come entered; one with levels gets them first, written back. -/
def followVar (A : Area) (s₀ : Handle) (e₀ : Nat) (x : Handle) (e : Nat) : RM (Area × Handle × Nat) := do
  match ← Red.view x with
  | .bvar j =>
    let i := e - 1 - j
    if A.h i ≠ 0 then pure (A, A.h i, e) else
    let o := A.p i
    if A.rh o ≠ 0 then pure (A, A.rh o, e)
    else if A.rl o ≠ 0 then do
      let v ← P.C.lv (A.rt o) (A.rl o)
      followVar ((A.setR o 0 v).setR o 3 0) s₀ e₀ s₀ e₀
    else followVar A s₀ e₀ (A.rt o) (Area.ix (A.rtop o))
  | _ => pure (A, x, e)
partial_fixpoint

/-- An open projection: the constructor's argument under the structure's own environment, or the projection built and asked as a whole. -/
def rProjOpen (s : MS) (S : Handle) (i : Nat) (x : Handle) : RM Next := do
  let (A, y, e) ← followVar P s.A x s.e x s.e
  let s := { s with A := A }
  let build : RM Next := do
    let (v, A) ← P.C.inst s.A s.t s.e
    pure (.pk, { s with A := A, t := v })
  match ← Red.view (← Red.appFn y) with
  | .const c us =>
    let args ← Red.appArgs y
    match ← ctorField P.fe S i c us args.length with
    | some j =>
      if s.c = 0 then pure (.hand, s) else
      match args[j]? with
      | some f => pure (.disp, { s with t := f, e := e, c := s.c - 1 })
      | none => throw .exhausted
    | none => build
  | _ => build

/-- `whnf_core`'s answer for the projection `s.t`: itself, or the next head, a step. -/
def rPkAns (s : MS) (v : Handle) : RM Next := do
  if v = s.t then pure (.stop, s)
  else if s.c = 0 then pure (.handT, { s with t := v })
  else rEnter { s with t := v, c := s.c - 1 }

/-- The structure is worth a frame: a constant with a kept value at its head, or a projection. -/
def pkHead (x : Handle) : RM Bool := do
  let h ← Red.appFn x
  match ← Red.view h with
  | .proj .. => pure true
  | .const .. => pure (← keptVal h).isSome
  | _ => pure false

/-- **R10: a closed projection.** Its kept answer; else, its structure asked for the first time, a frame; else `whnf_core`'s answer. -/
def rPk (s : MS) : RM Next := do
  match ← Red.view s.t with
  | .proj _ i x =>
    match ← whnfCoreLookupH P.fe P.eager false s.t with
    | some v => rPkAns s v
    | none =>
      let old : RM Next := do
        let v ← P.k.whnfCore false P.d s.t
        rPkAns s v
      if (← pkHead x) ∧ s.A.room ∧ !P.eager ∧ P.fe.ovl.isEmpty then
        if (← P.C.seenBy x (i % 2 ^ 32)) ≠ 0 then old
        else if s.c = 0 then pure (.hand, s)
        else pure (.disp, { s with A := s.A.newFrame s.mode s.t s.a s.sb, mode := s.A.nx, sb := s.a, t := x, c := s.c - 1 })
      else old
  | _ => throw .exhausted

/-! ## R12, R13: a constructor that is asked for a field; a frame's end -/

/-- The projection of the last frame. -/
def frameK (s : MS) : RM (Handle × Nat × Handle) := do
  match ← Red.view (s.A.fK s.mode) with
  | .proj S i x => pure (S, i, x)
  | _ => throw .exhausted

/-- The waiting state again: its arguments, its frame; the records made since are free. -/
def unframe (s : MS) (t : Handle) : MS :=
  { s with t := t, mode := s.A.fMode s.mode, a := s.A.fA s.mode, sb := s.A.fSB s.mode, A := { s.A with nx := s.mode } }

/-- A field's term that goes on as it stands: a lambda, or an application of three arguments or more; any other one is built and the projection's answer
kept. -/
def bigField (st : Store) (t : Handle) : Bool :=
  match st.viewE? t with
  | some (.lam ..) => true
  | some (.app f _) =>
    match st.viewE? f with
    | some (.app g _) =>
      match st.viewE? g with
      | some (.app ..) => true
      | _ => false
    | _ => false
  | _ => false

/-- The field `v` as a handle: the projection's answer is `whnf_core`'s of it, kept. -/
def rFrBuilt (s : MS) (v : Handle) : RM Next := do
  let K := s.A.fK s.mode
  let s := unframe s v
  let r ← P.k.whnfCore false P.d v
  putUM P.fe P.eager .whnfCore K r
  rEnter { s with t := r, e := Area.nSlots }

/-- The field in the slot `j`: as a handle, or as it stands under its environment with the waiting state's arguments written again below. -/
def rFrField (s : MS) (j : Nat) : RM Next := do
  if s.A.h j ≠ 0 then rFrBuilt P s (s.A.h j) else
  let r := s.A.p j
  if s.A.rh r ≠ 0 then rFrBuilt P s (s.A.rh r) else
  let n := s.A.fSB s.mode - s.A.fA s.mode
  if !bigField (← get).store (s.A.rt r) ∨ s.sb < n then do
    let (v, A) ← P.C.force s.A j
    rFrBuilt P { s with A := A } v
  else
    pure (if s.A.rl r = 0 then .disp else .ldisp,
      { s with A := s.A.copyDown s.sb (s.A.fSB s.mode) n, mode := s.A.fMode s.mode, t := s.A.rt r, L := s.A.rl r, e := Area.ix (s.A.rtop r), a := s.sb - n })

/-- **R12: a constructor** with a frame or a wanted field. -/
def rCtor (s : MS) : RM Next := do
  match ← Red.view s.t with
  | .const c us =>
    let (S, i) ← (if s.mode = 0 then pure (P.sn, P.i) else do
      let (S, i, _) ← frameK s
      pure (S, i))
    match ← ctorField P.fe S i c us (s.sb - s.a) with
    | none => pure (.stop, s)
    | some j =>
      if s.mode = 0 then do
        let (v, A) ← P.C.force s.A (s.a + j)
        pure (.ret true, { s with A := A, t := v })
      else rFrField P s (s.a + j)
  | _ => throw .exhausted

/-- The projection's answer from its structure's: the next head; none: the projection itself is the head, kept as its own answer. -/
def rFrRes (s : MS) (r : Option Handle) : RM Next := do
  let K := s.A.fK s.mode
  match r with
  | some v => rEnter (unframe s v)
  | none => do
    putUM P.fe P.eager .whnfCore K K
    pure (.stop, unframe s K)

/-- The structure has come to its end, built: kept, and asked for the field. -/
def rFrStop (s : MS) : RM Next := do
  let (S, i, x) ← frameK s
  putUM P.fe P.eager .whnf x s.t
  let r ← reduceProjCoreH P.fe S i s.t
  rFrRes P s r

/-! ## R1, R15: rounds, the ends -/

/-- A new round: no arguments, no record, the counters full. -/
def rRound (s : MS) : MS :=
  { s with A := { s.A with nx := Area.recLo }, e := Area.nSlots, a := Area.nSlots, sb := Area.nSlots, c := 4096, u := 4096, n := s.n - 32768 }

/-- The next argument, built, put on the head, both ends alike; `none`: no argument left. -/
def rGive (s : MS) : RM (Option MS) := do
  if s.a = s.sb then pure none else do
    let (x, A) ← P.C.force s.A s.a
    let t ← Red.mkApp s.t x
    pure (some { s with A := A, t := t, a := s.a + 1 })

def rOld (s : MS) : RM Next := do
  if s.n = 0 then throw .exhausted else
  let s := { s with n := s.n - 1 }
  let e₁ ← P.k.whnfCore false P.d s.t
  match ← reduceNatH P.k P.fe P.d e₁ with
  | some v => if ← isLitH v then pure (.ret false, { s with t := v }) else pure (.again, { s with t := v })
  | none =>
    match ← unfoldDefinitionH P.fe e₁ with
    | some v => pure (.again, { s with t := v })
    | none => pure (.ret false, { s with t := e₁ })

/-- **One way from a label to the next.** (`ret`, `frHand`: the loop's own.) -/
def wmStep (l : Lab) (s : MS) : RM Next := do
  match l with
  | .round => if s.n < 32768 then throw .exhausted else pure (.disp, rRound s)
  | .disp =>
    match ← Red.view s.t with
    | .app f x => rApp P s f x
    | .const n _ => rConst P s n
    | .lam .. => rLam s
    | .proj S i x => if s.mode = 1 then pure (.hand, s) else if (← lbrM s.t) = 0 then pure (.pk, s) else rProjOpen P s S i x
    | .bvar j => rBvar s j
    | .letE _ v b => rLet s v b
    | _ => pure (.stop, s)
  | .ldisp =>
    match ← Red.view s.t with
    | .app f x => rLapp P s f x
    | .lam .. => rLlam P s
    | .bvar j => rBvar s j
    | .letE _ v b => rLlet P s v b
    | _ => rLconv P s
  | .clink => rClink P s
  | .lim => rLim P s
  | .recr => rRecr P s
  | .ctor => rCtor P s
  | .pk => rPk P s
  | .stop => do
    let (v, A) ← P.C.inst s.A s.t s.e
    pure (.stopT, { s with A := A, t := v })
  | .stopT =>
    match ← rGive P s with
    | some s' => pure (.stopT, s')
    | none => if 1 < s.mode then pure (.frStop, s) else pure (.ret false, s)
  | .hand => do
    let (v, A) ← P.C.inst s.A s.t s.e
    pure (.handT, { s with A := A, t := v })
  | .handT =>
    match ← rGive P s with
    | some s' => pure (.handT, s')
    | none =>
      if s.mode = 1 then do
        let r ← P.k.whnfCore true P.d s.t
        pure (.ret false, { s with t := r })
      else if s.mode = 0 then pure (.old, s) else pure (.frHand, s)
  | .old => rOld P s
  | .again => if (← lbrM s.t) = 0 then pure (.round, s) else pure (.old, s)
  | .frStop => rFrStop P s
  | .frHand => throw .exhausted
  | .ret _ => throw .exhausted

/-- The start, before the first round: the term `t`, closed, over the words `A`. -/
def wmStart (A : Area) (t : Handle) : MS := { A := A, t := t, e := 0, a := 0, sb := 0, c := 0, u := 0, mode := 0 }

end Steps

/-! ## The runs -/

mutual

/-- **The run from a label on**: its term, and whether it is the wanted field. -/
def wmLoop (P : WmP) (l : Lab) (s : MS) : RM (Handle × Bool) := do
  match l with
  | .ret f => pure (s.t, f)
  | .frHand =>
    let (S, i, x) ← frameK s
    let r ← wmProjH P x S i
    let (l', s') ← rFrRes P s r
    wmLoop P l' s'
  | l =>
    let (l', s') ← wmStep P l s
    wmLoop P l' s'
partial_fixpoint

/-- **`wm_proj`**: the field `i` of `S` in the weak head normal form of `pe`, or none. -/
def wmProjH (P : WmP) (pe S : Handle) (i : Nat) : RM (Option Handle) := do
  let old : RM (Option Handle) := do
    let w ← P.k.whnf P.d pe
    reduceProjCoreH P.fe S i w
  match ← probeU P.fe P.eager .whnf pe with
  | some w => reduceProjCoreH P.fe S i w
  | none =>
    if (← lbrM pe) ≠ 0 then old else
    let h ← Red.appFn pe
    let go : RM (Option Handle) := do
      if 1 < (← P.C.seenBy pe (i % 2 ^ 32)) then old else
      if !(← P.C.enter) then old else
      let (v, f) ← wmLoop { P with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
      P.C.leave
      if f then pure (some v) else do
        putUM P.fe P.eager .whnf pe v
        reduceProjCoreH P.fe S i v
    match ← Red.view pe with
    | .proj .. => go
    | .const .. | .app .. =>
      match ← Red.view h with
      | .const .. =>
        if (← keptVal h).isSome then go else
        match ← projLazyH P.fe P.eager S i pe with
        | some v => pure (some v)
        | none => go
      | _ => go
    | _ => old
partial_fixpoint

end

/-- **`wm_run`** over the words `A`: the weak head normal form of the closed `t`; or, wanted and found, the field (`true`). None: no room for the area. -/
def wmRunG (P : WmP) (A : Area) (t : Handle) : RM (Option (Handle × Bool)) := do
  if !(← P.C.enter) then pure none else
  let r ← wmLoop P .round (wmStart A t)
  P.C.leave
  pure (some r)

/-- `wm_run`. -/
def wmRunH (P : WmP) (t : Handle) : RM (Option (Handle × Bool)) := wmRunG P Area.zero t

/-- The handles `xs` into the slots `i - 1, i - 2, ..`. -/
def Area.fillDown (A : Area) (i : Nat) : List Handle → Area
  | [] => A
  | x :: xs => (A.setH (i - 1) x).fillDown (i - 1) xs

/-- The start of `whnf_core`'s mode: the body `b` over the first `i` arguments, the others its arguments; no unfolding but by rank. -/
def wmCoreStart (A : Area) (b L : Handle) (args : List Handle) (i : Nat) : MS :=
  let A := A.fillDown Area.nSlots ((args.take i).reverse ++ (args.drop i).reverse)
  { A := { A with nx := Area.recLo }, t := b, L := L, e := Area.nSlots, a := Area.nSlots - args.length, sb := Area.nSlots - i, c := 4096, u := 0, mode := 1 }

/-- **`wm_core`** over the words `A` (`P.want = false`): `whnf_core`'s cheap answer for `b`, its levels from `L`, over `args[0..i)`, applied to the others; and,
as long as that is a definition above the rank `P.rank`, applied, the same of it unfolded. None: too many arguments, a range not known, no room. -/
def wmCoreG (P : WmP) (A : Area) (b L : Handle) (args : List Handle) (i : Nat) : RM (Option Handle) := do
  if 512 < args.length then pure none else
  if (← lbrM b) = satLbr then pure none else
  if !(← P.C.enter) then pure none else
  let (v, _) ← wmLoop P (if L = 0 then .disp else .ldisp) (wmCoreStart A b L args i)
  P.C.leave
  pure (some v)

def wmCoreH (P : WmP) (b L : Handle) (args : List Handle) (i : Nat) : RM (Option Handle) := wmCoreG P Area.zero b L args i

/-- A successful first half. -/
theorem runBind {α β : Type} {x : RM α} {f : α → RM β} {σ σ' : RState} {v : α} (h : x σ = .ok (v, σ')) : (x >>= f) σ = f v σ' := by
  show (x σ >>= fun q => f q.1 q.2) = _
  rw [h]; rfl

theorem wmLoop_step {P : WmP} {l l' : Lab} {s s' : MS} {σ σ' : RState}
    (h : wmStep P l s σ = .ok ((l', s'), σ')) : wmLoop P l s σ = wmLoop P l' s' σ' := by
  rw [wmLoop]
  · rw [runBind h]
  · rintro f rfl; cases h
  · rintro rfl; cases h

theorem wmLoop_ret (P : WmP) (f : Bool) (s : MS) (σ : RState) : wmLoop P (.ret f) s σ = .ok ((s.t, f), σ) := by
  rw [wmLoop]; rfl

/-- A structure handed over inside a frame: `wm_proj` on the structure as the projection has it. -/
theorem wmLoop_frHand {P : WmP} {s s' : MS} {l' : Lab} {S x : Handle} {i : Nat} {r : Option Handle} {σ σ' σ'' : RState}
    (hK : frameK s σ = .ok ((S, i, x), σ)) (hp : wmProjH P x S i σ = .ok (r, σ')) (hr : rFrRes P s r σ' = .ok ((l', s'), σ'')) :
    wmLoop P .frHand s σ = wmLoop P l' s' σ'' := by
  rw [wmLoop]
  rw [runBind hK]; dsimp only; rw [runBind hp, runBind hr]

/-! ## `wm_proj`, by its ways -/

/-- `wm_proj`'s way by `whnf`. -/
def pjOld (P : WmP) (pe S : Handle) (i : Nat) : RM (Option Handle) := do
  let w ← P.k.whnf P.d pe
  reduceProjCoreH P.fe S i w

/-- `wm_proj` from `wm_proj__run` on: the mark, then a run that wants the field. -/
def pjGo (P : WmP) (pe S : Handle) (i : Nat) : RM (Option Handle) := do
  if 1 < (← P.C.seenBy pe (i % 2 ^ 32)) then pjOld P pe S i else
  match ← wmRunH { P with want := true, sn := S, i := i } pe with
  | none => pjOld P pe S i
  | some (v, f) => if f then pure (some v) else do
      putUM P.fe P.eager .whnf pe v
      reduceProjCoreH P.fe S i v

/-- **`wm_proj` by its ways**, its run a call of `wm_run`. -/
theorem wmProjH_eq (P : WmP) (pe S : Handle) (i : Nat) : wmProjH P pe S i = (do
    match ← probeU P.fe P.eager .whnf pe with
    | some w => reduceProjCoreH P.fe S i w
    | none =>
      if (← lbrM pe) ≠ 0 then pjOld P pe S i else
      let h ← Red.appFn pe
      match ← Red.view pe with
      | .proj .. => pjGo P pe S i
      | .const .. | .app .. =>
        match ← Red.view h with
        | .const .. =>
          if (← keptVal h).isSome then pjGo P pe S i else
          match ← projLazyH P.fe P.eager S i pe with
          | some v => pure (some v)
          | none => pjGo P pe S i
        | _ => pjGo P pe S i
      | _ => pjOld P pe S i) := by
  have hgo : pjGo P pe S i = (do
      if 1 < (← P.C.seenBy pe (i % 2 ^ 32)) then pjOld P pe S i else
      if !(← P.C.enter) then pjOld P pe S i else
      let (v, f) ← wmLoop { P with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
      P.C.leave
      if f then pure (some v) else do
        putUM P.fe P.eager .whnf pe v
        reduceProjCoreH P.fe S i v) := by
    unfold pjGo wmRunH wmRunG
    refine congrArg _ (funext fun a => ?_)
    split
    · rfl
    simp only [bind_assoc]
    refine congrArg _ (funext fun b => ?_)
    cases b
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
  rw [wmProjH, hgo]
  rfl

end ConLecheX86.Link.Head
