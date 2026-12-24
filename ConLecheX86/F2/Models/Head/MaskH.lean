module

public import ConLecheX86.F2.Models.Head.FieldFn
public import ConLecheX86.F2.Models.Head.Num
public import ConLecheX86.F2.Models.Head.Machine

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c

/-- A value: an open argument, or a node under an environment (the nearest variable first). -/
inductive MV where
  | hole (j : Nat)
  | clo (t : Handle) (V : List MV) (o : Bool)

/-- An open argument stands in the value, or may. -/
def MV.isOpen : MV → Bool
  | .hole _ => true
  | .clo _ _ o => o

/-- One of the values is open. -/
def anyOpen (l : List MV) : Bool := l.any MV.isOpen

/-- The walk's words. -/
structure MW where
  /-- the values that stand in the environments' area -/
  nx : Nat
  /-- the arguments that are asked, in the order in which they are met first -/
  row : List Nat
  steps : Nat
  /-- refused for want of a kept answer -/
  wait : Bool

/-- The number of values that the environments' area takes: from byte 40 to byte 14,336. -/
def maskEnvCap : Nat := 1787

/-- The steps of one walk. -/
def maskSteps : Nat := 1024

/-- The levels of question places one under another, the first walk's not counted. -/
def maskLevels : Nat := 7

/-- An argument `a` met under the environment `V`: closed as it stands, a variable's value, or a node under `V`. -/
def maskArg (a : Handle) (V : List MV) : RM (Option MV) := do
  let r ← lbrM a
  if r = 0 then pure (some (.clo a [] false)) else
    match ← viewE a with
    | .bvar i => pure V[i]?
    | _ => pure (some (.clo a V (anyOpen (V.take r))))

/-- Lambdas take the arguments that stand there: what is left. -/
def maskBeta : Nat → Handle → List MV → List MV → RM (Handle × List MV × List MV)
  | 0, t, V, A => pure (t, V, A)
  | n + 1, t, V, A =>
    match A with
    | [] => pure (t, V, [])
    | v :: r => do
      match ← viewE t with
      | .lam _ b => maskBeta n b (v :: V) r
      | _ => pure (t, V, A)

/-- The head of an application under an environment, variables followed: `none` where it is an open argument or no application's head. -/
def maskHead : Nat → Handle → List MV → RM (Option Handle)
  | 0, _, _ => throw .exhausted
  | n + 1, t, V => do
    let h ← Red.appFn t
    match ← viewE h with
    | .bvar i =>
      match V[i]? with
      | some (.clo t' V' _) =>
        match ← viewE t' with
        | .app _ _ => maskHead n t' V'
        | .bvar _ => pure none
        | _ => pure (some t')
      | _ => pure none
    | _ => pure (some h)

/-- What the proof record of a head says where con-leche starts a new comparison: `none`, not known (refused); `some true`, a proof: the comparison says yes at once, before any
reduction, and asks nothing; `some false`, it goes on. -/
def maskKnown (fe : EnvV) (t : Handle) : RM (Option Bool) := do pure ((← proofPWLH fe t).map (·.isProp))

/-- **A question place that is not bare, as it stands**: an application whose head is a constant, a free variable or a projection with a proof record. `n` is above the depth of the
environments. -/
def maskStands (fe : EnvV) (n : Nat) (t : Handle) (V : List MV) : RM (Option Bool) := do
  match ← viewE t with
  | .app _ _ =>
    match ← maskHead n t V with
    | none => pure none
    | some h =>
      match ← viewE h with
      | .const _ _ | .fvar _ _ | .proj _ _ _ => maskKnown fe h
      | _ => pure none
  | _ => pure none

/-- The arguments that a row holds at most. -/
def maskRow : Nat := 6

/-- The arguments as question places, in the order in which con-leche compares them. `go` walks one that is not bare. An open argument is noted where it is met first; one that the row
has no room for is refused. -/
def maskAsk (go : Handle → List MV → MW → RM (Bool × MW)) : List MV → MW → RM (Bool × MW)
  | [], w => pure (true, w)
  | .hole j :: r, w =>
    if j ∈ w.row then maskAsk go r w
    else if w.row.length = maskRow then pure (false, w)
    else maskAsk go r { w with row := w.row ++ [j] }
  | .clo _ _ false :: r, w => maskAsk go r w
  | .clo t V true :: r, w => do
    let (b, w') ← go t V w
    if b then maskAsk go r w' else pure (false, w')

/-- Where the walk stands in con-leche's comparison: in the loop of the unfoldings; before the first question of a new comparison; or behind a projection whose field was taken in the
loop, where a new comparison starts only if con-leche's cheap reduction has left the projection standing. -/
inductive MF where
  | loop | new | field
  deriving DecidableEq

/-- What a walk does at a head that both sides meet, by the head's proof record: `none`, refused; `some true`, equal at once, nothing is asked; `some false`, its arguments are asked. -/
def maskMeet (fe : EnvV) (t : Handle) : MF → RM (Option Bool)
  | .loop => pure (some false)
  | .new => maskKnown fe t
  | .field => do
    match ← maskKnown fe t with
    | some false => pure (some false)
    | _ => pure none

/-- Where one turn of the dispatcher ends. -/
inductive MNext where
  /-- the dispatcher again: the head, its environment, the arguments, the place -/
  | disp (t : Handle) (V A : List MV) (p : MF) (w : MW)
  /-- the arguments as question places, in this order -/
  | q (A : List MV) (w : MW)
  /-- walked, or refused -/
  | ret (b : Bool) (w : MW)

def MW.no (w : MW) : MNext := .ret false w
def MW.waits (w : MW) : MNext := .ret false { w with wait := true }

def maskStuck (fe : EnvV) (t : Handle) (A : List MV) (p : MF) (w : MW) : RM MNext := do
  if anyOpen A then
    match ← maskMeet fe t p with
    | none => pure w.no
    | some true => pure (.ret true w)
    | some false => pure (.q A w)
  else pure (.ret true w)

def maskClosed (r : Handle) (A : List MV) (p : MF) (w : MW) : RM MNext := do
  if (← lbrM r) = 0 then pure (.disp r [] A p w) else pure w.no

/-- The place behind a field that is taken. -/
def MF.next : MF → MF
  | .loop => .field
  | p => p

def maskField (fe : EnvV) (u : Handle) (A : List MV) (p : MF) (w : MW) : RM MNext := do
  match (← get).t2.get? u with
  | none => pure w.waits
  | some r => if r = u then maskStuck fe u A p w else maskClosed r A p.next w

def maskOther (t : Handle) (V A : List MV) (w : MW) : RM MNext := do
  if anyOpen (V.take (← lbrM t)) || anyOpen A then pure w.no else pure (.ret true w)

def maskStruct (e : Handle) (V : List MV) : RM (Option Handle) := do
  if (← lbrM e) = 0 then pure (some e) else
    match ← viewE e with
    | .bvar j =>
      match V[j]? with
      | some (.clo t' _ _) => if (← lbrM t') = 0 then pure (some t') else pure none
      | _ => pure none
    | _ => pure none

def maskDefn (fe : EnvV) (t us : Handle) (cv : CValH) (v : Handle) (hint : ReducibilityHint) (A : List MV) (w : MW) : RM MNext := do
  if (← Red.lsLen us) ≠ cv.lps.length then pure w.no else
  match hint with
  | .regular _ => pure (.q A.reverse w)
  | .opaque => pure w.no
  | .abbrev =>
    match ← projFnH v with
    | some (m + 1, sn, i) =>
      match A[m]? with
      | some (.clo f _ _) =>
        if m + 1 = A.length then pure w.no else
        if (← lbrM f) = 0 then do maskField fe (← mkProjH sn i f) (A.drop (m + 1)) .loop w else pure w.no
      | _ => pure w.no
    | _ =>
      match ← keptVal t with
      | some r => maskClosed r A .loop w
      | none => pure w.waits

def maskConst (fe : EnvV) (t c us : Handle) (A : List MV) (p : MF) (w : MW) : RM MNext := do
  match ← linkC fe c with
  | none => pure w.no
  | some (.recInfo _ _ _ _ _) => pure w.no
  | some ci =>
    if !anyOpen A then pure (.ret true w) else
    if 8 ≤ numH fe c then pure w.no else
    match ← maskMeet fe t p with
    | none => pure w.no
    | some true => pure (.ret true w)
    | some false =>
      match ci with
      | .defnInfo cv v hint => maskDefn fe t us cv v hint A w
      | _ => pure (.q A w)

def maskStep (fe : EnvV) (t : Handle) (V A : List MV) (p : MF) (w : MW) : RM MNext := do
  match ← viewE t with
  | .app f a =>
    if 31 ≤ A.length then pure w.no else do
      match ← maskArg a V with
      | some v => pure (.disp f V (v :: A) p w)
      | none => pure w.no
  | .bvar i =>
    match V[i]? with
    | some (.clo t' V' _) => pure (.disp t' V' A p w)
    | _ => pure w.no
  | .lam _ _ =>
    if A.isEmpty then maskOther t V A w else do
      let r ← lbrM t
      if maskEnvCap < w.nx + r + 32 then pure w.no else do
        let (t', V', A') ← maskBeta A.length t (V.take r) A
        pure (.disp t' V' A' p { w with nx := w.nx + V'.length })
  | .fvar _ _ => maskStuck fe t A p w
  | .letE _ _ _ => pure w.no
  | .proj sn i e =>
    if (← lbrM t) = 0 then maskField fe t A p w else do
      match ← maskStruct e V with
      | none => pure w.no
      | some f => do maskField fe (← mkProjH sn i f) A p w
  | .const c us => maskConst fe t c us A p w
  | _ => maskOther t V A w

/-- The dispatcher with `n` steps left. `go` walks a question place that is not bare. -/
def maskDisp (fe : EnvV) (go : Handle → List MV → MW → RM (Bool × MW)) : Nat → Handle → List MV → List MV → MF → MW → RM (Bool × MW)
  | 0, _, _, _, _, w => pure (false, w)
  | n + 1, t, V, A, p, w => do
    match ← maskStep fe t V A p { w with steps := n } with
    | .disp t V A p w => maskDisp fe go n t V A p w
    | .q A w => maskAsk go A w
    | .ret b w => pure (b, w)

/-- **A question place that is not bare**, with `lv` more heads allowed (`proj_mask_walk` with no open argument behind its node). -/
def maskPlace (fe : EnvV) : Nat → Handle → List MV → MW → RM (Bool × MW)
  | 0, _, _, w => pure (false, w)
  | lv + 1, t, V, w => do
    match ← maskStands fe (maskEnvCap + 2) t V with
    | none => pure (false, w)
    | some true => pure (true, w)
    | some false => maskDisp fe (maskPlace fe lv) w.steps t V [] .loop w

/-- The first arguments of a walk: `m` open ones, the next one the argument 0. -/
def maskHoles (m : Nat) : List MV := (List.range m).map .hole

/-- **`proj_mask_walk` as `proj_mask` calls it**: `W` before `m` open arguments. -/
def maskWalkH (fe : EnvV) (W : Handle) (m : Nat) : RM (Bool × MW) :=
  maskDisp fe (maskPlace fe maskLevels) maskSteps W [] (maskHoles m) .new ⟨0, [], maskSteps, false⟩

/-! ## The word and the table -/

/-- The bytes that a walk takes on the explicit stack. -/
def maskArea : Nat := 16384

/-- Refused: seven in the count's place. -/
def maskNone : Nat := 7 * 2 ^ 24

/-- The place of `W` before `m` arguments in the table of 2^15 words. -/
def maskIx (W m : Nat) : Nat := (m * 2 ^ 48 + W) * 11400714819323198485 % 2 ^ 64 / 2 ^ 49

/-- **`proj_mask`**: the row of the arguments that are asked, or refused, as a number (`rowR`), `m` at bit 27. -/
def projMaskH (fe : EnvV) (W : Handle) (m : Nat) : RM Nat := do
  let x := ((← get).hm.mask.getD (maskIx W m) 0#64).toNat
  if x % 2 ^ 32 = W ∧ x / 2 ^ 59 = m then pure (x / 2 ^ 32) else
  if (← lbrM W) ≠ 0 then pure maskNone else
  if (← get).hm.room < maskArea then pure maskNone else do
    modify fun s => { s with hm := { s.hm with room := s.hm.room - maskArea } }
    let (b, w) ← maskWalkH fe W m
    modify fun s => { s with hm := { s.hm with room := s.hm.room + maskArea } }
    if !b && w.wait then pure maskNone else
      let y := (if b then rowW w.row else maskNone) + m * 2 ^ 27
      modify fun s => if s.store.resBit W then { s with hm := { s.hm with mask := s.hm.mask.set (maskIx W m) (BitVec.ofNat 64 (y * 2 ^ 32 + W)) } } else s
      pure y

end ConLecheX86.Link.Head
