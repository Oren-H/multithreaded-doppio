module

public import ConLecheX86.F2.Models.Head.Bodies14
public import ConLecheX86.F2.Models.Head.LazyBodyH

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c

/-- The limit as the text's word: all ones, nothing is above it. -/
def limWord : Option Nat → Nat
  | none => 2 ^ 64 - 1
  | some r => min r (2 ^ 64 - 1)

variable (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool) (k : KnotH)

/-- What `wm_core` is given: the limit. -/
def wmPc (d : Nat) (lim : Option Nat) : WmP := { wmPm C fe eager k d with rank := limWord lim }

/-- **The machine is asked for the body `t`**: an application with a recursor at the head, or with a definition of rank above the limit that is no operation, or with a
lambda. -/
def coreLook (lim : Option Nat) (t : Handle) : RM Bool := do
  match ← viewE t with
  | .app .. =>
    let h ← Red.appFn t
    match ← viewE h with
    | .const n _ =>
      match ← linkC fe n with
      | some (.recInfo ..) => pure true
      | some (.defnInfo _ _ hint) => pure (!codedH fe n && decide (limWord lim < rankOf hint))
      | _ => pure false
    | .lam .. => pure true
    | _ => pure false
  | _ => pure false

/-- The body `b` of the lambda `v` over the arguments of `e`: the lambdas are consumed, then the machine, or `inst` and the arguments left. The machine is asked where `e` and
`v` are closed. `L`: the constant whose levels are still to be put in, 0 for none. -/
def unfoldGoH (d : Nat) (lim : Option Nat) (e v L b : Handle) (args : List Handle) (inst : Handle → Nat → RM Handle) : RM (Handle × Nat) := do
  let (t, i) ← peelTo (args.length - 1) b 1
  let go : RM (Handle × Nat) := do
    let w ← inst t i
    let a ← Red.mkAppRange w args.toArray i args.length
    let r ← k.whnfCore true d a
    pure (r, 0)
  if ← coreLook fe lim t then
    if (← lbrM e) = 0 ∧ (← lbrM v) = 0 then
      match ← wmCoreH (wmPc C fe eager k d lim) t L args i with
      | some r => pure (r, 4096)
      | none => go
    else go
  else go

/-- The value `v` at its levels. -/
def unfoldValH (d : Nat) (lim : Option Nat) (e v : Handle) (args : List Handle) : RM (Handle × Nat) := do
  let plain : RM (Handle × Nat) := do
    let a ← Red.mkAppN v args
    let r ← k.whnfCore true d a
    pure (r, 0)
  match args with
  | [] => plain
  | _ :: _ =>
    match ← viewE v with
    | .lam _ b => unfoldGoH C fe eager k d lim e v 0 b args (fun t i => Red.instRevRange t args.toArray 0 i)
    | _ => plain

def rawBodyH (n e : Handle) (args : List Handle) : RM (Option (Handle × Handle)) := do
  if args.length = 0 ∨ 255 < args.length then pure none else
  match ← linkC fe n with
  | some (.defnInfo _ x _) =>
    if (← hasLPM x) ∧ (← lbrM x) = 0 ∧ (← lbrM e) = 0 then
      match ← viewE x with
      | .lam _ b => pure (some (x, b))
      | _ => pure none
    else pure none
  | _ => pure none

def unfoldConstH (lr : Handle → Handle → Array Handle → RM Handle) (d : Nat) (lim : Option Nat) (e hd n : Handle) (args : List Handle) : RM (Handle × Nat) := do
  let copy : RM (Handle × Nat) := do
    let v ← constValH fe hd
    unfoldValH C fe eager k d none e v args
  match ← probeConstVal hd with
  | some v => unfoldValH C fe eager k d lim e v args
  | none =>
    match ← rawBodyH fe n e args with
    | some (x, b) => if ← (C fe eager k).askRaw hd then unfoldGoH C fe eager k d lim e x hd b args (fun t i => lr hd t (args.toArray.extract 0 i)) else copy
    | none => copy

/-- **`unfold_whnf_c`.** -/
def unfoldLimH (lr : Handle → Handle → Array Handle → RM Handle) (d : Nat) (lim : Option Nat) (e : Handle) : RM (Option (Handle × Nat)) := do
  let hd ← Red.appFn e
  match ← viewE hd with
  | .const n us =>
    match ← findC fe n with
    | some (.defnInfo cv _ _) =>
      if (← lsLen us) = cv.lps.length then do
        let args ← Red.appArgs e
        let r ← unfoldConstH C fe eager k lr d lim e hd n args
        pure (some r)
      else pure none
    | _ => pure none
  | _ => pure none

/-- **The loop of the lazy unfoldings on the head machine.** -/
def lazyLoopW (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (d : Nat) (a b : Handle) : RM LazyResH :=
  lazyLoopH eager k fe (unfoldLimH C fe eager k (lr fe)) (codedH fe) d defeqLoopFuel a b

end ConLecheX86.Link.Head
