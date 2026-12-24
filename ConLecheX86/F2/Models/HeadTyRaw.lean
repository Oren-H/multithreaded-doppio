-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.LamWanted
public import ConLecheX86.F2.Models.Head.Machine

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

def ownLevels (st : Store) : List H → List H → Bool
  | u :: us, n :: ns => (match st.viewL? u with | some (.param m) => m == n | _ => false) && ownLevels st us ns
  | [], [] => true
  | _, _ => false

def rawTyH (first : EnvV → H → RM Bool) (fe : EnvV) (h : H) : RM (Option H) := do
  match ← viewE h with
  | .const n us => do
    if ← first fe h then
      match ← keptTypeH false h with
      | some _ => pure none
      | none => do
        let s ← get
        match fe.base.findH s.store n, s.store.viewLs? us with
        | some c, some vs =>
          let ty := c.cv.type
          pure (if vs.length ≠ 0 ∧ vs.length = c.cv.lps.length ∧ s.store.hasLP ty = true ∧ s.store.lbr ty = 0 ∧ ownLevels s.store vs c.cv.lps = false then some ty else none)
        | _, _ => pure none
    else pure none
  | _ => pure none

def inferSpineRH (lr : H → Array H → RM H) (mt : H → Array H → H → RM Bool) (on : Bool) (probe : H → RM (Option H)) (put : H → H → RM Unit)
    (bodyW : Nat → H → H → RM (H × Bool)) (k : KnotH) (fe : EnvV) (depth : Nat) : H → Array H → List H → RM H
  | ty, acc, [] => lr ty acc
  | ty, acc, a :: rest => do
    match ← viewE ty with
    | .forallE dom body => do
      if ← (if on then lamArgH probe dom a else pure false) then
        let dom' ← lr dom acc
        let r ← bodyW depth dom' a
        if r.1 = dom' then
          if r.2 then pure () else put a r.1
          inferSpineRH lr mt on probe put bodyW k fe depth body (acc.push a) rest
        else
          put a r.1
          unless ← defeqArgH k fe depth a r.1 dom' do
            failE (.invalid "application type mismatch")
          inferSpineRH lr mt on probe put bodyW k fe depth body (acc.push a) rest
      else
        let ta ← k.infer depth a
        if ← mt dom acc ta then
          inferSpineRH lr mt on probe put bodyW k fe depth body (acc.push a) rest
        else
          let dom' ← lr dom acc
          unless ← defeqArgH k fe depth a ta dom' do
            failE (.invalid "application type mismatch")
          inferSpineRH lr mt on probe put bodyW k fe depth body (acc.push a) rest
    | _ => do
      let ty' ← lr ty acc
      let w ← k.whnf depth ty'
      match ← viewE w with
      | .forallE dom body => do
        if ← noVarH w then
          let ta ← k.infer depth a
          unless ← defeqArgH k fe depth a ta dom do
            failE (.invalid "application type mismatch")
          inferSpineWH on probe put bodyW k fe depth body #[a] rest
        else inferSpineEH k fe depth w #[] (a :: rest)
      | _ => failE (.invalid "function expected")

theorem inferSpineRH_nil (lr : H → Array H → RM H) (mt : H → Array H → H → RM Bool) (on : Bool) (probe : H → RM (Option H)) (put : H → H → RM Unit)
    (bodyW : Nat → H → H → RM (H × Bool)) (k : KnotH) (fe : EnvV) (depth : Nat) (ty : H) (acc : Array H) :
    inferSpineRH lr mt on probe put bodyW k fe depth ty acc [] = lr ty acc := by
  rw [inferSpineRH]

theorem inferSpineRH_cons (lr : H → Array H → RM H) (mt : H → Array H → H → RM Bool) (on : Bool) (probe : H → RM (Option H)) (put : H → H → RM Unit)
    (bodyW : Nat → H → H → RM (H × Bool)) (k : KnotH) (fe : EnvV) (depth : Nat) (ty : H) (acc : Array H) (a : H) (rest : List H) :
    inferSpineRH lr mt on probe put bodyW k fe depth ty acc (a :: rest) = (do
    match ← viewE ty with
    | .forallE dom body => do
      if ← (if on then lamArgH probe dom a else pure false) then
        let dom' ← lr dom acc
        let r ← bodyW depth dom' a
        if r.1 = dom' then
          if r.2 then pure () else put a r.1
          inferSpineRH lr mt on probe put bodyW k fe depth body (acc.push a) rest
        else
          put a r.1
          unless ← defeqArgH k fe depth a r.1 dom' do
            failE (.invalid "application type mismatch")
          inferSpineRH lr mt on probe put bodyW k fe depth body (acc.push a) rest
      else
        let ta ← k.infer depth a
        if ← mt dom acc ta then
          inferSpineRH lr mt on probe put bodyW k fe depth body (acc.push a) rest
        else
          let dom' ← lr dom acc
          unless ← defeqArgH k fe depth a ta dom' do
            failE (.invalid "application type mismatch")
          inferSpineRH lr mt on probe put bodyW k fe depth body (acc.push a) rest
    | _ => do
      let ty' ← lr ty acc
      let w ← k.whnf depth ty'
      match ← viewE w with
      | .forallE dom body => do
        if ← noVarH w then
          let ta ← k.infer depth a
          unless ← defeqArgH k fe depth a ta dom do
            failE (.invalid "application type mismatch")
          inferSpineWH on probe put bodyW k fe depth body #[a] rest
        else inferSpineEH k fe depth w #[] (a :: rest)
      | _ => failE (.invalid "function expected")) := by
  rw [inferSpineRH]

/-- What the body is given beside the knot: the first question's test, the mark, the walk with levels and values, the match. -/
structure RawFns where
  first : EnvV → H → RM Bool
  mark : H → RM Unit
  lr : EnvV → H → H → Array H → RM H
  mt : EnvV → H → H → Array H → H → RM Bool

def rawHeadH (first : EnvV → H → RM Bool) (eager : Bool) (fe : EnvV) (e h : H) (n : Nat) : RM (Option H) := do
  if eager then pure none
  else
    let s ← get
    if s.store.lbr e = 0 ∧ n ≤ 65534 then rawTyH first fe h else pure none

def inferBodyRH (F : RawFns) (eager : Bool) (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM H := do
  match ← viewE e with
  | .app _ _ => do
    let h ← getAppFnH e
    let args ← getAppArgsH e
    match ← rawHeadH F.first eager fe e h args.length with
    | some ty => do
      F.mark h
      inferSpineRH (F.lr fe h) (F.mt fe h) true (keptTypeH false) (putUM fe false .infer) (inferLamKH eager fe fun d W a => inferLamWH (probeU fe eager .infer) k d W a) k fe depth ty #[] args
    | none => do
      let tf ← k.infer depth h
      inferSpineAH (!eager) (keptTypeH eager) (putUM fe eager .infer) (inferLamKH eager fe fun d W a => inferLamWH (probeU fe eager .infer) k d W a) k fe depth e tf args
  | .letE ty v b => inferLetH k depth ty v b
  | _ => inferBodySH (probeU fe eager .infer) k fe depth e

end ConLecheX86.Model
