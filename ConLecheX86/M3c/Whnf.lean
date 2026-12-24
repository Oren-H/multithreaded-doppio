-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3c.Iface
public import ConLecheX86.M3k.OwnRounds

@[expose] public section

namespace ConLecheX86.Model.M3c

open ConLeche ConLeche.Cached

def rawNatLitH? (fe : EnvV) (e : H) : RM (Option Nat) := do
  match ← viewE e with
  | .natLit n => pure (some n)
  | .const c us =>
    if ← levelsNilQH us then
      if wkIs fe c .natZeroName then do
        let _ ← mkNatLitH 0
        pure (some 0)
      else pure none
    else pure none
  | _ => pure none

/-- con-leche `NatBinOp.ofName?` on a name handle: the same test order, one handle
compare each. -/
def natBinOpOfH? (fe : EnvV) (c : H) : Option NatBinOp :=
  if wkIs fe c .natAddName then some .add
  else if wkIs fe c .natSubName then some .sub
  else if wkIs fe c .natMulName then some .mul
  else if wkIs fe c .natPowName then some .pow
  else if wkIs fe c .natBeqName then some .beq
  else if wkIs fe c .natBleName then some .ble
  else if wkIs fe c .natDivName then some .div
  else if wkIs fe c .natModName then some .mod
  else if wkIs fe c .natGcdName then some .gcd
  else if wkIs fe c .natLandName then some .land
  else if wkIs fe c .natLorName then some .lor
  else if wkIs fe c .natXorName then some .xor
  else if wkIs fe c .natShiftLeftName then some .shiftLeft
  else if wkIs fe c .natShiftRightName then some .shiftRight
  else none

/-- The value of `NatBinOp.result op a b`: a literal, or `Bool.true`/`Bool.false` at
no levels for `beq`/`ble`. -/
def natBinOpValue : NatBinOp → Nat → Nat → Sum Nat Bool
  | .add, a, b => .inl (a + b)
  | .sub, a, b => .inl (a - b)
  | .mul, a, b => .inl (a * b)
  | .pow, a, b => .inl (a ^ b)
  | .beq, a, b => .inr (decide (a = b))
  | .ble, a, b => .inr (decide (a ≤ b))
  | .div, a, b => .inl (a / b)
  | .mod, a, b => .inl (a % b)
  | .gcd, a, b => .inl (Nat.gcd a b)
  | .land, a, b => .inl (Nat.land a b)
  | .lor, a, b => .inl (Nat.lor a b)
  | .xor, a, b => .inl (Nat.xor a b)
  | .shiftLeft, a, b => .inl (Nat.shiftLeft a b)
  | .shiftRight, a, b => .inl (Nat.shiftRight a b)

/-- con-leche `unfoldDefinitionI`: the spine's head a stored definition at its level
count: its value at the levels (the const cache, keyed by the head node) applied to the arguments. -/
def unfoldDefinitionH (fe : EnvV) (e : H) : RM (Option H) := do
  let hd ← Red.appFn e
  match ← viewE hd with
  | .const n us =>
    match ← findC fe n with
    | some (.defnInfo cv _ _) =>
      if (← lsLen us) = cv.lps.length then do
        let v ← constValH fe hd
        let args ← Red.appArgs e
        let r ← Red.mkAppN v args
        pure (some r)
      else pure none
    | _ => pure none
  | _ => pure none

/-- con-leche `rawByteLit?` on handles: the STRING node of the bytes of a byte array literal. -/
def rawByteLitH? (e : H) : RM (Option H) := do
  match ← viewE e with
  | .strLit w => if w < byteMark then pure none else pure (some (w - byteMark))
  | _ => pure none

/-- con-leche `rawNatLit?` as an index is read: a literal's value, `Nat.zero` with no levels as 0; no node is
made. -/
def rawNatIdxH? (fe : EnvV) (e : H) : RM (Option Nat) := do
  match ← viewE e with
  | .natLit n => pure (some n)
  | .const c us =>
    if ← levelsNilQH us then
      if wkIs fe c .natZeroName then pure (some 0) else pure none
    else pure none
  | _ => pure none

def reduceByteH (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM (Option H) := do
  match ← viewE e with
  | .app f₁ b =>
    match ← viewE f₁ with
    | .const c us =>
      if !(← levelsNilQH us) then pure none else
      if wkIs fe c .byteArraySizeName then do
        let w ← k.whnf depth b
        match ← rawByteLitH? w with
        | some t =>
          if ← Red.byteLitH fe then do
            let x ← Red.bytesOf t
            let r ← mkNatLitH x.size
            pure (some r)
          else pure none
        | none => pure none
      else pure none
    | .app f₂ a =>
      match ← viewE f₂ with
      | .const c us =>
        if !(← levelsNilQH us) then pure none else
        if wkIs fe c .byteArrayGetAsNatName then do
          let w₁ ← k.whnf depth a
          match ← rawByteLitH? w₁ with
          | some t => do
            let w₂ ← k.whnf depth b
            match ← rawNatIdxH? fe w₂ with
            | some i =>
              if ← Red.byteLitH fe then do
                let x ← Red.bytesOf t
                let r ← mkNatLitH (byteGetAsNat x i)
                pure (some r)
              else pure none
            | none => pure none
          | none => pure none
        else pure none
      | _ => pure none
    | _ => pure none
  | _ => pure none

/-- con-leche `reduceNatI`: `Nat.succ` of a literal, or one of the fourteen binary
operations on two literals; the FIRST argument's whnf first, the second only behind a literal; the size
refusals before and after computing, as CoreC; at any other constant the byte array operations (`reduceByteH`). -/
def reduceNatH (k : KnotH) (fe : EnvV) (depth : Nat) (e : H) : RM (Option H) := do
  match ← viewE e with
  | .app f₁ b =>
    match ← viewE f₁ with
    | .const c us =>
      if !(← levelsNilQH us) then pure none else
      if wkIs fe c .natSuccName then
        if ← natLitV fe then do
          let w ← k.whnf depth b
          match ← rawNatLitH? fe w with
          | some n => do
            let maxNatSize ← maxNatSizeH
            if natSizeBytes (n + 1) > maxNatSize then failE natNumeralTooBig
            let r ← mkNatLitH (n + 1)
            pure (some r)
          | none => pure none
        else pure none
      else reduceByteH k fe depth e
    | .app f₂ a =>
      match ← viewE f₂ with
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
                  let r ← mkNatLitH x
                  pure (some r)
                | .inr t =>
                  let r ← mkConstWk fe (if t then .boolTrueName else .boolFalseName) (← lsNil)
                  pure (some r)
            | none => pure none
          | none => pure none
        | none => reduceByteH k fe depth e
      | _ => pure none
    | _ => pure none
  | _ => pure none

/-- Is the node a literal (`Expr.isLit`)? -/
def isLitH (e : H) : RM Bool := do
  match ← viewE e with
  | .natLit _ | .strLit _ => pure true
  | _ => pure false

/-- con-leche `whnfLoopI`: `whnfCore` (full), then the literal step (a computed
literal is the answer; a `Bool` constructor goes on), then one delta unfolding; CoreC's own loop fuel. -/
def whnfLoopH (k : KnotH) (fe : EnvV) (depth : Nat) : Nat → H → RM H
  | 0, _ => throw .exhausted
  | n + 1, e => do
    let e₁ ← k.whnfCore false depth e
    match ← reduceNatH k fe depth e₁ with
    | some e₂ =>
      if ← isLitH e₂ then pure e₂ else
        whnfLoopH k fe depth n e₂
    | none =>
      match ← unfoldDefinitionH fe e₁ with
      | some e₂ => whnfLoopH k fe depth n e₂
      | none => pure e₁

def whnfBodyH (fe : EnvV) (_eager : Bool) (k : KnotH) : Nat → H → RM H :=
  fun depth e => whnfLoopH k fe depth ConLecheX86.Link.RoundBudget.ownRounds e

end ConLecheX86.Model.M3c
