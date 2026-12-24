-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.BlockShape
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

structure ClassKey where
  ind : Handle
  lvls : Handle
  ds : List Handle
  deriving Repr, Inhabited

inductive ClassSlot where
  /-- a motive; its class -/
  | motive (key : ClassKey)
  /-- a minor premise -/
  | minor (cls : Nat) (ctor : Handle) (ihs : List (Nat × Nat))
  deriving Repr, Inhabited

structure ClassRead where
  slots : List ClassSlot
  recCls : List Nat
  deriving Repr, Inhabited

def ClassRead.classes (slots : List ClassSlot) : List ClassKey :=
  slots.filterMap fun
    | .motive k => some k
    | .minor _ _ _ => none

def ClassRead.motiveSlot (slots : List ClassSlot) (c : Nat) : Option Nat :=
  let ms := (List.range slots.length).filter fun s =>
    match slots[s]? with
    | some (.motive _) => true
    | _ => false
  ms[c]?

def classOfMotiveVar (nP : Nat) (motPos : List Nat) (p : Nat) : Option Nat :=
  if nP ≤ p then motPos.findIdx? (· == p - nP) else none

def fvarHead (e : Handle) : AM σ (Option Nat) := do
  let hd ← getAppFn coreWalkFuel e
  if (← tagOf hd) == ETag.fvar then
    match ← viewFVarIdx hd with
    | none => failDanglingE
    | some p => pure (some p)
  else pure none

def classReadMinor (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Handle) :
    AM σ (Option ClassSlot) := do
  let (bs, _) ← piBinders coreWalkFuel dom
  match ← openPisAtFvarsF bs.length dom d with
  | none => pure none
  | some (fvs, concl) =>
    match ← fvarHead concl with
    | none => pure none
    | some p =>
      match classOfMotiveVar nP motPos p with
      | none => pure none
      | some c => do
        let args ← getAppArgs coreWalkFuel concl
        match args.getLast? with
        | none => pure none
        | some last => do
          let hd ← getAppFn coreWalkFuel last
          if (← tagOf hd) == ETag.const then
            match ← viewConst hd with
            | none => failDanglingE
            | some (cn, _) => do
              let ihs ← fvs.filterMapM fun x => do
                let ty ← fvarTypeD x
                let r ← piResult coreWalkFuel ty
                match ← fvarHead r with
                | none => pure none
                | some p2 =>
                  match classOfMotiveVar nP motPos p2 with
                  | none => pure none
                  | some t => do
                    let rargs ← getAppArgs coreWalkFuel r
                    match rargs.getLast? with
                    | none => pure none
                    | some a =>
                      match ← fvarHead a with
                      | none => pure none
                      | some f =>
                        if f < 2 ^ 29 then pure (if d ≤ f then some (f - d, t) else none)
                        else fail (.native "classReadMinor: a variable of the core")
              pure (some (.minor c cn ihs))
          else pure none

def classNPcOf (p : BlockShape) (fe : EnvV) (i : Handle) : AM σ Nat := do
  if p.memberNames.contains i then pure p.nP
  else
    match ← fe.find? i with
    | some (.indInfo _ caps) => pure caps.nparams
    | _ => pure 0

def classReadSlot (p : BlockShape) (fe : EnvV) (np : Nat) (motPos : List Nat) (d : Nat)
    (dom : Handle) : AM σ (Option ClassSlot) := do
  let r ← piResult coreWalkFuel dom
  if (← tagOf r) == ETag.sort then do
    let (bs, _) ← piBinders coreWalkFuel dom
    match bs.getLast? with
    | none => pure none
    | some mdom => do
      let hd ← getAppFn coreWalkFuel mdom
      if (← tagOf hd) == ETag.const then
        match ← viewConst hd with
        | none => failDanglingE
        | some (iName, us) => do
          let args ← getAppArgs coreWalkFuel mdom
          let n ← classNPcOf p fe iName
          pure (some (.motive ⟨iName, us, args.take n⟩))
      else pure none
  else classReadMinor np motPos d dom

def classReadSlots (p : BlockShape) (fe : EnvV) (np : Nat) :
    Nat → List Nat → Nat → Handle → AM σ (Option (List ClassSlot))
  | 0, _, _, _ => pure (some [])
  | n + 1, motPos, d, e => do
    if (← tagOf e) == ETag.forallE then
      match ← viewBind e with
      | none => failDanglingE
      | some (dom, body) =>
        match ← classReadSlot p fe np motPos d dom with
        | none => pure none
        | some slot => do
          let motPos' := match slot with
            | .motive _ => motPos ++ [d - np]
            | .minor _ _ _ => motPos
          let fv ← internFVarE d dom
          let b2 ← instantiate1Fast coreWalkFuel body fv 0
          match ← classReadSlots p fe np n motPos' (d + 1) b2 with
          | none => pure none
          | some rest => pure (some (slot :: rest))
    else pure none

def classReadRecCls (nP : Nat) (motPos : List Nat) : List RecShape → AM σ (Option (List Nat))
  | [] => pure (some [])
  | rc :: rest => do
    match ← openPisAtFvarsF (← addWord rc.mI 1) rc.cvR.type 0 with
    | none => pure none
    | some (_, concl) =>
      match ← fvarHead concl with
      | none => pure none
      | some p =>
        match classOfMotiveVar nP motPos p with
        | none => pure none
        | some c =>
          match ← classReadRecCls nP motPos rest with
          | none => pure none
          | some cs => pure (some (c :: cs))

def classRead (p : BlockShape) (fe : EnvV) (nP : Nat) (recs : List RecShape) :
    AM σ (Option ClassRead) := do
  match recs with
  | [] => pure none
  | rc0 :: _ =>
    match ← openPisAtFvarsF nP rc0.cvR.type 0 with
    | none => pure none
    | some (_, body) =>
      match ← classReadSlots p fe nP (rc0.rP - nP) [] nP body with
      | none => pure none
      | some slots =>
        let motPos := (List.range slots.length).filter fun s =>
          match slots[s]? with
          | some (.motive _) => true
          | _ => false
        match ← classReadRecCls nP motPos recs with
        | none => pure none
        | some recCls => pure (some ⟨slots, recCls⟩)

end ConLecheX86.Model.Ind
