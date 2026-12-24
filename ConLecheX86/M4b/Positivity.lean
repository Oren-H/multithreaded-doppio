-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.FieldTele
public import ConLecheX86.M4b.StructInstall
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

/-! ## `mentionsAnyConst`: the positivity walk's question at k names -/

def mentionsAnyGo (names : List Handle) (memo : Std.HashMap Handle Bool) :
    Nat → Handle → AM σ (Bool × Std.HashMap Handle Bool)
  | 0, _ => fail (.internal "fuel exhausted: mentionsAnyConst")
  | fuel + 1, h => do
    match ← view h with
    | .bvar _ => pure (false, memo)
    | .sort _ => pure (false, memo)
    | .natLit _ | .strLit _ => pure (false, memo)
    | .const n _ => pure (names.contains n, memo)
    | v =>
      match memo[h]? with
      | some r => pure (r, memo)
      | none => do
        let (r, m) ← match v with
          | .fvar _ ty => mentionsAnyGo names memo fuel ty
          | .app f a => do
            let (b1, m) ← mentionsAnyGo names memo fuel f
            let (b2, m2) ← mentionsAnyGo names m fuel a
            pure (b1 || b2, m2)
          | .lam ty body => do
            let (b1, m) ← mentionsAnyGo names memo fuel ty
            let (b2, m2) ← mentionsAnyGo names m fuel body
            pure (b1 || b2, m2)
          | .forallE ty body => do
            let (b1, m) ← mentionsAnyGo names memo fuel ty
            let (b2, m2) ← mentionsAnyGo names m fuel body
            pure (b1 || b2, m2)
          | .letE ty val body => do
            let (b1, m) ← mentionsAnyGo names memo fuel ty
            let (b2, m2) ← mentionsAnyGo names m fuel val
            let (b3, m3) ← mentionsAnyGo names m2 fuel body
            pure (b1 || b2 || b3, m3)
          | .proj s _ sub => do
            let (b, m) ← mentionsAnyGo names memo fuel sub
            pure (names.contains s || b, m)
          | _ => pure (false, memo)
        pure (r, m.insert h r)

def mentionsAnyConst (names : List Handle) (e : Handle) : AM σ Bool := do
  let r ← mentionsAnyGo names ∅ coreWalkFuel e
  pure r.1

def memberIdxAt? (names : List Handle) (lvls : Handle) (e : Handle) : AM σ (Option Nat) := do
  if (← tagOf e) == ETag.const then
    match ← viewConst e with
    | none => failDanglingE
    | some (n, us) =>
      if us == lvls then pure (names.findIdx? (· == n)) else pure none
  else pure none

/-! ## Closing a telescope -/

def closeTelescopeGo (i : Nat) : Nat → List Handle → Handle → AM σ Handle
  | k, [], body => abstractRangeFast coreWalkFuel body i k 0
  | k, d :: bs, body => do
    let d' ← abstractRangeFast coreWalkFuel d i k 0
    let inner ← closeTelescopeGo i (k + 1) bs body
    internForallEE d' inner

def closeTelescope (bs : List Handle) (i : Nat) (body : Handle) : AM σ Handle :=
  closeTelescopeGo i 0 bs body

/-! ## A family's telescope -/

def whnfTelescope (mode : CheckMode) (fe : EnvV) :
    Nat → Nat → Handle → List Handle → AM σ (List Handle × Handle)
  | i, n, e, out => do
    let e2 ← whnf mode fe checkFuel i e
    match ← view e2 with
    | .sort s =>
      if n == 0 then pure (out, s)
      else fail (.invalid "direct sum: type former does not reduce to a telescope                ")
    | .forallE dom body =>
      match n with
      | 0 => fail (.invalid "direct sum: type former does not reduce to a sort                 ")
      | n' + 1 => do
        let fv ← internFVarE i dom
        let b ← instantiate1Fast coreWalkFuel body fv 0
        whnfTelescope mode fe (i + 1) n' b (out ++ [dom])
    | _ =>
      if n == 0 then fail (.invalid "direct sum: type former does not reduce to a sort                 ")
      else fail (.invalid "direct sum: type former does not reduce to a telescope                ")
termination_by _ n => n

def reducedFormer (mode : CheckMode) (fe : EnvV) (cv : CValH) (n : Nat) :
    AM σ CValH := do
  let (bs, s) ← whnfTelescope mode fe 0 n cv.type []
  let srt ← internSortE s
  let ty ← closeTelescope bs 0 srt
  pure { cv with type := ty }

def familyTelescope (mode : CheckMode) (fe : EnvV) (cv : CValH) (caps : IndCapsH) :
    AM σ Handle := do
  if ← formerDefHeaded cv then do
    let cvR ← reducedFormer mode fe cv (caps.nparams + caps.nIdx)
    pure cvR.type
  else pure cv.type

def checkSpineAt (mode : CheckMode) (fe : EnvV) (d : Nat) : Handle → List Handle → AM σ Unit
  | _, [] => pure ()
  | t, a :: as => do
    if (← tagOf t) == ETag.forallE then
      match ← viewBind t with
      | none => failDanglingE
      | some (ty, body) => do
        let ta ← inferTypeCore mode fe checkFuel d a
        unless ← isDefEqCore mode fe checkFuel d ta ty do
          fail (.invalid "application type mismatch at a family's parameters")
        let b ← instantiate1Fast coreWalkFuel body a 0
        checkSpineAt mode fe d b as
    else fail (.invalid "function expected at a family's parameters")

def familyKeyCheck (mode : CheckMode) (fe : EnvV) (d : Nat) (c : Handle) (us : Handle)
    (ds : List Handle) : AM σ Unit := do
  match ← fe.find? c with
  | some (.indInfo cv caps) =>
    match ← viewLsLen us with
    | none => failDanglingLs
    | some nl =>
      if nl != cv.levelParams.length then
        fail (.invalid "incorrect number of universe levels at a family's key")
      else do
        let ty ← familyTelescope mode fe cv caps
        let t ← instLPFast coreWalkFuel cv.levelParams us ty
        checkSpineAt mode fe d t ds
  | _ => fail (.invalid "a family's key is no stored family")

def familyKeyChecks (mode : CheckMode) (fe : EnvV) (d : Nat) (us : Handle)
    (ds : List Handle) : List Handle → AM σ Unit
  | [] => pure ()
  | c :: cs => do
    familyKeyCheck mode fe d c us ds
    familyKeyChecks mode fe d us ds cs

def nestOccGo (names : List Handle) (lo hi : Nat) (memo : Std.HashMap Handle Bool) :
    Nat → Handle → AM σ (Bool × Std.HashMap Handle Bool)
  | 0, _ => fail (.internal "fuel exhausted: nestOcc")
  | fuel + 1, h => do
    match ← view h with
    | .bvar _ => pure (false, memo)
    | .sort _ => pure (false, memo)
    | .natLit _ | .strLit _ => pure (false, memo)
    | .fvar i _ => pure (decide (lo ≤ i) && decide (i < hi), memo)
    | .const n _ => pure (names.contains n, memo)
    | v =>
      match memo[h]? with
      | some r => pure (r, memo)
      | none => do
        let (r, m) ← match v with
          | .app f a => do
            let (b, m) ← nestOccGo names lo hi memo fuel f
            if b then pure (true, m) else nestOccGo names lo hi m fuel a
          | .lam ty body => do
            let (b, m) ← nestOccGo names lo hi memo fuel ty
            if b then pure (true, m) else nestOccGo names lo hi m fuel body
          | .forallE ty body => do
            let (b, m) ← nestOccGo names lo hi memo fuel ty
            if b then pure (true, m) else nestOccGo names lo hi m fuel body
          | .letE ty val body => do
            let (b, m) ← nestOccGo names lo hi memo fuel ty
            if b then pure (true, m) else do
              let (b2, m2) ← nestOccGo names lo hi m fuel val
              if b2 then pure (true, m2) else nestOccGo names lo hi m2 fuel body
          | .proj _ _ sub => nestOccGo names lo hi memo fuel sub
          | _ => pure (false, memo)
        pure (r, m.insert h r)

def nestOcc (names : List Handle) (lo hi : Nat) (e : Handle) : AM σ Bool := do
  let r ← nestOccGo names lo hi ∅ coreWalkFuel e
  pure r.1

def instPisWith : List Handle → Handle → AM σ (Option Handle)
  | [], e => pure (some e)
  | a :: args, e => do
    if (← tagOf e) == ETag.forallE then
      match ← viewBind e with
      | none => failDanglingE
      | some (_, body) => do
        let b ← instantiate1Fast coreWalkFuel body a 0
        instPisWith args b
    else pure none

/-! ## The records -/

structure NestKey where
  cname : Handle
  lvls : Handle
  ds : List Handle
  deriving BEq, Inhabited

structure NestHole where
  key : NestKey
  base : Nat
  nIdx : Nat
  deriving BEq, Inhabited

/-! ## The input-derived fuel -/

def fuelSlack : Nat := 1024

def depthGo (memo : Std.HashMap Handle Nat) : Nat → Handle → AM σ (Nat × Std.HashMap Handle Nat)
  | 0, _ => fail (.internal "fuel exhausted: depth")
  | fuel + 1, h => do
    match ← view h with
    | .bvar _ => pure (1, memo)
    | .fvar _ _ => pure (1, memo)
    | .sort _ => pure (1, memo)
    | .const _ _ => pure (1, memo)
    | .natLit _ | .strLit _ => pure (1, memo)
    | v =>
      match memo[h]? with
      | some r => pure (r, memo)
      | none => do
        let (r, m) ← match v with
          | .app f a => do
            let (d1, m) ← depthGo memo fuel f
            let (d2, m2) ← depthGo m fuel a
            pure (max d1 d2 + 1, m2)
          | .lam ty body => do
            let (d1, m) ← depthGo memo fuel ty
            let (d2, m2) ← depthGo m fuel body
            pure (max d1 d2 + 1, m2)
          | .forallE ty body => do
            let (d1, m) ← depthGo memo fuel ty
            let (d2, m2) ← depthGo m fuel body
            pure (max d1 d2 + 1, m2)
          | .letE ty val body => do
            let (d1, m) ← depthGo memo fuel ty
            let (d2, m2) ← depthGo m fuel val
            let (d3, m3) ← depthGo m2 fuel body
            pure (max (max d1 d2) d3 + 1, m3)
          | .proj _ _ x => do
            let (d, m) ← depthGo memo fuel x
            pure (d + 1, m)
          | _ => pure (1, memo)
        pure (r, m.insert h r)

def depth (e : Handle) : AM σ Nat := do
  let r ← depthGo ∅ coreWalkFuel e
  pure r.1

def whnfWalkFuel (e : Handle) : AM σ Nat := do
  let d ← depth e
  pure (d + fuelSlack)

inductive NestFieldKind where
  | ordinary
  | recursive (tgt : Nat)
  | reflexive (tgt : Nat)
  | inProgress
  | nested (refl : Bool)
  deriving DecidableEq, Repr, Inhabited

def NestFieldKind.flat : NestFieldKind → Bool
  | .ordinary | .recursive _ | .reflexive _ => true
  | _ => false

def nestKindsFlat (kss : List (List (List NestFieldKind))) : Bool :=
  kss.all (·.all (·.all NestFieldKind.flat))

structure NestCtorNf where
  ctor : Handle
  lvls : Handle
  ds : List Handle
  ty : Handle
  deriving Inhabited

structure NestCtx where
  names : List Handle
  lps : List Handle
  nP : Nat
  nIdxs : List Nat
  params : List Handle
  sort : Handle
  formers : List CValH
  lvls : Handle
  /-- container frames bounded (a flagged `Prop` block that is not
  impredicative, `BlockShape.boundedProp`): every field of a container's
  constructor at its instantiation has its sort at most the block's -/
  bound : Bool := false
  deriving Inhabited

structure NestState where
  keys : Array NestKey := #[]
  active : List NestKey := []
  ctorNfs : Array NestCtorNf := #[]
  deriving Inhabited

/-! ## Containers -/

def nestCtorEntry (C : Handle) (ci : CInfoH) :
    AM σ (Option (CValH × Nat × Nat)) := do
  match ci with
  | .ctorInfo cv nPc nF _ =>
    match ← stripPis (nPc + nF) cv.type with
    | none => pure none
    | some q => do
      let hd ← getAppFn coreWalkFuel q.2
      if (← tagOf hd) == ETag.const then
        match ← viewConst hd with
        | none => failDanglingE
        | some (n, _) => if n == C then pure (some (cv, nPc, nF)) else pure none
      else pure none
  | _ => pure none

def nestContainer (fe : EnvV) (C : Handle) :
    AM σ (Option (Nat × List (CValH × Nat))) := do
  match ← fe.find? C with
  | some (.indInfo _ caps) => do
    let cs ← caps.ctors.filterMapM fun n => do
      match ← fe.find? n with
      | some ci => nestCtorEntry C ci
      | none => pure none
    match cs with
    | [] => pure (some (caps.nparams, []))
    | c :: _ => pure (some (c.2.1, cs.map fun c => (c.1, c.2.2)))
  | _ => pure none

def nestNonValid : CheckError :=
  .invalid "nested positivity: non valid occurrence of the datatypes being declared"

def NestCtx.hiAt (ctx : NestCtx) (nf : Nat) : Nat :=
  ctx.nP + ctx.names.length + nf

def NestCtx.rootHoles (ctx : NestCtx) : List NestHole :=
  ctx.names.mapIdx fun t n =>
    { key := ⟨n, ctx.lvls, ctx.params⟩, base := ctx.nP, nIdx := ctx.nIdxs.getD t 0 }

def nestHoleAt (ctx : NestCtx) (prog : List NestHole) (i : Nat) : Option NestHole :=
  if ctx.nP ≤ i then (ctx.rootHoles ++ prog)[i - ctx.nP]? else none

/-! ## Reading a walked term back: `replaceFVars` and its four maps -/

inductive FvMap where
  | holeImg (ctx : NestCtx) (prog : List NestHole) (n : Nat)
  | keyMap (ds holes : List Handle)
  | erase
  | canon (pfvs : List Handle)

def FvMap.rank : FvMap → Nat
  | .holeImg _ _ n => n + 1
  | _ => 0

def nestKeyMap (ds holes : List Handle) (i : Nat) : Option Handle :=
  if i < ds.length then ds[i]? else holes[i - ds.length]?

mutual

def fvMapAt (f : FvMap) (i : Nat) : AM σ (Option Handle) := do
  match f with
  | .holeImg ctx prog n => nestHoleImg ctx prog n i
  | .keyMap ds holes => pure (nestKeyMap ds holes i)
  | .erase => do
    let z ← zeroLevel
    let s ← internSortE z
    let v ← internFVarE i s
    pure (some v)
  | .canon pfvs => pure pfvs[i]?
termination_by (f.rank, 0, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, FvMap.rank] at *; (try split at *) <;> (try simp_all) <;> omega)

def replaceFVarsGo (f : FvMap) (memo : Std.HashMap Handle Handle) (fuel : Nat) (h : Handle) :
    AM σ (Handle × Std.HashMap Handle Handle) := do
  match fuel with
  | 0 => fail (.internal "fuel exhausted: replaceFVars")
  | fuel + 1 =>
    match ← view h with
    | .bvar _ => pure (h, memo)
    | .sort _ => pure (h, memo)
    | .natLit _ | .strLit _ => pure (h, memo)
    | .const _ _ => pure (h, memo)
    | .fvar i _ =>
      if i < 2 ^ 29 then do
        match ← fvMapAt f i with
        | some r => pure (r, memo)
        | none => pure (h, memo)
      else fail (.native "replaceFVars: a variable of the core")
    | v =>
      match memo[h]? with
      | some r => pure (r, memo)
      | none => do
        let (r, m) ← match v with
          | .app a b => do
            let (a2, m) ← replaceFVarsGo f memo fuel a
            let (b2, m2) ← replaceFVarsGo f m fuel b
            let r ← internAppE a2 b2
            pure (r, m2)
          | .lam ty body => do
            let (t2, m) ← replaceFVarsGo f memo fuel ty
            let (b2, m2) ← replaceFVarsGo f m fuel body
            let r ← internLamE t2 b2
            pure (r, m2)
          | .forallE ty body => do
            let (t2, m) ← replaceFVarsGo f memo fuel ty
            let (b2, m2) ← replaceFVarsGo f m fuel body
            let r ← internForallEE t2 b2
            pure (r, m2)
          | .letE ty val body => do
            let (t2, m) ← replaceFVarsGo f memo fuel ty
            let (v2, m2) ← replaceFVarsGo f m fuel val
            let (b2, m3) ← replaceFVarsGo f m2 fuel body
            let r ← internLetEE t2 v2 b2
            pure (r, m3)
          | .proj s i sub => do
            let (u, m) ← replaceFVarsGo f memo fuel sub
            let r ← internProjE s i u
            pure (r, m)
          | _ => pure (h, memo)
        pure (r, m.insert h r)
termination_by (f.rank, 0, fuel)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, FvMap.rank] at *; (try split at *) <;> (try simp_all) <;> omega)

def replaceFVars (f : FvMap) (e : Handle) : AM σ Handle := do
  let r ← replaceFVarsGo f ∅ coreWalkFuel e
  pure r.1
termination_by (f.rank, 1, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, FvMap.rank] at *; (try split at *) <;> (try simp_all) <;> omega)

def nestHoleImg (ctx : NestCtx) (prog : List NestHole) (n i : Nat) :
    AM σ (Option Handle) := do
  match n with
  | 0 =>
    if ctx.nP ≤ i && i < ctx.hiAt 0 then do
      let nm := ctx.names.getD (i - ctx.nP) default
      let hd ← internConstE nm ctx.lvls
      let r ← mkAppN hd ctx.params
      pure (some r)
    else pure none
  | n + 1 =>
    if i == ctx.hiAt n then do
      let h := prog.getD n default
      let f := FvMap.holeImg ctx prog n
      let ds ← h.key.ds.mapM fun x => replaceFVars f x
      let hd ← internConstE h.key.cname h.key.lvls
      let r ← mkAppN hd ds
      pure (some r)
    else nestHoleImg ctx prog n i
termination_by (n, 2, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, FvMap.rank] at *; (try split at *) <;> (try simp_all) <;> omega)

end

/-! ## The whole-application abstraction (`replaceApps` at `nestCanonSub`) -/

def phApp? (b : Nat) : Handle → Nat → AM σ (Option (Handle × Handle))
  | e, 0 => do
    if (← tagOf e) == ETag.const then
      match ← viewConst e with
      | none => failDanglingE
      | some (c, us) => pure (some (c, us))
    else pure none
  | e, n + 1 => do
    if (← tagOf e) == ETag.app then
      match ← viewApp e with
      | none => failDanglingE
      | some (f, a) =>
        if (← tagOf a) == ETag.fvar then
          match ← viewFVarIdx a with
          | none => failDanglingE
          | some j => if j == b + n then phApp? b f n else pure none
        else pure none
    else pure none

def nestCanonSub (names : List Handle) (us : Handle) (n : Nat) (c : Handle) (v : Handle) :
    AM σ (Option Handle) := do
  if v == us then
    match names.findIdx? (· == c) with
    | none => pure none
    | some m => do
      let z ← zeroLevel
      let s ← internSortE z
      let r ← internFVarE (n + m) s
      pure (some r)
  else pure none

def appHole? (names : List Handle) (us : Handle) (b n : Nat) (e : Handle) :
    AM σ (Option Handle) := do
  match ← phApp? b e n with
  | none => pure none
  | some (c, v) => nestCanonSub names us n c v

def replaceAppsGo (names : List Handle) (us : Handle) (b n : Nat)
    (memo : Std.HashMap Handle Handle) : Nat → Handle → AM σ (Handle × Std.HashMap Handle Handle)
  | 0, _ => fail (.internal "fuel exhausted: replaceApps")
  | fuel + 1, h => do
    match ← view h with
    | .bvar _ => pure (h, memo)
    | .sort _ => pure (h, memo)
    | .natLit _ | .strLit _ => pure (h, memo)
    | .fvar _ _ => pure (h, memo)
    | .const _ _ =>
      match ← appHole? names us b n h with
      | some r => pure (r, memo)
      | none => pure (h, memo)
    | v =>
      match memo[h]? with
      | some r => pure (r, memo)
      | none => do
        let (r, m) ← match v with
          | .app a x => do
            match ← appHole? names us b n h with
            | some r => pure (r, memo)
            | none => do
              let (a2, m) ← replaceAppsGo names us b n memo fuel a
              let (x2, m2) ← replaceAppsGo names us b n m fuel x
              let r ← internAppE a2 x2
              pure (r, m2)
          | .lam t body => do
            let (t2, m) ← replaceAppsGo names us b n memo fuel t
            let (b2, m2) ← replaceAppsGo names us b n m fuel body
            let r ← internLamE t2 b2
            pure (r, m2)
          | .forallE t body => do
            let (t2, m) ← replaceAppsGo names us b n memo fuel t
            let (b2, m2) ← replaceAppsGo names us b n m fuel body
            let r ← internForallEE t2 b2
            pure (r, m2)
          | .letE t val body => do
            let (t2, m) ← replaceAppsGo names us b n memo fuel t
            let (v2, m2) ← replaceAppsGo names us b n m fuel val
            let (b2, m3) ← replaceAppsGo names us b n m2 fuel body
            let r ← internLetEE t2 v2 b2
            pure (r, m3)
          | .proj s i x => do
            let (x2, m) ← replaceAppsGo names us b n memo fuel x
            let r ← internProjE s i x2
            pure (r, m)
          | _ => pure (h, memo)
        pure (r, m.insert h r)

def replaceApps (names : List Handle) (us : Handle) (b n : Nat) (e : Handle) : AM σ Handle := do
  let r ← replaceAppsGo names us b n ∅ coreWalkFuel e
  pure r.1

def nestPhs (n : Nat) : AM σ (List Handle) :=
  (List.range n).mapM fun i => do
    let z ← zeroLevel
    let s ← internSortE z
    internFVarE i s

def nestCanonCrest (names : List Handle) (us : Handle) (n : Nat) (cty : Handle) :
    AM σ (Option Handle) := do
  let phs ← nestPhs n
  match ← instPisWith phs cty with
  | none => pure none
  | some t => do
    let r ← replaceApps names us 0 n t
    pure (some r)

def nestCrest (names : List Handle) (us : Handle) (ds holes : List Handle) (cty : Handle) :
    AM σ (Option Handle) := do
  match ← nestCanonCrest names us ds.length cty with
  | none => pure none
  | some c => do
    let r ← replaceFVars (.keyMap ds holes) c
    pure (some r)

/-! ## The container's former, and a frame's constructors -/

def nestInstType (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (hi : Nat) (key : NestKey) :
    AM σ (Nat × Handle) := do
  let (cvC, capsC) ← unwrapOr
    (match ← fe.find? key.cname with
     | some (.indInfo cv caps) => some (cv, caps)
     | _ => none)
    (.internal "nested positivity: container vanished")
  match ← viewLsLen key.lvls with
  | none => failDanglingLs
  | some nl =>
    if nl != cvC.levelParams.length then
      fail (.invalid "nested positivity: incorrect number of universe levels for a nested inductive datatype (official: incorrect number of universe levels)")
    else do
      let tyC ← familyTelescope mode fe cvC capsC
      match ← stripPis key.ds.length tyC with
      | none => fail (.invalid "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)")
      | some _ => do
        let tl ← instLPFast coreWalkFuel cvC.levelParams key.lvls tyC
        match ← instPisWith key.ds tl with
        | none => fail (.invalid "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)")
        | some ty => do
          let (bs, res) ← piBinders coreWalkFuel ty
          match ← view res with
          | .sort s => do
            if ← bs.anyM (fun b => nestOcc ctx.names ctx.nP hi b) then
              fail (.invalid "nested positivity: a container's index telescope mentions the block (official: unknown constant)")
            else do
              let o ← lvlEq? s ctx.sort
              let ok ← liftFueled "level comparison" o
              if ok then pure (bs.length, ty)
              else fail (.invalid "nested positivity: mutually inductive types must live in the same universe")
          | _ => fail (.invalid "nested positivity: invalid nested inductive datatype, its type is not a telescope ending in a sort (official: type expected)")

def nestResHead (e : Handle) : AM σ Bool := do
  let hd ← getAppFn coreWalkFuel e
  pure ((← tagOf hd) == ETag.fvar)

def nestCtorNf (ctx : NestCtx) (prog : List NestHole) (us : Handle) (ds : List Handle)
    (cv : CValH) (closed : Handle) : AM σ NestCtorNf := do
  let f := FvMap.holeImg ctx prog prog.length
  let ds2 ← ds.mapM fun x => replaceFVars f x
  let ty ← replaceFVars f closed
  pure { ctor := cv.name, lvls := us, ds := ds2, ty }

/-! ## A container frame's helpers -/

def nestGroupCtors (fe : EnvV) (nPc : Nat) :
    List Handle → List (CValH × Nat) → AM σ (List (CValH × Nat))
  | [], out => pure out
  | c :: cs, out => do
    match ← nestContainer fe c with
    | none => fail nestNonValid
    | some (nPc2, ctors) =>
      if !(nPc2 == nPc || ctors.length == 0) then
        fail (.invalid "nested positivity: number of parameters mismatch in inductive datatype declaration (a container's group)")
      else nestGroupCtors fe nPc cs (out ++ ctors)

def nestFrameSorts (mode : CheckMode) (fe : EnvV) (sort : Handle) (hi : Nat) :
    List (CValH × Nat) → List (List NestFieldKind × Handle) → AM σ Unit
  | c :: cs, o :: os => do
    let xq ← unwrapOr (← openPisAtFvarsF c.2 o.2 hi)
      (.internal "nested positivity: a walked constructor's fields")
    checkStructFieldSortsI mode fe false false sort hi xq.1 [] c.2
    nestFrameSorts mode fe sort hi cs os
  | _, _ => pure ()

def nestBlockOf (fe : EnvV) (C : Handle) : AM σ (List Handle) := do
  match ← fe.find? C with
  | some (.indInfo _ caps) => pure caps.all
  | _ => pure []

def nestFrameMates (fe : EnvV) (C : Handle) : AM σ (List Handle) := do
  let rec go : List Handle → List Handle → List Handle
    | [], out => out
    | n :: ns, out =>
      if n == C || out.contains n then go ns out else go ns (out ++ [n])
  pure (go (← nestBlockOf fe C) [])

def nestGrowGroup (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (hi : Nat) (us : Handle)
    (ds : List Handle) : List Handle → List (Handle × Handle) → AM σ (List (Handle × Handle))
  | [], grp => pure grp
  | c :: cs, grp => do
    let (_, cty) ← nestInstType mode fe ctx hi ⟨c, us, ds⟩
    nestGrowGroup mode fe ctx hi us ds cs (grp ++ [(c, cty)])

def nestAcceptGroup (us : Handle) (ds : List Handle) :
    List (Handle × Handle) → Array NestKey → Array NestKey
  | [], keys => keys
  | (c, _) :: grp, keys =>
    let k : NestKey := ⟨c, us, ds⟩
    if keys.contains k then nestAcceptGroup us ds grp keys
    else nestAcceptGroup us ds grp (keys.push k)

def nestWalkStack (ctx : NestCtx) (prog : List NestHole) (ds : List Handle) :
    AM σ (List NestHole) := do
  let closed ← ds.allM fun x => do
    let b ← fvarB coreWalkFuel x
    pure (decide (b ≤ ctx.hiAt 0))
  if closed then pure [] else pure prog

mutual

def nestFields (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (fuel : Nat)
    (prog : List NestHole) (base nF j : Nat) (cur : Handle) (ns : NestState)
    (ks : List NestFieldKind) (nds : List Handle) :
    AM σ (List NestFieldKind × List Handle × Handle × NestState) := do
  match nF with
  | 0 => pure (ks, nds, cur, ns)
  | nF + 1 =>
    if (← tagOf cur) == ETag.forallE then
      match ← viewBind cur with
      | none => failDanglingE
      | some (a, b) => do
        let (k, nd, ns2) ← nestPos mode fe ctx fuel prog (base + j) 0 a ns
        let fv ← internFVarE (base + j) a
        let b2 ← instantiate1Fast coreWalkFuel b fv 0
        nestFields mode fe ctx fuel prog base nF (j + 1) b2 ns2 (ks ++ [k]) (nds ++ [nd])
    else
      fail (.invalid "nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)")
termination_by (0, fuel, 1, nF)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def] at *; (try split at *) <;> (try simp_all) <;> omega)

def nestCtors (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (root : Bool) (fuel : Nat)
    (prog : List NestHole) (hi : Nat) (us : Handle) (ds : List Handle) (names : List Handle)
    (holes : List Handle) (cs : List (CValH × Nat)) (ns : NestState)
    (outs : List (List NestFieldKind × Handle)) :
    AM σ (List (List NestFieldKind × Handle) × NestState) := do
  match cs with
  | [] => pure (outs, ns)
  | (cv, nF) :: cs' =>
    if !nameNodup cv.levelParams then
      fail (.invalid "nested positivity: invalid nested inductive datatype, its constructor has a duplicate universe level parameter (official: duplicate universe level parameter)")
    else do
      let cty ← instLPFast coreWalkFuel cv.levelParams us cv.type
      match ← nestCrest names us ds holes cty with
      | none => fail (.invalid "nested positivity: invalid nested inductive datatype, its constructor type does not bind the parameters (official: ill-formed constructor)")
      | some crest => do
        let ty ← inferTypeCore mode fe checkFuel hi crest
        let _ ← ensureSortCore mode fe checkFuel hi ty
        let (ks, nds, cur, ns2) ←
          if _h : root = true then do
            let fuelC ← whnfWalkFuel crest
            nestFields mode fe ctx fuelC prog hi nF 0 crest ns [] []
          else nestFields mode fe ctx fuel prog hi nF 0 crest ns [] []
        let closed ← closeTelescope nds hi cur
        let u4 ← (List.range nF).anyM fun i =>
          if (ks[i]?.map (· == .ordinary)).getD true then pure false
          else structUsedLater closed 0 i
        if u4 then
          fail (.invalid "nested positivity: non valid occurrence of the datatypes being declared (a later field or the result depends on a recursive or nested field)")
        else do
          let resOk ← do
            if ← nestResHead cur then do
              let args ← getAppArgs coreWalkFuel cur
              let occ ← args.anyM fun x => nestOcc ctx.names ctx.nP hi x
              pure !occ
            else pure false
          if !resOk then
            fail (.invalid "nested positivity: invalid return type — a constructor's result index mentions the block")
          else do
            let nf ← nestCtorNf ctx prog us ds cv closed
            let ns3 := { ns2 with ctorNfs := ns2.ctorNfs.push nf }
            nestCtors mode fe ctx root fuel prog hi us ds names holes cs' ns3 (outs ++ [(ks, closed)])
termination_by (if root then 1 else 0, fuel, 2, cs.length)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def] at *; (try split at *) <;> (try simp_all) <;> omega)

def nestFrame (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (fuel : Nat)
    (prog : List NestHole) (hi : Nat) (us : Handle) (ds : List Handle) (nPc : Nat)
    (grp : List (Handle × Handle)) (ns : NestState) : AM σ NestState := do
  familyKeyChecks mode fe hi us ds (grp.map (·.1))
  let fr ← grp.mapM fun (c, ty) => do
    let (bs, _) ← piBinders coreWalkFuel ty
    pure ({ key := ⟨c, us, ds⟩, base := hi, nIdx := bs.length } : NestHole)
  let prog2 := prog ++ fr
  let names := grp.map (·.1)
  let ctors ← nestGroupCtors fe nPc names []
  let holes ← grp.zipIdx.mapM fun ((_, ty), i) => internFVarE (hi + i) ty
  let (outs, ns2) ← nestCtors mode fe ctx false fuel prog2 (hi + grp.length) us ds names
    holes ctors ns []
  if ctx.bound then nestFrameSorts mode fe ctx.sort (hi + grp.length) ctors outs
  pure ns2
termination_by (0, fuel, 3, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def] at *; (try split at *) <;> (try simp_all) <;> omega)

def nestContNew (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (fuel : Nat)
    (prog : List NestHole) (kb : Nat) (n : Handle) (us : Handle) (ds : List Handle)
    (nPc : Nat) (cty : Handle) (ns : NestState) : AM σ (NestFieldKind × NestState) := do
  let wp ← nestWalkStack ctx prog ds
  let mates ← nestFrameMates fe n
  let hw := ctx.hiAt wp.length
  let grp ← nestGrowGroup mode fe ctx hw us ds mates [(n, cty)]
  let act := ns.active
  let active := grp.map (fun (c, _) => (⟨c, us, ds⟩ : NestKey)) ++ ns.active
  let ns1 : NestState := { keys := ns.keys, active, ctorNfs := ns.ctorNfs }
  let ns2 ← nestFrame mode fe ctx fuel wp hw us ds nPc grp ns1
  let closed ← ds.allM fun x => do
    let b ← fvarB coreWalkFuel x
    pure (decide (b ≤ ctx.hiAt 0))
  let keys := if closed then nestAcceptGroup us ds grp ns2.keys else ns2.keys
  pure (.nested (kb != 0), { keys, active := act, ctorNfs := ns2.ctorNfs })
termination_by (0, fuel, 4, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def] at *; (try split at *) <;> (try simp_all) <;> omega)

def nestContKey (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (fuel : Nat)
    (prog : List NestHole) (kb : Nat) (n : Handle) (us : Handle) (ds : List Handle)
    (nPc : Nat) (cty : Handle) (ns : NestState) : AM σ (NestFieldKind × NestState) := do
  let key : NestKey := ⟨n, us, ds⟩
  if ns.active.contains key then
    fail (.invalid "nested positivity: non valid occurrence of the datatypes being declared (an instantiation in progress, reached through reduction)")
  else do
    let closed ← ds.allM fun x => do
      let b ← fvarB coreWalkFuel x
      pure (decide (b ≤ ctx.hiAt 0))
    if closed && ns.keys.contains key then pure (.nested (kb != 0), ns)
    else nestContNew mode fe ctx fuel prog kb n us ds nPc cty ns
termination_by (0, fuel, 5, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def] at *; (try split at *) <;> (try simp_all) <;> omega)

def nestCont (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (fuel : Nat)
    (prog : List NestHole) (kb : Nat) (n : Handle) (us : Handle) (args : List Handle)
    (ns : NestState) : AM σ (NestFieldKind × NestState) := do
  match ← nestContainer fe n with
  | none => fail nestNonValid
  | some (nPc, _) =>
    let hp := ctx.hiAt prog.length
    if args.length < nPc then fail nestNonValid
    else do
      let idx := args.drop nPc
      if ← idx.anyM (fun x => nestOcc ctx.names ctx.nP hp x) then fail nestNonValid
      else do
        let q ← pinQuot
        if n == q then fail nestNonValid
        else do
          let ds := args.take nPc
          let pc ← ds.allM fun x => do
            let bb ← bvarB coreWalkFuel x
            if bb != 0 then pure false
            else do
              let fb ← fvarB coreWalkFuel x
              pure (decide (fb ≤ hp))
          if !pc then
            fail (.invalid "nested positivity: nested inductive datatypes parameters cannot contain local variables")
          else do
            let (nI, cty) ← nestInstType mode fe ctx hp ⟨n, us, ds⟩
            if args.length != nPc + nI then
              fail (.invalid "nested positivity: type expected (a container instance that is not fully applied)")
            else nestContKey mode fe ctx fuel prog kb n us ds nPc cty ns
termination_by (0, fuel, 6, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def] at *; (try split at *) <;> (try simp_all) <;> omega)

def nestPos (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (fuel : Nat)
    (prog : List NestHole) (dep kb : Nat) (e : Handle) (ns : NestState) :
    AM σ (NestFieldKind × Handle × NestState) := do
  match fuel with
  | 0 => fail (.notImplemented "nested positivity: fuel")
  | fuel + 1 =>
    let hi := ctx.hiAt prog.length
    let w ← whnf mode fe checkFuel dep e
    if !(← nestOcc ctx.names ctx.nP hi w) then
      if ← nestOcc ctx.names ctx.nP hi e then pure (.ordinary, w, ns)
      else pure (.ordinary, e, ns)
    else if (← tagOf w) == ETag.forallE then
      match ← viewBind w with
      | none => failDanglingE
      | some (a, b) =>
        if ← nestOcc ctx.names ctx.nP hi a then
          fail (.invalid "nested positivity: non positive occurrence of the datatypes being declared")
        else do
          let fv ← internFVarE dep a
          let b2 ← instantiate1Fast coreWalkFuel b fv 0
          let (k, nb, ns2) ← nestPos mode fe ctx fuel prog (dep + 1) (kb + 1) b2 ns
          let nb2 ← abstract1Fast coreWalkFuel nb dep 0
          let r ← internForallEE a nb2
          pure (k, r, ns2)
    else do
      let args ← getAppArgs coreWalkFuel w
      let hd ← getAppFn coreWalkFuel w
      match ← view hd with
      | .fvar i _ =>
        match nestHoleAt ctx prog i with
        | none => fail nestNonValid
        | some h =>
          if ← args.anyM (fun x => nestOcc ctx.names ctx.nP hi x) then fail nestNonValid
          else if args.length == h.nIdx then
            let k : NestFieldKind :=
              if i < ctx.hiAt 0 then
                (if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP))
              else .inProgress
            pure (k, w, ns)
          else fail nestNonValid
      | .const n us =>
        if ctx.names.contains n then fail nestNonValid
        else do
          let (k, ns2) ← nestCont mode fe ctx fuel prog kb n us args ns
          pure (k, w, ns2)
      | _ => fail nestNonValid
termination_by (0, fuel, 0, 0)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def] at *; (try split at *) <;> (try simp_all) <;> omega)

end

/-! ## The member holes and the root frame's crest -/

def nestHoles (ctx : NestCtx) : AM σ (Option (List Handle)) :=
  let rec go : Nat → List Handle → List Handle → AM σ (Option (List Handle))
    | _, [], out => pure (some out)
    | mm, _ :: ns, out =>
      match ctx.formers[mm]? with
      | some cv => do
        match ← instPisWith ctx.params cv.type with
        | none => pure none
        | some t => do
          let v ← internFVarE (ctx.nP + mm) t
          go (mm + 1) ns (out ++ [v])
      | none => pure none
  go 0 ctx.names []

def nestRootCanon (ctx : NestCtx) (cv : CValH) : AM σ (Option Handle) := do
  let t ← instLPFast coreWalkFuel cv.levelParams ctx.lvls cv.type
  nestCanonCrest ctx.names ctx.lvls ctx.nP t

def piDomsOcc (names : List Handle) (lo hi : Nat) : Nat → Handle → AM σ Bool
  | 0, _ => pure false
  | n + 1, e => do
    if (← tagOf e) == ETag.forallE then
      match ← viewBind e with
      | none => failDanglingE
      | some (d, b) =>
        if ← nestOcc names lo hi d then pure true
        else piDomsOcc names lo hi n b
    else pure false

def nestUniformOk (ctx : NestCtx) (cv : CValH) : AM σ Bool := do
  if ← piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP cv.type then pure false
  else
    match ← nestRootCanon ctx cv with
    | none => pure false
    | some crest => do
      let occ ← nestOcc ctx.names 0 0 crest
      pure !occ

def nestUniform (ctx : NestCtx) : List (List (CValH × Nat)) → AM σ Unit
  | [] => pure ()
  | cs :: ctorss => do
    if ← cs.allM (fun c => nestUniformOk ctx c.1) then nestUniform ctx ctorss
    else fail (.invalid "invalid occurrence of a datatype being declared in the type of : it must be applied to the parameters and universe levels of the mutual declaration")

/-! ## The root frame and the seeds -/

def nestRoot (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle) :
    List (List (CValH × Nat)) → NestState → List (List (List NestFieldKind × Handle)) →
    AM σ (List (List (List NestFieldKind × Handle)) × NestState)
  | [], ns, outs => pure (outs, ns)
  | cs :: ctorss, ns, outs => do
    let (o, ns2) ← nestCtors mode fe ctx true 0 [] (ctx.hiAt 0) ctx.lvls ctx.params
      ctx.names holes cs ns []
    nestRoot mode fe ctx holes ctorss ns2 (outs ++ [o])

def nestSeedOf (ctx : NestCtx) (holes : List Handle) (I : Handle) (us : Handle)
    (ds : List Handle) (nPc : Nat) : AM σ (NestKey × Nat) := do
  let ds2 ← ds.mapM fun x => do
    let y ← replaceApps ctx.names ctx.lvls 0 ctx.nP x
    replaceFVars (.keyMap ctx.params holes) y
  pure (⟨I, us, ds2⟩, nPc)

def nestSeeds (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) :
    List (NestKey × Nat) → NestState → AM σ NestState
  | [], ns => pure ns
  | (key, nPc) :: seeds, ns => do
    let f ← key.ds.foldlM (fun a d => do
      let w ← whnfWalkFuel d
      pure (max a w)) fuelSlack
    let (_, cty) ← nestInstType mode fe ctx (ctx.hiAt 0) key
    let (_, ns2) ← nestContKey mode fe ctx f [] 0 key.cname key.lvls key.ds nPc cty ns
    nestSeeds mode fe ctx seeds ns2

end ConLecheX86.Model.Ind
