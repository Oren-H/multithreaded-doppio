module

public meta import Lean

public section

open Lean Elab Command Meta

namespace ConLecheX86.F2Copy

/-- The copy's name: the user-level name (a private prefix dropped) with `sfx` appended to its last string
component. -/
meta def copyName (sfx : String) (n : Name) : Name :=
  let n := (privateToUserName? n).getD n
  match n with
  | .str p s => .str p (s ++ sfx)
  | .num p i => .num (.str p sfx) i
  | .anonymous => .str .anonymous sfx

meta def copyNameP (sfx : String) (n : Name) : Name :=
  let tag := match privatePrefix? n with
    | some p =>
      let cs := (p.components.drop 1).dropLast.map toString
      "_".intercalate (if cs.head? == some "ConLecheX86" then cs.drop 1 else cs)
    | none => ""
  let s2 := sfx ++ "_" ++ tag
  match (privateToUserName? n).getD n with
  | .str p s => .str p (s ++ s2)
  | .num p i => .num (.str p s2) i
  | .anonymous => .str .anonymous s2

meta def mentions (σ : Std.HashMap Name Name) (e : Expr) : Bool :=
  (e.find? fun x => match x with | .const n _ => σ.contains n | _ => false).isSome

meta partial def rep (σ : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => (σ.get? n).map (Expr.const · us)
    | .proj s i y => (σ.get? s).map fun s' => .proj s' i (rep σ y)
    | _ => none

abbrev PosRows := Std.HashMap Name (Nat × Expr × List Name)

/-- `c'` applied to `args` with `L` put at position `k`; fewer than `k` arguments: the missing ones are
abstracted over the target's own binder types (a lambda, applied and head-reduced: no new redex stays). -/
meta def insertParam (c' : Name) (us : List Level) (k : Nat) (ty : Expr) (lps : List Name) (L : Expr)
    (args : Array Expr) : Expr :=
  if k ≤ args.size then
    mkAppN (mkAppN (.const c' us) (args.extract 0 k) |>.app L) (args.extract k args.size)
  else
    let t := ty.instantiateLevelParams lps us
    let rec go (t : Expr) (i : Nat) : Expr := match i, t with
      | 0, _ => mkAppN (.const c' us) ((Array.range k).reverse.map Expr.bvar) |>.app L
      | i + 1, .forallE n d t' bi => .lam n d (go t' i) bi
      | _, _ => .const c' us
    (mkAppN (go t k) args).headBeta

/-- `rep` with a PARAMETER: a constant of `P` (its copy takes the parameter `L` first) becomes its copy applied to
`L`; a constant of `Q` (a parameter row at position `k > 0`) gets `L` as its argument `k`; every other constant of
`σ` becomes its copy. -/
meta partial def repP (σ : Std.HashMap Name Name) (P : Std.HashSet Name) (L : Expr) (e : Expr)
    (Q : PosRows := {}) : Expr :=
  e.replace fun x => match x with
    | .const n us =>
      match Q.get? n, σ.get? n with
      | some (k, ty, lps), some n' => if k == 0 then some (mkApp (.const n' us) L) else some (insertParam n' us k ty lps L #[])
      | _, _ =>
        if P.contains n then (σ.get? n).map fun n' => mkApp (.const n' us) L
        else (σ.get? n).map (Expr.const · us)
    | .app .. => match x.getAppFn with
      | .const n us => match Q.get? n, σ.get? n with
        | some (k, ty, lps), some n' =>
          if k == 0 then none
          else some (insertParam n' us k ty lps L (x.getAppArgs.map fun a => repP σ P L a Q))
        | _, _ => none
      | _ => none
    | .proj s i y => (σ.get? s).map fun s' => .proj s' i (repP σ P L y Q)
    | _ => none

meta def posRows (env : Environment) (rows : Array (Name × Name)) (pty : Expr) : PosRows := Id.run do
  let rec dom (e : Expr) : Nat → Option Expr
    | 0 => match e with | .forallE _ d _ _ => some d | _ => none
    | i + 1 => match e with | .forallE _ _ t _ => dom t i | _ => none
  let rec firstP (e : Expr) (i : Nat) : Nat → Option Nat
    | 0 => none
    | fuel + 1 => match e with
      | .forallE _ d t _ => if d == pty then some i else firstP t (i + 1) fuel
      | _ => none
  let rec arity (e : Expr) : Nat → Nat
    | 0 => 0
    | fuel + 1 => match e with | .forallE _ _ t _ => arity t fuel + 1 | _ => 0
  let mut Q : PosRows := {}
  for (a, b) in rows do
    match env.find? a, env.find? b with
    | some ca, some cb =>
      if let some k := firstP cb.type 0 12 then
        if dom ca.type k != some pty && arity cb.type 4096 == arity ca.type 4096 + 1 then
          Q := Q.insert a (k, cb.type, cb.levelParams)
    | _, _ => pure ()
  return Q

meta def mentionsS (P : Std.HashSet Name) (e : Expr) : Bool :=
  (e.find? fun x => match x with | .const n _ => P.contains n | _ => false).isSome

/-- The image of a type and a value: with `isP`, both abstracted over a new outermost parameter of type `pty`
(`∀ L, …`, `fun L => …`), every constant of `P` applied to it. -/
meta def imageP (σ : Std.HashMap Name Name) (P : Std.HashSet Name) (pty : Expr) (isP : Bool) (ty val : Expr)
    (Q : PosRows := {}) : MetaM (Expr × Expr) := do
  if isP then
    withLocalDeclD `L pty fun L => do
      let t := repP σ P L ty Q
      let v := repP σ P L val Q
      return (← mkForallFVars #[L] t, ← mkLambdaFVars #[L] v)
  else return (rep σ ty, rep σ val)

meta def underCopied (σ : Std.HashMap Name Name) (n : Name) : Option Name :=
  let rec go : Name → List String → Option Name
    | .anonymous, _ => none
    | p@(.str q s), acc => match σ.get? p with
      | some p' => if acc.isEmpty then none else some (acc.foldl (fun r x => .str r x) p')
      | none => go q (s :: acc)
    | .num q _, acc => go q acc
  go n []

/-- Whether a proper prefix of `n`'s user-level name is in `D` (an equation lemma, matcher or other constant
generated under a definition that has a HAND form: its image would speak about the hand form's own body). -/
meta def underHand (D : Std.HashSet Name) (n : Name) : Bool :=
  let rec go : Name → Bool
    | .anonymous => false
    | p@(.str q _) => D.contains p || go q
    | .num q _ => go q
  match (privateToUserName? n).getD n with
  | .str q _ => go q
  | .num q _ => go q
  | .anonymous => false

/-- One row of the report. -/
meta structure Row where
  name : Name
  module : Name
  kind : String
  outcome : String
  note : String := ""
  ms : Nat := 0

meta def firstLine (s : String) : String :=
  let l := (s.splitOn "\n").headD ""
  if l.length > 200 then (l.take 200).toString else l

meta def checkFloor : Nat := 2000000
meta def checkFactor : Nat := 4

meta def checkIn (env : Environment) (bound : Nat) (decl : Declaration) :
    CoreM (Except Kernel.Exception Environment × Nat) := do
  let depth := (← read).maxRecDepth
  let t ← IO.asTask (prio := .dedicated) do
    let h0 ← IO.getNumHeartbeats
    let r ← IO.lazyPure fun _ => env.addDeclCore bound.toUSize depth.toUSize decl none
    let h1 ← IO.getNumHeartbeats
    return (r, h1 - h0)
  IO.ofExcept t.get

meta def tryAdd (K : IO.Ref Environment) (decl : Declaration) (expose : Bool) (rec? : Option Declaration := none) :
    CoreM (Option String) := do
  let limit := (← read).maxHeartbeats
  let capped := fun (b : Nat) => if limit == 0 then b else min limit b
  let answer := fun (env : Environment) => do match rec? with
    | none => pure (← checkIn env limit decl).1
    | some rec => do
      let first := capped checkFloor
      let (r, _) ← checkIn env first decl
      if r matches .error .deterministicTimeout then
        let (_, h) ← checkIn env limit rec
        let b := capped (checkFactor * h)
        if b > first then pure (← checkIn env b decl).1 else pure r
      else pure r
  let r ← match ← answer (← K.get) with
    | .error (.unknownConstant ..) => answer (← getEnv)
    | r => pure r
  match r with
  | .ok env =>
    K.set env
    withOptions (fun o => maxHeartbeats.set o 0) (addDecl decl (forceExpose := expose)); return none
  | .error (.appTypeMismatch ..) => return some "(kernel) application type mismatch"
  | .error ke =>
    if ke matches .deterministicTimeout then
      logInfo m!"the kernel's check of {decl.getNames} is far over the cost of the record's own declaration: refused"
    return some (firstLine (← (ke.toMessageData (← getOptions)).toString))

meta def copyAttrs (src dst : Name) : CoreM Unit := do
  let r ← getReducibilityStatus src
  if !(r matches .semireducible) then setReducibilityStatus dst r
  if let some prio ← Meta.getInstancePriority? src then
    (Meta.addInstance dst .global prio).run'

meta def pairBudget : Nat := 200000

meta def boundedDefEq (a b : Expr) (budget : Nat := pairBudget) : MetaM (Option Bool) :=
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) <|
      withCurrHeartbeats <|
        (try (some <$> withTransparency .default (isDefEq a b)) catch _ => pure (some false)))
    fun e => pure (if e.isMaxHeartbeat then none else some false)

meta def pushAt (m : Std.HashMap Name (Array Name)) (k v : Name) : Std.HashMap Name (Array Name) :=
  let a := m.getD k #[]
  let m := m.erase k
  m.insert k (a.push v)

/-- The base map's theorem pairs are taken only when the target's type is the σ-image of the source's type
(definitional equality at reducible transparency is NOT used: the types must agree after `instantiateMVars` up to
`==`, or the kernel's `isDefEq` at default transparency in `MetaM`). Returns the pairs kept and the ones refused. -/
meta def checkPairs (σ : Std.HashMap Name Name) (pairs : Array (Name × Name)) :
    MetaM (Array (Name × Name) × Array (Name × Name × String)) := do
  let env ← getEnv
  let mut ok := #[]
  let mut bad := #[]
  for (a, b) in pairs do
    match env.find? a, env.find? b with
    | some ca, some cb =>
      if ca.levelParams.length != cb.levelParams.length then
        bad := bad.push (a, b, "universe parameters differ"); continue
      let ta := rep σ (ca.type.instantiateLevelParams ca.levelParams (cb.levelParams.map Level.param))
      if ta == cb.type then ok := ok.push (a, b)
      else
        match ← boundedDefEq ta cb.type with
        | some true => ok := ok.push (a, b)
        | some false => bad := bad.push (a, b, "the target's type is not the sigma-image of the source's")
        | none => bad := bad.push (a, b, s!"isDefEq budget exceeded ({pairBudget} heartbeats)")
    | none, _ => bad := bad.push (a, b, "source missing")
    | _, none => bad := bad.push (a, b, "target missing")
  return (ok, bad)

/-- The constants that each constant of `mods` names in its type and value, added to `D`; read on several threads. -/
meta def usesOf (env : Environment) (mods : Array Name) (D : Std.HashMap Name NameSet) : Std.HashMap Name NameSet := Id.run do
  let mut ns : Array Name := #[]
  for m in mods do
    if let some idx := env.getModuleIdx? m then
      for n in env.header.moduleData[idx.toNat]!.constNames do
        if !D.contains n then ns := ns.push n
  let all := ns
  let k := all.size / 32 + 1
  let ts := (Array.range 32).map fun i => Task.spawn fun _ =>
    (all.extract (i * k) ((i + 1) * k)).filterMap fun n => (env.find? n).map fun c => (n, c.getUsedConstantsAsSet)
  let mut D := D
  for t in ts do
    for (n, u) in t.get do D := D.insert n u
  return D

/-- The constants of `mods` in an order in which every constant comes after the constants of `mods` it names
(depth first; the module's own list is not such an order: a function compiled by well-founded recursion is listed
before its `_unary`). `D` holds, for the constants walked before, the constants each one names in its type and value; it is
returned with those of this walk added, so that no constant is read twice in one pass. Of the constants a constant names only
those still to visit are walked; they are selected by compiled code (`NameSet.filter` over `NameHashSet.contains`). -/
meta def topoD (env : Environment) (mods : Array Name) (extra : Std.HashMap Name (Array Name))
    (D : Std.HashMap Name NameSet) : Array (Name × Name) × Std.HashMap Name NameSet := Id.run do
  let mut D := usesOf env mods D
  let mut home : Std.HashMap Name Name := {}
  let mut todo : NameHashSet := {}
  let mut roots : Array Name := #[]
  for m in mods do
    if let some idx := env.getModuleIdx? m then
      for n in env.header.moduleData[idx.toNat]!.constNames do
        home := home.insert n m
        todo := todo.insert n
        roots := roots.push n
  let mut ord : Array (Name × Name) := #[]
  let mut stack : Array (Name × Name × List Name) := #[(.anonymous, .anonymous, roots.toList)]
  while stack.size > 0 do
    let (n, m, ds) := stack.back!
    match ds with
    | [] =>
      stack := stack.pop
      if stack.size > 0 then ord := ord.push (n, m)
    | d :: ds =>
      stack := stack.pop.push (n, m, ds)
      if todo.contains d then
        todo := todo.erase d
        if let (some md, some ci) := (home.get? d, env.find? d) then
          let used ← match D.get? d with
            | some u => pure u
            | none => do
              let u := ci.getUsedConstantsAsSet
              D := D.insert d u
              pure u
          let left : NameSet → List Name := fun u => (u.filter (NameHashSet.contains todo)).toList
          let deps : List Name := match ci with
            | .inductInfo iv =>
              let own := iv.all.flatMap fun j => match env.find? j with | some (.inductInfo jv) => jv.ctors | _ => []
              (left used).filter (!own.contains ·) ++ iv.ctors.flatMap fun c => match env.find? c with
                | some cc => cc.type.getUsedConstants.toList | none => []
            | _ => left used
          stack := stack.push (d, md, deps ++ (extra.getD d #[]).toList)
  let mut done : Std.HashSet Name := {}
  let mut out : Array (Name × Name) := #[]
  for (n, m) in ord do
    let ind? := match env.find? n with
      | some (.ctorInfo c) => some c.induct
      | some (.recInfo r) => r.all.head?
      | _ => none
    if let some i := ind? then
      if !done.contains i then
        if let some mi := home.get? i then
          out := out.push (i, mi); done := done.insert i
    if !done.contains n then
      out := out.push (n, m); done := done.insert n
  return (out, D)

/-- Whether the constants `u` that a definition or a theorem names in its type and value contain none of `s`. Compiled code
throughout. (`u` also has the structures of its projections, which `mentions` does not count: `false` decides nothing, `true`
says that `mentions`, `mentionsS` and a search for a constant of `s` find nothing.) -/
meta def namesNone (u : NameSet) (s : NameHashSet) : Bool := (u.filter (NameHashSet.contains s)).isEmpty

/-- The modules of the environment that are one of `ms` or import one of them (through any chain). The
environment's module list is in import order, so one pass suffices. -/
meta def importersOf (env : Environment) (ms : Array Name) : Std.HashSet Name := Id.run do
  let names := env.header.moduleNames
  let mut res : Std.HashSet Name := ms.foldl (fun acc m => acc.insert m) {}
  for i in [0:names.size] do
    let m := names[i]!
    if res.contains m then continue
    if env.header.moduleData[i]!.imports.any (fun im => res.contains im.module) then res := res.insert m
  return res

/-- THE SCOPE: every module of the environment that is a module of a root of the map or imports one,
in import order, except the second form's own modules (`exclude`, by name prefix). No module list is given: a
constant can name a root only if its module imports the root's module. -/
meta def scopeMods (env : Environment) (roots : Array Name) (exclude : Array Name) : Array Name :=
  let rootMods := roots.filterMap fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let imp := importersOf env rootMods
  env.header.moduleNames.filter fun m => imp.contains m && !(exclude.any fun p => p.isPrefixOf m)

/-- The constants a constant's MEANING rests on: the type of every constant, the value of a
definition (not the proof of a theorem), the constructors' types of an inductive type. -/
meta def edgesOf (env : Environment) (ci : ConstantInfo) : Array Name :=
  match ci with
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .opaqueInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo iv => iv.ctors.foldl (fun acc c => match env.find? c with
      | some cc => acc ++ cc.type.getUsedConstants | none => acc) iv.type.getUsedConstants
  | _ => ci.type.getUsedConstants

/-- Copy the constants of `mods` (in this order) under the base map `defs` (definitions, taken as given) and
`thms` (theorem pairs, checked by `checkPairs`), and returns the report rows. Adds nothing but the copies to the
environment; with `emit` it prints the log lines (a measurement). -/
meta def run (mods : Array Name) (defs : Array (Name × Name)) (thms : Array (Name × Name)) (sfx : String)
    (prior : Array Name := #[]) (forbid : Array Name := #[])
    (pmap : Array (Name × Name) := #[]) (pty : Expr := .sort 0) (pdef : Expr := .sort 0)
    (allow : Array (Name × Name) := #[]) (defer : Array Name := #[]) (emit : Bool := false) :
    CoreM (Array Row) := do
  let mut σ : Std.HashMap Name Name := {}
  for (a, b) in defs do σ := σ.insert a b
  let mut P : Std.HashSet Name := {}
  for (a, b) in pmap do σ := σ.insert a b; P := P.insert a
  let handDom : Std.HashSet Name := (defs ++ pmap).foldl (fun acc (a, _) => acc.insert a) {}
  let mut origin : Std.HashMap Name String := {}
  let mut added : Array (Name × Name × String × String) := #[]
  let K ← IO.mkRef (← getEnv)
  let mut rows : Array Row := #[]
  let mut Q : PosRows := {}
  let mut thmsQ : Std.HashSet Name := {}
  if pmap.size > 0 then
    let env0 ← getEnv
    Q := posRows env0 defs pty
    for (a, _) in Q.toList do P := P.insert a
    for (a, b) in thms do
      let Qa := posRows env0 #[(a, b)] pty
      let some (k, tyb, lps) := Qa.get? a | continue
      let some ca := env0.find? a | continue
      let some cb := env0.find? b | continue
      if ca.levelParams.length != lps.length then continue
      let ta := ca.type.instantiateLevelParams ca.levelParams (lps.map Level.param)
      let same ← (do
        withLocalDeclD `L pty fun L => do
          let t := repP σ (P.insert a) L ta (Q.insert a (k, tyb, lps))
          Meta.forallBoundedTelescope t (some k) fun xs r => do
            if xs.size != k then return false
            if ← xs.anyM (fun x => do return (← inferType x).containsFVar L.fvarId!) then return false
            let e ← Meta.mkForallFVars (xs.push L) r
            if e == cb.type then return true
            return (← boundedDefEq e cb.type) == some true : MetaM Bool).run'
      if same then
        σ := σ.insert a b; P := P.insert a; Q := Q.insert a (k, tyb, lps); thmsQ := thmsQ.insert a
        origin := origin.insert a "pair"
    for (a, (k, _, _)) in Q.toList do
      rows := rows.push { name := a, module := .anonymous, kind := "base", outcome := "param-row", note := s!"{(σ.get? a).getD .anonymous} takes L at {k}" }
  let (ok, bad) ← (checkPairs σ (thms.filter fun (a, _) => !thmsQ.contains a)).run'
  for (a, b) in ok do σ := σ.insert a b; origin := origin.insert a "pair"
  for (a, b, why) in bad do
    if (← getEnv).contains a && (← getEnv).contains b then
      σ := σ.insert a b; origin := origin.insert a "loose"
      rows := rows.push { name := a, module := .anonymous, kind := "base", outcome := "loose-pair", note := s!"{b}: {why}" }
    else
      rows := rows.push { name := a, module := .anonymous, kind := "base", outcome := "REFUSED-PAIR", note := s!"{b}: {why}" }
  for (a, b) in ok do
    rows := rows.push { name := a, module := .anonymous, kind := "base", outcome := "pair", note := toString b }
  let mut seedRows : Array Row := #[]
  let modsS : Std.HashSet Name := mods.foldl (fun acc m => acc.insert m) {}
  let mut failedSeed : Std.HashSet Name := {}
  let mut S : NameHashSet := σ.fold (fun acc a _ => acc.insert a) {}
  let (priorO, D) := topoD (← getEnv) prior {} {}
  for (n, mn) in priorO do
    if σ.contains n then continue
    let noImage : Bool ← do
      if modsS.contains mn then pure false
      else
        let some ci := (← getEnv).find? n | pure false
        let u := D.getD n {}
        if (ci matches .defnInfo _ | .thmInfo _) && namesNone u S && namesNone u failedSeed then pure false else
        let vs := match ci with | .defnInfo d => #[ci.type, d.value] | .thmInfo t => #[ci.type, t.value] | _ => #[ci.type]
        pure (vs.any fun e => mentions σ e || mentionsS failedSeed e)
    if underHand handDom n then
      if noImage then failedSeed := failedSeed.insert n
      continue
    let nn0 := (underCopied σ n).getD (copyName sfx n)
    let envS ← getEnv
    let nn := if isPrivateName n && (underCopied σ n).isNone && envS.contains (copyNameP sfx n) then copyNameP sfx n
      else if envS.contains nn0 then nn0 else copyName sfx n
    if !(← getEnv).contains nn then
      if noImage then
        failedSeed := failedSeed.insert n
        seedRows := seedRows.push { name := n, module := mn, kind := "seed", outcome := "PRIOR-WITHOUT-COPY", note := "names the map; no copy in an imported pass: its users wait" }
      continue
    if (← getEnv).contains nn then
      let some ci := (← getEnv).find? n | continue
      let isP := mentionsS P ci.type || (match ci with | .defnInfo d => mentionsS P d.value | _ => false)
      if let (.defnInfo d, some (.defnInfo db)) := (ci, (← getEnv).find? nn) then
        let lv := db.levelParams.map Level.param
        let (ta, va) ← (imageP σ P pty isP (d.type.instantiateLevelParams d.levelParams lv)
          (d.value.instantiateLevelParams d.levelParams lv) Q).run'
        if !(ta == db.type && va == db.value) then
          seedRows := seedRows.push { name := n, module := mn, kind := "def", outcome := "SEED-NOT-IMAGE", note := toString nn }
          continue
      if let (.thmInfo t, some cb) := (ci, (← getEnv).find? nn) then
        let (ta, _) ← (imageP σ P pty (isP && mentionsS P t.type)
          (t.type.instantiateLevelParams t.levelParams (cb.levelParams.map Level.param)) (.sort 0) Q).run'
        let same ← if ta == cb.type then pure (some true) else (boundedDefEq ta cb.type).run'
        if same != some true then
          seedRows := seedRows.push { name := n, module := mn, kind := "theorem", outcome := "REPAIR-STATEMENT-DIFFERS", note := if same.isNone then s!"{nn} (isDefEq budget exceeded, {pairBudget} heartbeats)" else toString nn }
          continue
      σ := σ.insert n nn; S := S.insert n
      if isP then P := P.insert n
      if let some (.inductInfo iv) := (← getEnv).find? n then
        for c in iv.ctors do σ := σ.insert c (c.replacePrefix n nn); S := S.insert c
        σ := σ.insert (n ++ `rec) (nn ++ `rec); S := S.insert (n ++ `rec)
  rows := rows ++ seedRows
  let envM ← getEnv
  let (modsO, D) := if mods == prior then (priorO, D) else topoD envM mods {} D
  let copyOf : Std.HashMap Name Name := modsO.foldl (fun acc (x, _) => acc.insert (copyName sfx x) x) {}
  let mut late : Std.HashMap Name (Name × String) := {}
  let mut extra : Std.HashMap Name (Array Name) := {}
  for (a, b) in defs do
    if !(← getEnv).contains b then
      if let some x := copyOf.get? b then
        late := late.insert a (b, "row"); extra := extra.insert a #[x]; σ := σ.erase a
  for (a, b, why) in bad do
    if why == "target missing" && (← getEnv).contains a then
      if let some x := copyOf.get? b then
        late := late.insert a (b, "pair"); extra := extra.insert a #[x]
        rows := rows.filter fun r => !(r.name == a && r.outcome == "REFUSED-PAIR")
  for (a, _) in defs do origin := origin.insert a "base"
  for (a, _) in pmap do origin := origin.insert a "base"
  for (a, _) in σ.toList do if !origin.contains a then origin := origin.insert a "seed"
  let forbidS : Std.HashSet Name := forbid.foldl (fun acc n => acc.insert n) {}
  let mut failed : Std.HashSet Name := defer.foldl (fun acc n => acc.insert n) failedSeed
  let deferS : Std.HashSet Name := defer.foldl (fun acc n => acc.insert n) {}
  for m in mods do
    if (← getEnv).getModuleIdx? m |>.isNone then throwError "module {m} is not imported"
  let envX ← getEnv
  let modsO := if extra.isEmpty then modsO else (topoD envX mods extra D).1
  for (n, m) in modsO do
    do
      let env ← getEnv
      if let some (b, k) := late.get? n then
        if !env.contains b then
          failed := failed.insert n
          rows := rows.push { name := n, module := m, kind := "base", outcome := "LATE-TARGET-MISSING", note := s!"{b} ({k}): not made by this pass; users wait" }
          continue
        if k == "row" then
          σ := σ.insert n b; S := S.insert n
          rows := rows.push { name := n, module := m, kind := "base", outcome := "late-row", note := toString b }
          continue
        let (ok1, bad1) ← (checkPairs σ #[(n, b)]).run'
        if ok1.size == 1 then
          σ := σ.insert n b; S := S.insert n
          rows := rows.push { name := n, module := m, kind := "base", outcome := "late-pair", note := toString b }
        else
          σ := σ.insert n b; S := S.insert n
          let why := (bad1[0]?.map (·.2.2)).getD ""
          rows := rows.push { name := n, module := m, kind := "base", outcome := "late-loose-pair", note := s!"{b}: {why}" }
        continue
      if σ.contains n then
        rows := rows.push { name := n, module := m, kind := "mapped", outcome := "by-base-map", note := toString (σ.get? n) ++ (if P.contains n then " [L]" else "") }
        continue
      if deferS.contains n then
        rows := rows.push { name := n, module := m, kind := "deferred", outcome := "DEFERRED", note := "a deferred root: not copied by this pass" }
        continue
      if underHand deferS n then
        failed := failed.insert n
        rows := rows.push { name := n, module := m, kind := "deferred", outcome := "DEFERRED", note := "generated under a deferred root: not copied by this pass" }
        continue
      let some ci := env.find? n | continue
      let u := D.getD n {}
      let free := namesNone u failed && namesNone u forbidS
      if free && namesNone u S then
        match ci with
        | .defnInfo _ => continue
        | .thmInfo _ => rows := rows.push { name := n, module := m, kind := "theorem", outcome := "kept" }; continue
        | _ => pure ()
      if underHand handDom n && (mentions σ ci.type || (match ci with | .defnInfo d => mentions σ d.value | _ => false)) then
        failed := failed.insert n
        rows := rows.push { name := n, module := m, kind := (match ci with | .thmInfo _ => "theorem" | _ => "def"), outcome := "UNDER-HAND-FORM", note := "generated under a definition with a hand form" }
        continue
      let hitT := mentions σ ci.type
      let failC (e : Expr) : Option Name := (e.find? fun x => match x with | .const c _ => failed.contains c | _ => false).bind fun x => x.constName?
      let forbC (e : Expr) : Option Name := (e.find? fun x => match x with | .const c _ => forbidS.contains c | _ => false).bind fun x => x.constName?
      let known := ci matches .defnInfo _ | .thmInfo _
      let blockC (hit : Bool) (e : Expr) : Option Name :=
        if known && free then none else (failC e).orElse fun _ => if hit then forbC e else none
      let blockT := (blockC hitT ci.type).isSome
      match ci with
      | .defnInfo d =>
        if d.safety != .safe then
          if hitT || mentions σ d.value then
            rows := rows.push { name := n, module := m, kind := "def", outcome := "UNSAFE-SKIPPED" }
          continue
        let hitV := mentions σ d.value
        let hit := hitT || hitV
        let bl := (blockC hit ci.type).orElse fun _ => blockC hit d.value
        if let some b := bl then
          failed := failed.insert n
          rows := rows.push { name := n, module := m, kind := "def", outcome := "BLOCKED", note := toString b }
        else if hitT || hitV then
          do
            let nn0 := (underCopied σ n).getD (copyName sfx n)
            let nn := if env.contains nn0 && (underCopied σ n).isNone && isPrivateName n then copyNameP sfx n else nn0
            let allN := d.all.map fun x => if x == n then nn else (σ.get? x).getD (copyName sfx x)
            if env.contains nn then
              failed := failed.insert n
              rows := rows.push { name := n, module := m, kind := "def", outcome := "NAME-TAKEN", note := toString nn }
            else
              let t0 ← IO.monoMsNow
              let isP := mentionsS P d.type || mentionsS P d.value
              let (ty', val') ← (imageP σ P pty isP d.type d.value Q).run'
              match ← tryAdd K (.defnDecl { d with name := nn, type := ty', value := val', all := allN }) true
                  (rec? := some (.defnDecl { d with name := nn, all := [nn] })) with
              | none =>
                let t1 ← IO.monoMsNow
                copyAttrs n nn
                σ := σ.insert n nn; S := S.insert n; origin := origin.insert n "copy"
                if isP then P := P.insert n
                added := added.push (n, nn, "def", if isP then "L" else "-")
                rows := rows.push { name := n, module := m, kind := "def", outcome := "copied", note := toString nn ++ (if isP then " [L]" else ""), ms := t1 - t0 }
              | some msg =>
                failed := failed.insert n
                rows := rows.push { name := n, module := m, kind := "def", outcome := "KERNEL-REFUSED", note := msg }
      | .thmInfo t =>
        if blockT then
          failed := failed.insert n
          rows := rows.push { name := n, module := m, kind := "theorem", outcome := "BLOCKED", note := toString ((blockC hitT ci.type).getD .anonymous) }
        else if hitT then
          let blockV := (blockC true t.value).isSome
          if blockV then
            failed := failed.insert n
            rows := rows.push { name := n, module := m, kind := "theorem", outcome := "PROOF-BLOCKED", note := toString ((blockC true t.value).getD .anonymous) }
          else
            let nn0 := (underCopied σ n).getD (copyName sfx n)
            let nn := if env.contains nn0 && (underCopied σ n).isNone && isPrivateName n then
              copyNameP sfx n else nn0
            let existing : Bool ← if nn != nn0 || !env.contains nn0 || (env.getModuleIdxFor? nn0).isNone then pure false else do
              let some cb := env.find? nn0 | pure false
              if !(cb matches .thmInfo _) || cb.levelParams.length != t.levelParams.length then pure false else
              let lv := cb.levelParams.map Level.param
              let (ta, _) ← (imageP σ P pty (mentionsS P t.type) (t.type.instantiateLevelParams t.levelParams lv)
                (.sort 0) Q).run'
              if ta == cb.type then pure true else
              pure ((← (boundedDefEq ta cb.type).run') == some true)
            if existing then
              σ := σ.insert n nn; S := S.insert n; origin := origin.insert n "seed"
              if mentionsS P t.type then P := P.insert n
              rows := rows.push { name := n, module := m, kind := "theorem", outcome := "replayed", note := toString nn ++ " (seed: an imported constant with the image's statement, taken; no added row)" }
            else if env.contains nn then
              failed := failed.insert n
              rows := rows.push { name := n, module := m, kind := "theorem", outcome := "NAME-TAKEN", note := toString nn }
            else
              let t0 ← IO.monoMsNow
              let isP := mentionsS P t.type
              let (ty', val') ← (imageP σ P pty isP t.type t.value Q).run'
              let val' := if !isP && mentionsS P t.value then repP σ P pdef t.value Q else val'
              match ← tryAdd K (.thmDecl { t with name := nn, type := ty', value := val', all := [nn] }) false
                  (rec? := some (.thmDecl { t with name := nn, all := [nn] })) with
              | none =>
                let t1 ← IO.monoMsNow
                copyAttrs n nn
                σ := σ.insert n nn; S := S.insert n; origin := origin.insert n "copy"
                if isP then P := P.insert n
                added := added.push (n, nn, "theorem", if isP then "L" else if !isP && mentionsS P t.value then "pdef" else "-")
                rows := rows.push { name := n, module := m, kind := "theorem", outcome := "replayed", note := toString nn ++ (if isP then " [L]" else ""), ms := t1 - t0 }
              | some msg =>
                failed := failed.insert n
                let ty : String ← if !emit then pure "" else
                  ((do
                    let f ← (Meta.ppExpr ty').run'
                    pure (toString f)) <|> pure "?")
                let ty := ty.replace "\n" " "
                rows := rows.push { name := n, module := m, kind := "theorem", outcome := "KERNEL-REFUSED", note := s!"{msg} || TO STATE AS {nn} : {ty}" }
        else
          rows := rows.push { name := n, module := m, kind := "theorem", outcome := "kept" }
      | .opaqueInfo _ =>
        if hitT then
          failed := failed.insert n
          rows := rows.push { name := n, module := m, kind := "opaque", outcome := "OPAQUE" }
      | .axiomInfo _ =>
        rows := rows.push { name := n, module := m, kind := "axiom", outcome := "AXIOM" }
      | .inductInfo iv =>
        let ctorTys := iv.ctors.filterMap fun c => (env.find? c).map (·.type)
        let hit := hitT || ctorTys.any (mentions σ)
        let blocked := (blockC hit ci.type).isSome || ctorTys.any fun t => (blockC hit t).isSome
        if blocked then
          failed := failed.insert n
          for c in iv.ctors do failed := failed.insert c
          rows := rows.push { name := n, module := m, kind := "type", outcome := "BLOCKED" }
        else if mentionsS P iv.type || ctorTys.any (mentionsS P) then
          failed := failed.insert n
          for c in iv.ctors do failed := failed.insert c
          rows := rows.push { name := n, module := m, kind := "type", outcome := "TYPE-NEEDS-PARAM" }
        else if hit then
          if iv.all.length > 1 || iv.isNested then
            failed := failed.insert n
            for c in iv.ctors do failed := failed.insert c
            rows := rows.push { name := n, module := m, kind := "type", outcome := "MUTUAL-OR-NESTED" }
          else
            let nn := copyName sfx n
            let mut σ' := σ.insert n nn
            for c in iv.ctors do
              σ' := σ'.insert c (c.replacePrefix n nn)
            let ctors := iv.ctors.filterMap fun c => (env.find? c).map fun cc =>
              ({ name := c.replacePrefix n nn, type := rep σ' cc.type } : Constructor)
            let decl := Declaration.inductDecl iv.levelParams iv.numParams
              [{ name := nn, type := rep σ' iv.type, ctors := ctors }] iv.isUnsafe
            match ← tryAdd K decl false with
            | none =>
              σ := (σ'.insert (n ++ `rec) (nn ++ `rec))
              S := iv.ctors.foldl NameHashSet.insert ((S.insert n).insert (n ++ `rec))
              origin := origin.insert n "copy"; origin := origin.insert (n ++ `rec) "copy"
              for c in iv.ctors do origin := origin.insert c "copy"
              added := added.push (n, nn, "type", "-")
              rows := rows.push { name := n, module := m, kind := "type", outcome := "copied", note := toString nn }
            | some msg =>
              failed := failed.insert n
              for c in iv.ctors do failed := failed.insert c
              rows := rows.push { name := n, module := m, kind := "type", outcome := "KERNEL-REFUSED", note := msg }
      | .ctorInfo _ | .recInfo _ =>
        if hitT then
          failed := failed.insert n
          let ind? : Option Name := match ci with
            | .ctorInfo c => some c.induct
            | .recInfo r => r.all.head?
            | _ => none
          match ind? with
          | some i =>
            if failed.contains i then
              rows := rows.push { name := n, module := m, kind := "type", outcome := "BLOCKED", note := toString i }
            else
              let img : String := match σ.get? i with | some j => toString j | none => "none"
              let why : String := toString i ++ " has the image " ++ img ++ ", this constant has none"
              rows := rows.push { name := n, module := m, kind := "type", outcome := "TYPE-NAMES-CHANGED", note := why }
          | none =>
            rows := rows.push { name := n, module := m, kind := "type", outcome := "TYPE-NAMES-CHANGED" }
      | _ => pure ()
  let env ← getEnv
  let bad : Std.HashSet Name := σ.fold (fun acc a _ => acc.insert a) {}
  let allowE : Std.HashSet (Name × Name) := allow.foldl (fun acc (a, b) => acc.insert (a, b)) {}
  let keepMods := importersOf env (σ.fold (fun acc a _ => match env.getModuleIdxFor? a with
    | some i => acc.push env.header.moduleNames[i.toNat]! | none => acc) #[])
  let targets : Array Name := σ.fold (fun acc _ b => acc.push b) #[]
  let addedS : NameHashSet := added.foldl (fun acc (_, nn, _, _) => acc.insert nn) {}
  let allowFrom : NameHashSet := allow.foldl (fun acc (a, _) => acc.insert a) {}
  let hasEdges := fun (c : Name) => match env.getModuleIdxFor? c with
    | some i => keepMods.contains env.header.moduleNames[i.toNat]!
    | none => addedS.contains c
  let mut seen : NameHashSet := {}
  let mut stack : Array Name := #[]
  for v in targets do
    if !bad.contains v && !seen.contains v then
      seen := seen.insert v
      if hasEdges v then stack := stack.push v
  let mut met := false
  while stack.size > 0 && !met do
    let c := stack.back!
    stack := stack.pop
    if let some ci := env.find? c then
      for d in edgesOf env ci do
        if allowFrom.contains c && allowE.contains (c, d) then continue
        if bad.contains d then
          met := true
        else if !seen.contains d then
          seen := seen.insert d
          if hasEdges d then stack := stack.push d
  let mut reach : Std.HashSet Name := {}
  let mut next : Std.HashMap Name Name := {}
  if met then
    let mut rev : Std.HashMap Name (Array Name) := {}
    for i in [0:env.header.moduleNames.size] do
      if !keepMods.contains env.header.moduleNames[i]! then continue
      for c in env.header.moduleData[i]!.constNames do
        if let some ci := env.find? c then
          for d in edgesOf env ci do
            if !allowE.contains (c, d) then rev := pushAt rev d c
    for (_, nn, _, _) in added do
      if let some ci := env.find? nn then
        for d in edgesOf env ci do
          if !allowE.contains (nn, d) then rev := pushAt rev d nn
    let mut q : Array Name := bad.fold (fun acc a => acc.push a) #[]
    let mut qi := 0
    while qi < q.size do
      let d := q[qi]!
      qi := qi + 1
      for c in rev.getD d #[] do
        if !reach.contains c && !bad.contains c then
          reach := reach.insert c; next := next.insert c d; q := q.push c
  let viol := targets.filter reach.contains
  let chainOf := fun (v : Name) => Id.run do
    let mut out := #[v]
    let mut cur := v
    for _ in [0:40] do
      match next.get? cur with
      | some d => out := out.push d; cur := d
      | none => break
    return out
  for v in viol do
    rows := rows.push { name := v, module := .anonymous, kind := "assert", outcome := "REACHES-RECORD", note := s!"chain: {chainOf v}" }
  if emit then
    let tab := fun (xs : List String) => String.intercalate "\t" ("F2LOG" :: xs)
    let mut lines : Array String := #[]
    if pmap.size > 0 then lines := lines.push (tab ["param", toString (pty.constName?.getD .anonymous), toString (pdef.constName?.getD .anonymous)])
    for (a, b) in σ.toList do
      lines := lines.push (tab ["map", toString a, toString b,
        match Q.get? a with | some (k, _, _) => s!"L@{k}" | none => if P.contains a then "L" else "-", origin.getD a "seed"])
    for (a, b, k, f) in added do lines := lines.push (tab ["added", toString a, toString b, k, f])
    for (a, b) in allow do lines := lines.push (tab ["allow", toString a, toString b, "-"])
    for r in rows do
      if r.outcome != "kept" then
        lines := lines.push (tab ["row", toString r.name, toString r.module, r.kind, r.outcome, (r.note.replace "\t" " ").replace "\n" " "])
    let text := String.intercalate "\n" lines.toList
    logInfo m!"{text}"
  if viol.size > 0 then
    throwError "CLOSING ASSERTION FAILED: {viol.size} copies or map targets reach a record-side name; chains of the first 5: {(viol.toList.take 5).map chainOf}"
  return rows

meta def checkProofsSeen (rows : Array Row) : CoreM Unit := do
  let ms := (rows.filter (·.outcome == "AXIOM")).foldl
    (fun acc r => if acc.contains r.module then acc else acc.push r.module) (#[] : Array Name)
  if ms.size > 0 then
    throwError "the copy pass sees these modules without their proofs: add an `import all` line for each: {ms}"

/-- A short count of the report by kind and outcome. -/
meta def summary (rows : Array Row) : String := Id.run do
  let mut m : Std.HashMap (String × String) Nat := {}
  for r in rows do m := m.insert (r.kind, r.outcome) (m.getD (r.kind, r.outcome) 0 + 1)
  let l := m.toList.mergeSort (fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2))
  let ms := rows.foldl (fun acc r => acc + r.ms) 0
  return String.intercalate ", " (l.map fun ((k, o), c) => s!"{k} {o} {c}") ++ s!"; kernel ms {ms}"

end ConLecheX86.F2Copy
