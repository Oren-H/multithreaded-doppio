-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M2.Resolves
public import ConLeche.Verify.EnvExt
import ConLeche.Verify.Abstract
import ConLeche.Verify.ByteLitExpr
import ConLeche.Verify.EnvExt.Reads
import ConLeche.Verify.EnvExt.Rel
import ConLeche.Verify.EnvExt.Whnf
import ConLeche.Verify.EnvPreds
import ConLeche.Verify.EnvWF
import ConLeche.Verify.Inductives.NestedRead
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstLevels
import ConLeche.Verify.InstList
import ConLeche.Verify.InstSpine
import ConLeche.Verify.IotaReduct
import ConLeche.Verify.Knot
import ConLeche.Verify.KnotInduct
import ConLeche.Verify.Leaves
import ConLeche.Verify.Level
import ConLeche.Verify.Shift
import ConLeche.Verify.StrLitExpr
import ConLeche.Verify.Subst
public meta import Lean

@[expose] public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model

/-- `ConstWF` for `resolves`. -/
def ConstWFT (env : Env) (c : ConstantInfo) : Prop :=
  c.toConstantVal.type.hasFvar = false ∧
  c.toConstantVal.type.allLevelParamsDefined c.toConstantVal.levelParams = true ∧
  resolves env c.toConstantVal.type = true ∧
  c.toConstantVal.type.looseBVarsBounded 0 = true ∧
  (∀ cv value hint, c = .defnInfo cv value hint →
    value.hasFvar = false ∧
    value.allLevelParamsDefined cv.levelParams = true ∧
    resolves env value = true ∧
    value.looseBVarsBounded 0 = true) ∧
  (∀ cv mI rP isK rules, c = .recInfo cv mI rP isK rules →
    ∀ r, r ∈ rules →
      (RecRule.rhs r).hasFvar = false ∧
      (RecRule.rhs r).allLevelParamsDefined cv.levelParams = true ∧
      resolves env (RecRule.rhs r) = true ∧
      (RecRule.rhs r).looseBVarsBounded 0 = true ∧
      ∀ lvls pins, RecRule.fire r = .nested lvls pins →
        NestedRead (fun x => resolves env x) cv.levelParams cv.type mI rP pins.length lvls pins)

/-- `TableWF` for `resolves`. -/
def TableWFT (env : Env) (tbl : ProjTable) : Prop :=
  (env.find? tbl.structName).isSome = true ∧
  tbl.bodies.size = tbl.numFields ∧
  ∀ (i : Nat) (b : Expr), tbl.bodies[i]? = some b →
    b.hasFvar = false ∧
    b.allLevelParamsDefined tbl.levelParams = true ∧
    resolves env b = true ∧
    b.looseBVarsBounded (tbl.numParams + 1) = true

/-- `EnvWF` for `resolves`. -/
structure EnvWFT (env : Env) : Prop where
  consts : ∀ c ∈ env.consts, ConstWFT env c
  shapes : ∀ c ∈ env.consts, litShapeOk c = true
  tables : ∀ t ∈ env.tables, TableWFT env t
  inds : ∀ c ∈ env.consts, IndWF c
  ctors : ∀ c ∈ env.consts, CtorWF c
  rules : ∀ c ∈ env.consts, RuleWF c

/-- `StoredFacts` for `resolves`: what the knot reads of an environment past the term in hand. -/
structure StoredFactsT (env : Env) : Prop where
  wf : EnvWFT env
  natTrio : (env.find? natName).isSome = true ∨ (env.find? natZeroName).isSome = true ∨
      (env.find? natSuccName).isSome = true →
    (env.find? natName).isSome = true ∧ (env.find? natZeroName).isSome = true ∧
      (env.find? natSuccName).isSome = true
  recCtors : RecCtorsStored env
  tableCtors : ∀ T tbl, env.findTable? T = some tbl → (env.find? tbl.ctor).isSome = true
  boolCtors : (env.find? natBeqName).isSome = true ∨ (env.find? natBleName).isSome = true →
    (env.find? boolTrueName).isSome = true ∧ (env.find? boolFalseName).isSome = true

/-- **`env₂` extends `env₁`**: every stored constant stays and a stored structure's table stays; anything may be
added. -/
structure EnvExtT (env₁ env₂ : Env) : Prop where
  find : ∀ n ci, env₁.find? n = some ci → env₂.find? n = some ci
  table : ∀ T, (env₁.find? T).isSome = true → env₂.findTable? T = env₁.findTable? T
  facts : StoredFactsT env₁

/-- `KR` for `ResT`: the relation at every slot of two records, on resolved terms. -/
structure KRT (env₁ : Env) (r₂ r₁ : CoreFns) : Prop where
  whnfCore : ∀ c d {e}, ResT env₁ e → Rel (ResT env₁) (r₂.whnfCore c d e) (r₁.whnfCore c d e)
  whnf : ∀ d {e}, ResT env₁ e → Rel (ResT env₁) (r₂.whnf d e) (r₁.whnf d e)
  infer : ∀ d {e}, ResT env₁ e → Rel (ResT env₁) (r₂.infer d e) (r₁.infer d e)
  inferIO : ∀ d {e}, ResT env₁ e → Rel (ResT env₁) (r₂.inferIO d e) (r₁.inferIO d e)
  defeq : ∀ d {a b}, ResT env₁ a → ResT env₁ b → Rel TT (r₂.defeq d a b) (r₁.defeq d a b)
  defeqE : ∀ d {a b}, ResT env₁ a → ResT env₁ b → Rel TT (r₂.defeqE d a b) (r₁.defeqE d a b)

/-- The constants of a resolved string literal, but for `Char.ofNat`. -/
theorem strLitKept_parts {env : Env} (h : strLitKept env = true) :
    byteLitStored env = true ∧ (env.find? stringName).isSome = true ∧
      (env.find? stringOfByteArrayName).isSome = true :=
  strLitStored_iff.mp (strLitKept_stored h)

namespace KeepCopy

open Lean Elab Command

/-- The name of con-leche's lemma `n` for `resolves`. -/
meta def keepName (n : Lean.Name) : Lean.Name :=
  let u := (privateToUserName? n).getD n
  let u := if (`ConLeche.Verify).isPrefixOf u then u.replacePrefix `ConLeche.Verify `ConLecheX86.Link.Kept.ExtT
    else u.replacePrefix `ConLeche `ConLecheX86.Link.Kept.ExtT
  if isPrivateName n && (u.components.any fun c => (c.toString.splitOn "match_").length > 1) then
    match privatePrefix? n with
    | some p => u ++ Lean.Name.mkSimple ("m" ++ toString (hash p).toNat)
    | none => u
  else u

meta def base : List (Lean.Name × Lean.Name) :=
  let s (a b : Lean.Name) (fs : List Lean.Name) := (a, b) :: fs.map fun f => (a ++ f, b ++ f)
  [(`ConLeche.Expr.constsResolve, ``resolves), (`ConLeche.Verify.Res, ``ResT),
   (`ConLeche.ConstWF, ``ConstWFT), (`ConLeche.TableWF, ``TableWFT)] ++
  ((List.range 12).filter (· != 2)).map (fun i =>
    (`ConLeche.Expr.constsResolve ++ Lean.Name.mkSimple s!"eq_{i + 1}", ``resolves ++ Lean.Name.mkSimple s!"eq_{i + 1}")) ++
  s `ConLeche.EnvWF ``EnvWFT [`mk, `consts, `shapes, `tables, `inds, `ctors, `rules, `casesOn, `rec] ++
  s `ConLeche.Verify.StoredFacts ``StoredFactsT [`mk, `wf, `natTrio, `recCtors, `tableCtors, `boolCtors, `casesOn, `rec] ++
  s `ConLeche.Verify.EnvExt ``EnvExtT [`find, `table, `facts] ++
  s `ConLeche.Verify.KR ``KRT [`mk, `whnfCore, `whnf, `infer, `inferIO, `defeq, `defeqE, `casesOn, `rec]

meta structure S where
  repl : Std.HashMap Lean.Name (Option Lean.Name) := {}
  mods : Std.HashSet Lean.Name := {}
  consts : Std.HashMap Lean.Name Lean.ConstantInfo := {}

meta abbrev M := StateT S CommandElabM

/-- Read the constants of a compiled module, the proofs of its theorems with them. -/
meta def readMod (m : Lean.Name) : M Unit := do
  if (← get).mods.contains m then return
  let f ← findOLean m
  let parts := #[f, f.addExtension "server", f.addExtension "private"]
  let parts ← parts.filterM (·.pathExists)
  let data ← readModuleDataParts parts
  let mut cs := (← get).consts
  for (d, _) in data do
    for n in d.constNames, c in d.constants do cs := cs.insert n c
  modify fun s => { s with mods := s.mods.insert m, consts := cs }

/-- Add a declaration that the kernel accepts; an error with the kernel's message for any other. -/
meta def add (d : Lean.Declaration) : CommandElabM Unit := liftCoreM do
  let ctx ← read
  match (← getEnv).addDeclCore ctx.maxHeartbeats.toUSize ctx.maxRecDepth.toUSize d none with
  | .ok _ => addDecl d
  | .error e => throwError e.toMessageData (← getOptions)

/-- Take over `n` and everything of con-leche under it that speaks of the map; the replacement of `n`. -/
meta partial def visit (n : Lean.Name) : M (Option Lean.Name) := do
  if let some r := (← get).repl.get? n then return r
  let env ← getEnv
  if let some i := env.getModuleIdxFor? n then
    let m := env.header.moduleNames[i.toNat]!
    if !(`ConLeche).isPrefixOf m then return none
    if (`ConLeche.Verify).isPrefixOf m then readMod m
  let some ci := ((← get).consts.get? n).or (env.find? n) | return none
  if env.contains (keepName n) then
    modify fun s => { s with repl := s.repl.insert n (some (keepName n)) }
    return some (keepName n)
  modify fun s => { s with repl := s.repl.insert n none }
  let mut σ : Std.HashMap Lean.Name Lean.Name := {}
  for c in ci.getUsedConstantsAsSet.toArray do
    if let some c' ← visit c then σ := σ.insert c c'
  if σ.isEmpty && env.contains n then return none
  if !(← get).consts.contains n then throwError "#ext_copy: {n} is no lemma of con-leche's proofs"
  let nn := keepName n
  let rec rep (str : Bool) (e : Lean.Expr) : Lean.Expr := e.replace fun x => match x with
    | .const c us => (σ.get? c).map (Lean.Expr.const · us)
    | .app (.app (.app (.app (.const `Iff.mp _) _) _) (.app (.const `ConLeche.strLitStored_iff _) env)) h =>
      if str then some (mkApp2 (.const ``strLitKept_parts []) (rep str env) (rep str h)) else none
    | _ => none
  let decl (str : Bool) : CommandElabM Lean.Declaration := match ci with
    | .thmInfo t =>
      return .thmDecl { t with name := nn, type := rep str t.type, value := rep str t.value, all := [nn] }
    | .defnInfo d =>
      return .defnDecl { d with name := nn, type := rep str d.type, value := rep str d.value, all := [nn] }
    | _ => throwError "#ext_copy: {n} is neither a theorem nor a definition"
  try add (← decl false)
  catch _ =>
    try add (← decl true)
    catch e => throwError "#ext_copy: {n}: {e.toMessageData}"
  modify fun s => { s with repl := s.repl.insert n (some nn) }
  return some nn

/-- `#ext_copy a b …`: con-leche's lemmas `a`, `b`, … for `resolves`, with all they rest on. -/
elab "#ext_copy " ns:ident+ : command => do
  let mut m : S := { repl := base.foldl (fun m p => m.insert p.1 (some p.2)) {} }
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let (r, m') ← (visit c).run m
    m := m'
    if r.isNone then throwError "#ext_copy: {c} speaks of nothing in the map"

end KeepCopy

/-! ## The lemmas that read a string literal -/

#ext_copy EnvExt.find_of_isSome strTable_of_res unfoldableHead_ext headHint_ext tryUnfoldProjApp_rel deltaQuick_rel
  deltaLeft_rel deltaRight_rel defeqSpine_rel unfoldDefinition_ext res_unfoldDefinition res_strOfListExpand res_app
  res_const

namespace ExtT

variable {env₁ env₂ : Env}

/-- **The old string-literal rule's guard** reads the extension as the base, at a resolved string literal:
`Char.ofNat` is stored, and `Char` is in `String.ofList`'s stored type. Where `String.ofList` is not stored in the
base, the guard may differ: `strOfListExpand_ext` asks for it. -/
theorem ofListOn_ext (hx : EnvExtT env₁ env₂) {s : String} (hl : ResT env₁ (.lit (.strVal s)))
    (hS : (env₁.find? stringOfListName).isSome = true) : ofListOn env₂ = ofListOn env₁ := by
  unfold ofListOn
  rw [strTable_of_res hx hl, EnvExt.find_of_isSome hx (strLitKept_charOfNat hl), EnvExt.find_of_isSome hx hS]
  cases h₁ : stringOfListOk (env₁.find? stringOfListName) with
  | false => simp
  | true =>
    unfold stringOfListOk at h₁
    split at h₁
    · rename_i cv v hint hf
      simp only [Bool.and_eq_true, beq_iff_eq] at h₁
      obtain ⟨-, -, hres, -, -, -⟩ := hx.facts.wf.consts _ (Env.find?_mem hf)
      simp only [ConstantInfo.toConstantVal, h₁.2, resolves, listCharTy, Bool.and_eq_true] at hres
      rw [EnvExt.find_of_isSome hx hres.1.2]
    · exact nomatch h₁

/-- The old rule's expansion reads the extension as the base, where both sides resolve in the base. -/
theorem strOfListExpand_ext (hx : EnvExtT env₁ env₂) {a b : Expr} (ha : ResT env₁ a) (hb : ResT env₁ b) :
    strOfListExpand env₂ a b = strOfListExpand env₁ a b := by
  unfold strOfListExpand
  split
  · rename_i s c x
    cases hc : c == stringOfListName with
    | false => simp only [Bool.false_and]
    | true =>
      obtain rfl := beq_iff_eq.mp hc
      rw [ofListOn_ext hx ha (res_const.mp (res_app.mp hb).1)]
  · rfl

/-- con-leche's `lazyDeltaStep_rel`, the guard of the old rule read where both sides resolve. -/
theorem lazyDeltaStep_rel {r₂ r₁ : CoreFns} (K : KRT env₁ r₂ r₁) (d : Nat) (mode : CheckMode)
    (hx : EnvExtT env₁ env₂) {a b : Expr} (ha : ResT env₁ a) (hb : ResT env₁ b) :
    Rel (DeltaRes env₁) (lazyDeltaStep mode r₂ env₂ d a b) (lazyDeltaStep mode r₁ env₁ d a b) := by
  unfold lazyDeltaStep
  rw [unfoldableHead_ext hx ha, unfoldableHead_ext hx hb]
  cases unfoldableHead env₁ a with
  | false =>
    cases unfoldableHead env₁ b with
    | false => exact Rel.ok trivial
    | true =>
      rw [strOfListExpand_ext hx ha hb]
      cases hE : strOfListExpand env₁ a b with
      | some a₂ => exact deltaQuick_rel K d mode (res_strOfListExpand ha hE) hb
      | none =>
      refine Rel.bind (tryUnfoldProjApp_rel K d ha) fun o ho => ?_
      cases o with
      | some a₂ => exact deltaQuick_rel K d mode (ho _ rfl) hb
      | none => exact deltaRight_rel K d mode hx ha hb
  | true =>
    cases unfoldableHead env₁ b with
    | false =>
      rw [strOfListExpand_ext hx hb ha]
      cases hE : strOfListExpand env₁ b a with
      | some b₂ => exact deltaQuick_rel K d mode ha (res_strOfListExpand hb hE)
      | none =>
      refine Rel.bind (tryUnfoldProjApp_rel K d hb) fun o ho => ?_
      cases o with
      | some b₂ => exact deltaQuick_rel K d mode ha (ho _ rfl)
      | none => exact deltaLeft_rel K d mode hx ha hb
    | true =>
      dsimp only
      rw [headHint_ext hx ha, headHint_ext hx hb]
      refine Rel.ite (fun _ => deltaLeft_rel K d mode hx ha hb) fun _ =>
        Rel.ite (fun _ => deltaRight_rel K d mode hx ha hb) fun _ => ?_
      refine Rel.bind (Q := TT) (Rel.ite (fun _ => defeqSpine_rel K d ha hb)
        fun _ => Rel.ok trivial) fun v _ => ?_
      refine Rel.iteB v (fun _ => Rel.ok trivial) fun _ => ?_
      rw [unfoldDefinition_ext hx ha, unfoldDefinition_ext hx hb]
      cases hua : unfoldDefinition env₁ a with
      | none => exact Rel.ok trivial
      | some a₂ =>
        cases hub : unfoldDefinition env₁ b with
        | none => exact Rel.ok trivial
        | some b₂ =>
          exact Rel.bind (K.whnfCore true d (res_unfoldDefinition hx ha hua)) fun a₃ ha₃ =>
            Rel.bind (K.whnfCore true d (res_unfoldDefinition hx hb hub)) fun b₃ hb₃ =>
              deltaQuick_rel K d mode ha₃ hb₃

end ExtT

#ext_copy knot_ext whnfTelescope_ext

/-- **The knot at an extension** is the knot at `env₁` on terms that resolve in `env₁`, and what it returns there
resolves in `env₁`. -/
theorem knot_extT {env₁ env₂ : Env} (mode : CheckMode) (hx : EnvExtT env₁ env₂) (eager : Bool) :
    KRT env₁ (pureFns mode eager env₂) (pureFns mode eager env₁) :=
  ExtT.knot_ext mode hx eager

/-! ## The stored facts, from con-leche's -/

/-- **A stored constant's terms resolve with `Char.ofNat` asked at a string literal**: its type, a definition's
value, a recursor's rules and the parameters a nested rule is read at. -/
structure ConstResT (env : Env) (c : ConstantInfo) : Prop where
  type : ResT env c.toConstantVal.type
  value : ∀ cv v h, c = .defnInfo cv v h → ResT env v
  rules : ∀ cv mI rP isK rules, c = .recInfo cv mI rP isK rules → ∀ r ∈ rules, ResT env r.rhs ∧
    ∀ lvls pins, r.fire = .nested lvls pins → ∀ p ∈ pins, ResT env p

/-- **Every stored term resolves with `Char.ofNat` asked at a string literal.** -/
structure StoredResT (env : Env) : Prop where
  consts : ∀ c ∈ env.consts, ConstResT env c
  tables : ∀ t ∈ env.tables, ∀ b ∈ t.bodies, ResT env b

theorem ConstResT.mono {env env' : Env} {c : ConstantInfo}
    (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) (h : ConstResT env c) :
    ConstResT env' c :=
  ⟨resolves_mono hf h.type, fun cv v hh he => resolves_mono hf (h.value cv v hh he),
    fun cv mI rP isK rules he r hr => ⟨resolves_mono hf (h.rules cv mI rP isK rules he r hr).1,
      fun lvls pins hfi p hp => resolves_mono hf ((h.rules cv mI rP isK rules he r hr).2 lvls pins hfi p hp)⟩⟩

/-- **con-leche's stored facts with the finer resolution**, where every stored term has it. -/
theorem StoredFactsT.of {env : Env} (h : StoredFacts env) (hr : StoredResT env) : StoredFactsT env where
  wf :=
    { consts := fun c hc => by
        obtain ⟨h1, h2, -, h4, h5, h6⟩ := h.wf.consts c hc
        have hR := hr.consts c hc
        refine ⟨h1, h2, hR.type, h4, fun cv v hh he => ?_, fun cv mI rP isK rules he r hm => ?_⟩
        · obtain ⟨g1, g2, -, g4⟩ := h5 cv v hh he
          exact ⟨g1, g2, hR.value cv v hh he, g4⟩
        · obtain ⟨g1, g2, -, g4, g5⟩ := h6 cv mI rP isK rules he r hm
          obtain ⟨r1, r2⟩ := hR.rules cv mI rP isK rules he r hm
          refine ⟨g1, g2, r1, g4, fun lvls pins hfi => ?_⟩
          obtain ⟨n1, n2, n3, n4⟩ := g5 lvls pins hfi
          exact ⟨n1, n2, fun p hp => ⟨(n3 p hp).1, (n3 p hp).2.1, r2 lvls pins hfi p hp, (n3 p hp).2.2.2⟩, n4⟩
      shapes := h.wf.shapes
      tables := fun t ht => by
        obtain ⟨h1, h2, h3⟩ := h.wf.tables t ht
        refine ⟨h1, h2, fun i b hb => ?_⟩
        obtain ⟨g1, g2, -, g4⟩ := h3 i b hb
        exact ⟨g1, g2, hr.tables t ht b (Array.mem_of_getElem? hb), g4⟩
      inds := h.wf.inds
      ctors := h.wf.ctors
      rules := h.wf.rules }
  natTrio := h.natTrio
  recCtors := h.recCtors
  tableCtors := h.tableCtors
  boolCtors := h.boolCtors

/-- Where `Char.ofNat` is stored, or a string literal's own constants are not all stored, con-leche's well-formedness
gives the finer resolution. -/
theorem StoredResT.of_wf {env : Env} (h : EnvWF env)
    (hc : (env.find? charOfNatName).isSome = true ∨ strLitStored env = false) : StoredResT env where
  consts c hm := by
    obtain ⟨-, -, h3, -, h5, h6⟩ := h.consts c hm
    exact ⟨resolves_of_constsResolve hc h3, fun cv v hh he => resolves_of_constsResolve hc (h5 cv v hh he).2.2.1,
      fun cv mI rP isK rules he r hr => ⟨resolves_of_constsResolve hc (h6 cv mI rP isK rules he r hr).2.2.1,
        fun lvls pins hfi p hp =>
          resolves_of_constsResolve hc (((h6 cv mI rP isK rules he r hr).2.2.2.2 lvls pins hfi).2.2.1 p hp).2.2.1⟩⟩
  tables t ht b hb := by
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hb
    exact resolves_of_constsResolve hc ((h.tables t ht).2.2 i _ (Array.getElem?_eq_getElem hi)).2.2.1

end ConLecheX86.Link.Kept
