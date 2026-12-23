module

public meta import Lean

public meta section

open Lean Meta

namespace X86WP.Attr

initialize xruleExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun m (k, v) => m.insert k ((m.getD k #[]).push v)
    initial := {}
  }

initialize xsideExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun m (k, v) => m.insert k ((m.getD k #[]).push v)
    initial := {}
  }

initialize xnormExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun a n => a.push n
    initial := #[]
  }

/-- The key of a rule: the constructor of the instruction its conclusion steps. -/
def ruleKey (ty : Expr) : MetaM Name := do
  forallTelescope ty fun _ concl => do
    let concl ← instantiateMVars concl
    let args := concl.getAppArgs
    unless concl.getAppFn.constName? == some `X86WP.wpS && args.size == 6 do
      throwError "xrule: the conclusion is not `wpS (d :: rest) Q E s M`"
    let p := args[1]!
    unless p.isAppOfArity `List.cons 3 do throwError "xrule: the fragment is not `d :: rest`"
    let d := p.getAppArgs[1]!
    if d.isAppOf `Kraken.Directive.label then return `Kraken.Directive.label
    unless d.isAppOfArity `Kraken.Directive.instr 3 do throwError "xrule: the head is not an instruction"
    let i := d.getAppArgs[2]!
    match i.getAppFn.constName? with
    | some n =>
      if n == `Kraken.X64.Instr.regular || n == `Kraken.X64.Instr.avx then
        let op := i.getAppArgs[2]!
        match op.getAppFn.constName? with
        | some o => return o
        | none => throwError "xrule: the operation is not a constructor application"
      else return n
    | none => throwError "xrule: the instruction is not a constructor application"

initialize registerBuiltinAttribute {
  name := `xrule
  descr := "a WP rule tried by `xstep` for the instruction of its conclusion"
  add := fun decl _stx kind => do
    let info ← getConstInfo decl
    let key ← (ruleKey info.type).run' {} {}
    xruleExt.add (key, decl) kind
}

/-- The key of a side-goal lemma: the head constant of its conclusion (under its binders). -/
def sideKey (ty : Expr) : MetaM Name := do
  forallTelescope ty fun _ concl => do
    match (← instantiateMVars concl).getAppFn.constName? with
    | some n => return n
    | none => throwError "xside: the conclusion has no head constant"

initialize registerBuiltinAttribute {
  name := `xside
  descr := "a lemma that closes side goals of rules (operand facts), keyed by its conclusion's head"
  add := fun decl _stx kind => do
    let info ← getConstInfo decl
    let key ← (sideKey info.type).run' {} {}
    xsideExt.add (key, decl) kind
}

initialize registerBuiltinAttribute {
  name := `xnorm
  descr := "an equation lemma or a definition used by the state normaliser of `xstep`"
  add := fun decl _stx kind => xnormExt.add decl kind
}

/-- The registered rules for a constructor, in registration order. -/
def rulesFor (env : Environment) (key : Name) : Array Name :=
  (xruleExt.getState env).getD key #[]

/-- The registered side-goal lemmas for a head constant, in registration order. -/
def sidesFor (env : Environment) (key : Name) : Array Name :=
  (xsideExt.getState env).getD key #[]

/-- The registered normaliser lemmas and definitions. -/
def normNames (env : Environment) : Array Name := xnormExt.getState env

end X86WP.Attr
