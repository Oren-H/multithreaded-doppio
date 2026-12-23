-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLecheX86.M3a.WhnfCore
public import ConLecheX86.M3a.RedLink
public import ConLeche.Verify.BetaSpine

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

/-! ## The answer relations of the reduction parts -/

/-- **A handle answer**: `h` decodes to a `v` well scoped at `d`, and the pure computation `m` answers
`v` (M3k's `SimE` with the pure computation named). -/
def EAns (d : Nat) (m : CheckM Expr) (st : Store) (h : Handle) : Prop :=
  ∃ v, st.decodeE h = some v ∧ Expr.WScoped d v ∧ m = .ok v

/-- An optional handle denotes an optional term, well scoped at `d`. -/
def OptRelS (d : Nat) (st : Store) : Option Handle → Option Expr → Prop
  | none, none => True
  | some h, some x => st.decodeE h = some x ∧ Expr.WScoped d x
  | _, _ => False

/-- **An optional handle answer** against the pure computation `m`. -/
def OptAns (d : Nat) (m : CheckM (Option Expr)) (st : Store) (o : Option Handle) : Prop :=
  ∃ O, m = .ok O ∧ OptRelS d st o O

/-- A step outcome on handles denotes a pure step outcome (`WhnfStep`), well scoped at `d`. -/
def StepRel (d : Nat) (st : Store) : WhnfStepH → WhnfStep → Prop
  | .done h, .done x => st.decodeE h = some x ∧ Expr.WScoped d x
  | .cont h, .cont x => st.decodeE h = some x ∧ Expr.WScoped d x
  | _, _ => False

/-- **A step answer** against the pure step computation `m`. -/
def StepAns (d : Nat) (m : CheckM WhnfStep) (st : Store) (r : WhnfStepH) : Prop :=
  ∃ R, m = .ok R ∧ StepRel d st r R

/-! ## The hypothesis -/

/-- **THE ι STEP refines con-leche's `iotaRec`** (run form). From a state with `KOKL`, at a stored
recursor `c` (decoding to `C`, its record found by the view, `fe.findV`) at the level list `us`, on an argument array `args` decoding to `As` (each well scoped at `d`,
at least `mI + 1` of them), a successful run of `iotaRecH` keeps `KOKL`, grows the store and answers the
pure `iotaRec` of the spine's prefix of `mI + 1` arguments (con-leche's ι target: the stuck arm applies
the reduct to the rest, `whnfStuckTail`; `whnfAppH` calls it with exactly `mI + 1`). -/
def IotaOK (P env : Env) (fe : EnvV) (eager : Bool) (k : KnotH) : Prop :=
  ∀ (s₀ : RState) (d : Nat) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
    (rules : List RecRuleH) (args : Array Handle) (C : Name) (US : List Level) (As : Array Expr),
    KOKL P env fe s₀ →
    s₀.store.decodeN c = some C → s₀.store.decodeLs us = some US →
    fe.findV s₀.store c = some (.recInfo cv mI rP isK rules) →
    US.length = cv.lps.length →
    ArgsDec s₀.store args As → (∀ x ∈ As.toList, Expr.WScoped d x) → mI + 1 ≤ As.size →
    RunsA P env fe s₀ (iotaRecH fe eager k d c us cv mI rP isK rules args)
      (OptAns d (iotaRec .verified (pureFns .verified eager env) env d
        (Expr.mkAppN (.const C US) (As.toList.take (mI + 1)))))

end ConLecheX86.Link
