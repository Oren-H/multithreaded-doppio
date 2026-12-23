-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLeche.Kernel.Core
public import ConLeche.Kernel.Install

@[expose] public section

namespace ConLecheX86.Model.Kept

open ConLeche

/-! ## Design D2: the stored facts checked at every install -/

/-- `Nat`'s three names stored together or not at all. -/
def natTrioB (E : Env) : Bool :=
  !((E.find? natName).isSome || (E.find? natZeroName).isSome || (E.find? natSuccName).isSome) ||
    ((E.find? natName).isSome && (E.find? natZeroName).isSome && (E.find? natSuccName).isSome)

/-- `Nat.beq`/`Nat.ble` stored → both `Bool` constructors stored. -/
def boolB (E : Env) : Bool :=
  !((E.find? natBeqName).isSome || (E.find? natBleName).isSome) ||
    ((E.find? boolTrueName).isSome && (E.find? boolFalseName).isSome)

/-- `n` is stored as a constructor. -/
def isCtorAt (E : Env) (n : Name) : Bool :=
  match E.find? n with
  | some (.ctorInfo ..) => true
  | _ => false

/-- A recursor's rules are at stored constructors (true for every other constant). -/
def recRulesB (E : Env) : ConstantInfo → Bool
  | .recInfo _ _ _ _ rules => rules.all fun r => isCtorAt E r.ctor
  | _ => true

end ConLecheX86.Model.Kept

namespace ConLecheX86.Model.ProofSkip

open ConLeche

/-- The shapes `quickDefEq` decides before proof irrelevance: two sorts, two literals, two ∀, two λ. -/
def quickShape : Expr → Expr → Bool
  | .sort _, .sort _ => true
  | .lit _, .lit _ => true
  | .forallE .., .forallE .. => true
  | .lam .., .lam .. => true
  | _, _ => false

def cheapSkip (env : Env) (eager : Bool) (a b : Expr) : Bool :=
  !(a == b) && !quickShape a b && (ctorTargetFor env eager a b).isNone &&
    (ctorTargetFor env eager b a).isNone &&
    !notProofFast env.find? env.findTable? a && !notProofFast env.find? env.findTable? b &&
    isProofFast env.find? env.findTable? a && isProofFast env.find? env.findTable? b

/-- The skipping list comparison: a pair passing `p` is not compared. -/
def defEqListSkip (p : Expr → Expr → Bool) (r : CoreFns) (env : Env) (depth : Nat) :
    List Expr → List Expr → CheckM Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if p a b then defEqListSkip p r env depth as bs
    else if ← r.defeq depth a b then defEqListSkip p r env depth as bs
    else pure false
  | _, _ => pure false

end ConLecheX86.Model.ProofSkip
