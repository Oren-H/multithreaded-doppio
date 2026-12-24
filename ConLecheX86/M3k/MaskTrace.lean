module

public import ConLeche.Kernel.TypeChecker
public import ConLeche.Verify.Shift
public import ConLecheX86.M2.Resolves
public import ConLecheX86.M1.Store

@[expose] public section

namespace ConLecheX86.Link

open ConLeche

/-- An open argument, or a term under an environment. -/
inductive XV where
  | hole (j : Nat)
  | clo (T : Expr) (V : List XV)

/-- No open argument stands in the value, as far as the term reaches into its environment. -/
inductive XV.Shut : XV → Prop
  | clo {T : Expr} {V : List XV} {n : Nat} : T.looseBVarsBounded n = true → n ≤ V.length → (∀ v ∈ V.take n, XV.Shut v) → XV.Shut (.clo T V)

/-- Where the walk stands in con-leche's comparison: in the loop of the unfoldings, both sides reduced by the cheap mode; before the first question of a new comparison, both sides
reduced by the full mode; behind a projection whose field was taken in the loop, where it is the one or the other. -/
inductive MPl where
  | loop | new | field
  deriving DecidableEq

/-- The place behind a taken field. -/
def MPl.next : MPl → MPl
  | .loop => .field
  | p => p

/-- A constant, a free variable, a projection. -/
def HeadE : Expr → Prop
  | .const _ _ | .fvar _ _ | .proj _ _ _ => True
  | _ => False

/-- The head of a term under an environment. -/
inductive HeadOf : Expr → List XV → Expr → Prop
  | here {H : Expr} {V : List XV} : HeadE H → HeadOf H V H
  | app {F B H : Expr} {V : List XV} : HeadOf F V H → HeadOf (.app F B) V H
  | var {i : Nat} {T H : Expr} {V W : List XV} : V[i]? = some (.clo T W) → HeadOf T W H → HeadOf (.bvar i) V H

/-- The head's proof record is known, and says `b`: a proof, or none. -/
def RecSays (env : Env) (H : Expr) (b : Bool) : Prop := ∃ pw, proofPW env.find? env.findTable? H = some pw ∧ pw.isProp = b

def Meets (env : Env) (H : Expr) : MPl → Prop
  | .loop => True
  | _ => RecSays env H false

/-- con-leche's operations on literals with two arguments. -/
def opNames2 : List Name := [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, natDivName, natModName, natGcdName,
  natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName, byteArrayGetAsNatName]

/-- No operation on literals by its name, `Nat.succ` apart. -/
def NoOpN (K : Name) : Prop := K ≠ byteArraySizeName ∧ K ∉ opNames2

/-- `whnfCore` answers `v` for the closed term `e`, at every depth where `e` stands (and there is one). -/
def KeptW (env : Env) (e v : Expr) : Prop :=
  (∃ d, Expr.wscopedB d e = true) ∧ ∀ d, Expr.wscopedB d e = true → whnfCore .verified false env d e = .ok v

/-- The head of a term without an open argument, `S` its arguments, that stands still. -/
inductive Stands (env : Env) : Expr → List XV → Prop
  | const {K : Name} {us : List Level} {ci : ConstantInfo} {S : List XV} : env.find? K = some ci → (∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules) →
      Stands env (.const K us) S
  | fvar {i : Nat} {t : Expr} {S : List XV} : Stands env (.fvar i t) S
  | proj {sn : Name} {i : Nat} {F : Expr} {S : List XV} : F.looseBVarsBounded 0 = true → KeptW env (.proj sn i F) (.proj sn i F) → Stands env (.proj sn i F) S
  | lam {t b : Expr} : Stands env (.lam t b) []
  | forallE {t b : Expr} {S : List XV} : Stands env (.forallE t b) S
  | sort {u : Level} {S : List XV} : Stands env (.sort u) S
  | lit {l : Literal} {S : List XV} : Stands env (.lit l) S

/-- A projection function's value. -/
def lamsE (ts : List Expr) (b : Expr) : Expr := ts.foldr .lam b

mutual
/-- **The trace.** -/
inductive MT (env : Env) (A : Nat → Prop) : MPl → Nat → Expr → List XV → List XV → Prop
  | app {p : MPl} {k : Nat} {F B : Expr} {V S : List XV} : MT env A p k F V (.clo B V :: S) → MT env A p k (.app F B) V S
  | appShut {p : MPl} {k : Nat} {F B : Expr} {V S : List XV} : B.looseBVarsBounded 0 = true → MT env A p k F V (.clo B [] :: S) → MT env A p k (.app F B) V S
  | appVar {p : MPl} {k i : Nat} {F : Expr} {v : XV} {V S : List XV} : V[i]? = some v → MT env A p k F V (v :: S) → MT env A p k (.app F (.bvar i)) V S
  | bvar {p : MPl} {k i : Nat} {T : Expr} {V W S : List XV} : V[i]? = some (.clo T W) → MT env A p k T W S → MT env A p k (.bvar i) V S
  | lam {p : MPl} {k : Nat} {t b : Expr} {v : XV} {V S : List XV} : MT env A p k b (v :: V) S → MT env A p k (.lam t b) V (v :: S)
  | take {p : MPl} {k n : Nat} {T : Expr} {V S : List XV} : T.looseBVarsBounded n = true → n ≤ V.length → MT env A p k T (V.take n) S → MT env A p k T V S
  | shut {p : MPl} {k : Nat} {T : Expr} {V S : List XV} : XV.Shut (.clo T V) → (∀ v ∈ S, XV.Shut v) → Stands env T S → MT env A p k T V S
  | projVar {p : MPl} {k i j : Nat} {sn : Name} {F : Expr} {V W S : List XV} : V[j]? = some (.clo F W) → F.looseBVarsBounded 0 = true →
      MT env A p k (.proj sn i F) [] S → MT env A p k (.proj sn i (.bvar j)) V S
  | field {p : MPl} {k i : Nat} {sn : Name} {F R : Expr} {V S : List XV} : F.looseBVarsBounded 0 = true → KeptW env (.proj sn i F) R → R ≠ .proj sn i F →
      R.looseBVarsBounded 0 = true → MT env A p.next k R [] S → MT env A p k (.proj sn i F) V S
  | proof {k : Nat} {H : Expr} {V S : List XV} : HeadE H → H.looseBVarsBounded 0 = true → Stands env H S → S ≠ [] → RecSays env H true → MT env A .new k H V S
  | stuck {p : MPl} {k i : Nat} {sn : Name} {F : Expr} {V S : List XV} : F.looseBVarsBounded 0 = true → KeptW env (.proj sn i F) (.proj sn i F) →
      Meets env (.proj sn i F) p → S ≠ [] → MTs env A S → MT env A p k (.proj sn i F) V S
  | fvar {p : MPl} {k i : Nat} {t : Expr} {V S : List XV} : Meets env (.fvar i t) p → S ≠ [] → MTs env A S → MT env A p k (.fvar i t) V S
  | inert {p : MPl} {k : Nat} {K : Name} {us : List Level} {ci : ConstantInfo} {V S : List XV} : env.find? K = some ci →
      (∀ cv v h, ci ≠ .defnInfo cv v h) → (∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules) → NoOpN K → Meets env (.const K us) p → S ≠ [] → MTs env A S →
      MT env A p k (.const K us) V S
  | regular {p : MPl} {k : Nat} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {h : Nat} {V S : List XV} : env.find? K = some (.defnInfo cv v (.regular h)) →
      us.length = cv.levelParams.length → NoOpN K → Meets env (.const K us) p → S ≠ [] → MTs env A S → MT env A p k (.const K us) V S
  | value {p : MPl} {k : Nat} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {V S : List XV} : env.find? K = some (.defnInfo cv v .abbrev) →
      us.length = cv.levelParams.length → NoOpN K → Meets env (.const K us) p → S ≠ [] → (v.instantiateLevelParams cv.levelParams us).looseBVarsBounded 0 = true →
      MT env A .loop k (v.instantiateLevelParams cv.levelParams us) [] S → MT env A p (k + 1) (.const K us) V S
  | projFn {p : MPl} {k i : Nat} {K sn : Name} {us : List Level} {cv : ConstantVal} {ts : List Expr} {F : Expr} {V W S₁ S₂ : List XV} :
      env.find? K = some (.defnInfo cv (lamsE ts (.proj sn i (.bvar 0))) .abbrev) → us.length = cv.levelParams.length → NoOpN K → Meets env (.const K us) p →
      ts.length = S₁.length + 1 → F.looseBVarsBounded 0 = true → S₂ ≠ [] → MT env A .loop k (.proj sn i F) [] S₂ →
      MT env A p (k + 1) (.const K us) V (S₁ ++ .clo F W :: S₂)
/-- **The arguments as question places**: an open argument is asked; nothing is asked of one without an open argument, nor of a proof; any other one is an application with a known head,
and the walk goes on in it. -/
inductive MTs (env : Env) (A : Nat → Prop) : List XV → Prop
  | nil : MTs env A []
  | hole {j : Nat} {S : List XV} : A j → MTs env A S → MTs env A (.hole j :: S)
  | shut {v : XV} {S : List XV} : XV.Shut v → MTs env A S → MTs env A (v :: S)
  | proof {F B H : Expr} {V S : List XV} : HeadOf F V H → RecSays env H true → MTs env A S → MTs env A (.clo (.app F B) V :: S)
  | place {k : Nat} {F B H : Expr} {V S : List XV} : HeadOf F V H → RecSays env H false → k ≤ 1024 → MT env A .loop k (.app F B) V [] → MTs env A S →
      MTs env A (.clo (.app F B) V :: S)
end

structure MaskRow (env : Env) (W : Expr) (m : Nat) (r : List Nat) : Prop where
  closed : W.looseBVarsBounded 0 = true
  lt : ∀ j ∈ r, j < m
  len : r.length ≤ 6
  trace : ∃ k, k ≤ 1024 ∧ MT env (· ∈ r) .new k W [] ((List.range m).map .hole)

/-! ## The kept word -/

/-- A row as a number: four bits an argument, the one asked first lowest; how many at bit 24. -/
def rowW (r : List Nat) : Nat := r.foldr (fun j n => j + 16 * n) 0 + r.length * 2 ^ 24

/-- The row that a number says: `none`, refused (seven in the count's place). -/
def rowR (x : Nat) : Option (List Nat) :=
  if x / 2 ^ 24 % 8 = 7 then none else some ((List.range (x / 2 ^ 24 % 8)).map fun i => x / 16 ^ i % 16)

/-- **A kept word is right**: it is empty, or it names a term `W` (the low half) whose constants stand in the environment `P` and a number `m` of arguments (the five highest bits), and
the row in it, if it is not refused, is right for them, wherever the term stands under some number of binders (a context may give a variable a number below those of its type: no depth is
one for the term then, and nothing is asked). -/
def MaskWordOK (P : Env) (st : ConLecheX86.Model.Store) (x : BitVec 64) : Prop :=
  x = 0#64 ∨ ∃ W, st.decodeE (x.toNat % 2 ^ 32) = some W ∧ ConLecheX86.Model.ResT P W ∧ ∀ r, rowR (x.toNat / 2 ^ 32) = some r →
    (∃ d, W.WScoped d) → MaskRow P W (x.toNat / 2 ^ 59) r

end ConLecheX86.Link
