import ConLecheX86.M4a.Env

open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.Env.Tests

/-- The code of a stored constant's kind in its record. -/
def kindM : CInfoH → Nat
  | .axiomInfo _ => 1
  | .defnInfo .. => 2
  | .thmInfo _ => 3
  | .indInfo .. => 4
  | .ctorInfo .. => 5
  | .recInfo .. => 6

/-- **The shape of the constant stored at `n`**: its kind (`kd = 0`: any), its type, no level parameters (`lp = 0`: not
asked). -/
def shapeM (st : Store) (V : EnvV) (n kd t lp : Nat) : Bool :=
  match V.findV st n with
  | some ci => decide ((kd = 0 ∨ kindM ci = kd) ∧ ci.cv.type = t ∧ (lp = 0 ∨ ci.cv.lps = []))
  | none => false

/-- **The table of `T` at field `i`** names `c` as a level-free constructor of no parameters and `m` fields. -/
def tableM (st : Store) (V : EnvV) (T : Handle) (i : Nat) (c : Handle) (m : Nat) : Bool :=
  match V.findProjV st T i with
  | some e => e.ctor == c && e.numParams == 0 && e.numFields == m && e.levelParams.isEmpty
  | none => false

/-- The body after every leading `∀` of the term at `h`. -/
def piResM (st : Store) (h : Handle) : Handle :=
  match st.viewE? h with
  | some (.forallE _ b) => if _hc : b < h then piResM st b else h
  | _ => h
termination_by h

/-- **`T` is stored as an inductive type whose type ends in a sort that is not zero at every valuation.** -/
def typeValuedM (st : Store) (V : EnvV) (T : Handle) : Bool :=
  match V.findV st T with
  | some (.indInfo cv _) =>
    match st.viewE? (piResM st cv.type) with
    | some (.sort u) =>
      match st.decodeL u with
      | some l => !l.isAlwaysZero
      | none => false
    | _ => false
  | _ => false

/-- The term at `e` is an application of the constant named `b` at no levels. -/
def appOfConstM (st : Store) (b e : Handle) : Bool :=
  match st.viewE? e with
  | some (.app f _) =>
    match st.viewE? f with
    | some (.const c us) => c == b && st.viewLs? us == some []
    | _ => false
  | _ => false

/-- **Field 0 of the structure `T`**: a table entry of `p` parameters and no level parameters, whose type is an
application of the constant `b` (`k ≠ 0`, `b` a name) or the term `b` (`k = 0`), and `T` is a type. -/
def fieldM (st : Store) (V : EnvV) (T p b k : Nat) : Bool :=
  (match V.findProjV st T 0 with
    | some e => e.numParams == p && e.levelParams.isEmpty && (if k = 0 then e.body == b else appOfConstM st b e.body)
    | none => false) && typeValuedM st V T

/-- **`nat_lit_ok`**: `Nat`, `Nat.zero`, `Nat.succ` at their handles `n z s`, with the types `t1 tz ts`. -/
def natLitM (st : Store) (V : EnvV) (n z s t1 tz ts : Handle) : Bool :=
  shapeM st V n 4 t1 1 && shapeM st V z 5 tz 1 && shapeM st V s 5 ts 1

/-- **`byte_tower_ok`**: field 0 of `UInt8` a `BitVec _`, of `BitVec` a `Fin _`, of `Fin` the term `nat`. -/
def byteTowerM (st : Store) (V : EnvV) (uint8 bitVec fin nat : Handle) : Bool :=
  fieldM st V uint8 0 bitVec 1 && fieldM st V bitVec 1 fin 1 && fieldM st V fin 1 nat 0

end ConLecheX86.F2.Prove.Env.Tests
