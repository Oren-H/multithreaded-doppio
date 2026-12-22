module

public import ConLeche.Frontend.ExportC

@[expose] public section

namespace ConLecheX86.Model.Renum

open ConLeche ConLeche.Frontend

/-- The number that stands for a stream number nothing has bound (`2 ^ 64 - 1`). -/
def unbound : Nat := 18446744073709551615

/-- One kind's renumbering: the dense number of each bound stream number, and the next dense number. -/
structure IdRen where
  get : Nat → Option Nat
  next : Nat

def IdRen.word (m : IdRen) (i : Nat) : Nat := (m.get i).getD unbound

/-- The stream number `i` bound to the next dense number. -/
def IdRen.bind (m : IdRen) (i : Nat) : IdRen := ⟨fun j => if j = i then some m.next else m.get j, m.next + 1⟩

/-- The renumbering of a stream whose first `n` numbers are `0, ..., n - 1`: every bound number stands for itself. -/
def IdRen.dense (n : Nat) : IdRen := ⟨fun i => if i < n then some i else none, n⟩

/-- Whether a line may bind the stream number `i`: nothing has bound it, and a dense number is left. -/
def IdRen.free (m : IdRen) (i : Nat) : Bool := (m.get i).isNone && decide (m.next ≠ unbound)

/-- The three kinds' renumberings. -/
structure RenMap where
  names : IdRen
  levels : IdRen
  exprs : IdRen

def RenMap.dense (n l e : Nat) : RenMap := ⟨.dense n, .dense l, .dense e⟩

/-- The start of a stream: name 0 is `anonymous`, level 0 is `zero`, no expression is bound. -/
def RenMap.start : RenMap := .dense 1 1 0

/-- A name record. -/
def nameIds (f : Nat → Nat) : NameRec → NameRec
  | .str p s => .str (f p) s
  | .num p n => .num (f p) n

/-- A level record. -/
def levelIds (f g : Nat → Nat) : LevelRec → LevelRec
  | .succ u => .succ (g u)
  | .max u v => .max (g u) (g v)
  | .imax u v => .imax (g u) (g v)
  | .param n => .param (f n)

/-- An expression record; binder names stay. -/
def exprIds (f g h : Nat → Nat) : ExprRec → ExprRec
  | .bvar k => .bvar k
  | .sort u => .sort (g u)
  | .const n us => .const (f n) (us.map g)
  | .app a b => .app (h a) (h b)
  | .lam n bi t b => .lam n bi (h t) (h b)
  | .forallE n bi t b => .forallE n bi (h t) (h b)
  | .letE n t v b nd => .letE n (h t) (h v) (h b) nd
  | .proj n ix s => .proj (f n) ix (h s)
  | .natVal n => .natVal n
  | .strVal s => .strVal s
  | .byteArrayVal b => .byteArrayVal b

/-- A declaration's common data. -/
def cvIds (f h : Nat → Nat) (c : CVRec) : CVRec := ⟨f c.name, c.levelParams.map f, h c.type⟩

/-- A recursor rule. -/
def ruleIds (f h : Nat → Nat) (r : RuleRec) : RuleRec := ⟨f r.ctor, r.nfields, h r.rhs⟩

/-- An inductive type's record. -/
def typeIds (f h : Nat → Nat) (t : IndTypeRec) : IndTypeRec :=
  { t with cv := cvIds f h t.cv, ctors := t.ctors.map f, all := t.all.map f }

/-- A constructor's record. -/
def ctorIds (f h : Nat → Nat) (c : IndCtorRec) : IndCtorRec :=
  { c with cv := cvIds f h c.cv, induct := c.induct.map f }

/-- A recursor's record. -/
def recIds (f h : Nat → Nat) (r : IndRecRec) : IndRecRec :=
  { r with cv := cvIds f h r.cv, rules := r.rules.map (ruleIds f h), all := r.all.map f }

/-- A declaration record. -/
def declIds (f h : Nat → Nat) : DeclRec → DeclRec
  | .ax cv u => .ax (cvIds f h cv) u
  | .defn cv v hi s => .defn (cvIds f h cv) (h v) hi s
  | .thm cv v => .thm (cvIds f h cv) (h v)
  | .opaq cv v u => .opaq (cvIds f h cv) (h v) u
  | .quot cv k => .quot (cvIds f h cv) k
  | .ind ts cs rs => .ind (ts.map (typeIds f h)) (cs.map (ctorIds f h)) (rs.map (recIds f h))

/-- **One line renumbered**: its used numbers by the renumbering before the line, its own number by the next dense one. -/
def renLine (m : RenMap) : LineRec → Option (LineRec × RenMap)
  | .name i r =>
    if m.names.free i then
      some (.name m.names.next (nameIds m.names.word r), { m with names := m.names.bind i })
    else none
  | .level i r =>
    if m.levels.free i then
      some (.level m.levels.next (levelIds m.names.word m.levels.word r), { m with levels := m.levels.bind i })
    else none
  | .expr i r =>
    if m.exprs.free i then
      some (.expr m.exprs.next (exprIds m.names.word m.levels.word m.exprs.word r), { m with exprs := m.exprs.bind i })
    else none
  | .decl d => some (.decl (declIds m.names.word m.exprs.word d), m)
  | .header => some (.header, m)

/-- **A list of lines renumbered**, in order. -/
def renLines (m : RenMap) : List LineRec → Option (List LineRec × RenMap)
  | [] => some ([], m)
  | r :: rs =>
    match renLine m r with
    | none => none
    | some (r', m') => (renLines m' rs).map fun x => (r' :: x.1, x.2)

end ConLecheX86.Model.Renum
