import ConLeche.Kernel.CoreDefs

open ConLeche

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape

/-- One row of the check: the slot of the name, the slot of the pinned type, and whether the declaration has one level
parameter (else none). -/
structure Shape where
  n : Nat
  t : Nat
  u : Bool

/-- **The rows of `lit_shape_ok`**, in the order of its compares: slot `i` is the word at `S + 8192 + 4 i`. -/
def shapes : List Shape :=
  [⟨3, 73, false⟩, ⟨4, 69, false⟩, ⟨5, 74, false⟩, ⟨16, 73, false⟩, ⟨100, 1704, false⟩, ⟨18, 77, true⟩, ⟨19, 78, true⟩,
    ⟨20, 79, true⟩, ⟨94, 73, false⟩, ⟨95, 1696, false⟩, ⟨96, 77, true⟩, ⟨97, 1697, true⟩, ⟨98, 73, false⟩,
    ⟨99, 1698, false⟩]

/-- A row with the values its slots stand for. -/
structure ShapeV where
  s : Shape
  N : Name
  E : Expr

/-- A fixed shape: no level parameter, and the type is `E`. -/
def k0 (v : ConstantVal) (E : Expr) : Bool := v.levelParams.isEmpty && v.type == E

/-- A shape at one level parameter `p`: the type is `E` at `u := param p`. -/
def k1 (u : Name) (v : ConstantVal) (E : Expr) : Bool :=
  match v.levelParams with
  | [p] => v.type == E.instantiateLevelParams [u] [.param p]
  | _ => false

/-- **The check of a table** (`u`: the level parameter that the pinned types are written with): a name of no row
passes; else its row decides. -/
def shapeOkV (u : Name) (tbl : List ShapeV) (v : ConstantVal) : Bool :=
  match tbl.find? (fun s => s.N == v.name) with
  | none => true
  | some s => if s.s.u then k1 u v s.E else k0 v s.E

end ConLecheX86.F2.Prove.F9.PinsB.LitShape
