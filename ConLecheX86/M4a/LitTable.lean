module

public import ConLecheX86.M4a.Names

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- **The table of the structure `T` at field `i`** names `c` as a level-free constructor of no parameters and `m`
fields. -/
def litTableOkH (st : Store) (V : EnvV) (T : Handle) (i : Nat) (c : Handle) (m : Nat) : Bool :=
  match V.findProjV st T i with
  | some e => e.ctor == c && e.numParams == 0 && e.numFields == m && e.levelParams.isEmpty
  | none => false

/-- `strTableOk` at the view. -/
def strTableOkH (st : Store) (V : EnvV) : Bool :=
  litTableOkH st V (V.wk.get .stringName) 1 (V.wk.get .stringOfByteArrayName) 2

/-- `byteTableOk` at the view. -/
def byteTableOkH (st : Store) (V : EnvV) : Bool :=
  litTableOkH st V (V.wk.get .byteArrayName) 0 (V.wk.get .byteArrayMkName) 1

/-- **The constant stored at `n`** has no level parameters and the type at the handle `ty`; with `defn`, it is a
definition. -/
def storedShapeH (st : Store) (V : EnvV) (defn : Bool) (n ty : Handle) : Bool :=
  match V.findV st n with
  | some (.defnInfo cv _ _) => cv.lps.isEmpty && cv.type == ty
  | some c => !defn && (c.cv.lps.isEmpty && c.cv.type == ty)
  | none => false

end ConLecheX86.Model
