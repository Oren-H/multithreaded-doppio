module

public import ConLecheX86.M3b.Ops
public import ConLecheX86.M3a.RM
public import ConLecheX86.M3a.Shared
public import ConLecheX86.M3a.RMLevel
public import ConLecheX86.M4a.Names
public import ConLecheX86.M4a.LitTable
public import ConLecheX86.M3b.ProjGuard

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The literal flags at the view: M4a's `natLitH`, `strLitH` (`strLitKept`: con-leche's `strLitStored` and
`Char.ofNat`) and `byteLitH` (the lookups of the well-known names by their handles, `EnvV.wk`), read on the current
store. -/
@[inline] def EnvV.natLitH (fe : EnvV) : RM Bool := do
  pure (ConLecheX86.Model.natLitH (← get).store fe fe.wk)
@[inline] def EnvV.strLitH (fe : EnvV) : RM Bool := do
  pure (ConLecheX86.Model.strLitH (← get).store fe fe.wk)
@[inline] def EnvV.byteLitH (fe : EnvV) : RM Bool := do
  pure (ConLecheX86.Model.byteLitH (← get).store fe fe.wk)

/-- `strTableOk` / `byteTableOk` at the view (`M4a/LitTable`), read on the current store. -/
@[inline] def EnvV.strTableH (fe : EnvV) : RM Bool := do
  pure (strTableOkH (← get).store fe)
@[inline] def EnvV.byteTableH (fe : EnvV) : RM Bool := do
  pure (byteTableOkH (← get).store fe)

/-- Well-known name handles: M4a's table of the view (`EnvV.wk`, `Wk.get`). -/
@[inline] def nameNat (fe : EnvV) : RM H := pure (fe.wk.get .natName)
@[inline] def nameString (fe : EnvV) : RM H := pure (fe.wk.get .stringName)
@[inline] def nameByteArray (fe : EnvV) : RM H := pure (fe.wk.get .byteArrayName)
@[inline] def nameSorryAx (fe : EnvV) : RM H := pure (fe.wk.get .sorryAxName)
@[inline] def nameEagerReduce (fe : EnvV) : RM H := pure (fe.wk.get .eagerReduceName)

end ConLecheX86.Model
