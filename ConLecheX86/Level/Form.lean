module

public import ConLecheX86.Level.FlatDef
public import ConLecheX86.Level.Nf

@[expose] public section

namespace ConLecheX86.Level

open ConLeche (Level)

/-- **The two forms, one behind the other.** -/
def form (l r : Level) : Nat := if Flat.flatCode l r = 0 then Nf.nfCode l r else Flat.flatCode l r

end ConLecheX86.Level
