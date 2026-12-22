module

public import ConLecheX86.M3a.RedBase
public import ConLecheX86.M3a.LevelInst

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

namespace Red

/-- con-leche `Level.subst ks us u` on ONE level handle: the walk `substLW` (the machine's
`lvl_subst`). -/
def substLH (ks us : List Handle) (u : Handle) : RM Handle :=
  runW (fun st => substLW st ks us u)

end Red

end ConLecheX86.Model
