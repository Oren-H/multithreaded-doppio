module

public import ConLecheX86.M4a.Arms
public import ConLecheX86.M4a.EnvLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

def installStore (st : Store) (E : EnvT) (wk : Wk) (c : CInfoH) : Store :=
  let r := E.pushConst st c
  if litNameH wk c.cv.name then
    r.1.setLitRes (natLitH r.1 (EnvV.ofT r.2 wk) wk) (litFlagsH r.1 (EnvV.ofT r.2 wk) wk)
  else r.1

/-- `installH` is `installStore` on the core's store and `pushConst` on the table. -/
theorem installH_eq (C : CoreI) (c : CInfoH) (σ : DS C) :
    Arms.installH C c σ =
      .ok ((), { σ with
        core := (C.withStore σ.core (installStore (C.store σ.core) σ.env σ.wk c)),
        env := (σ.env.pushConst (C.store σ.core) c).2 }) := by
  rfl

end ConLecheX86.Link
