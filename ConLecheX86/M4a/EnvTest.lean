module

public import ConLecheX86.M4a.Core

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- **The pure test `f` of the environment** that the view `V` stands for, the state unchanged; a view that does not
decode is a give-up. -/
def envTestH (C : CoreI) (V : EnvV) (f : Env → Bool) : WM C.CS Bool := fun s =>
  match V.decode (C.store s) with
  | some env => .ok (f env, s)
  | none => .error .exhausted

/-- The test at a view that stands for `env` is con-leche's. -/
theorem envTestH_eq {C : CoreI} {V : EnvV} {f : Env → Bool} {s : C.CS} {env : Env}
    (h : EnvOKV (C.store s) V env) : envTestH C V f s = .ok (f env, s) := by
  simp only [envTestH, h.decode]

end ConLecheX86.Model
