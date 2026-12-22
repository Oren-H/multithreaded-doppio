import ConLecheX86.M3a.RedBase
import ConLecheX86.M1.Link

namespace ConLecheX86.Prove.F7.Slc

open ConLecheX86.Model

open ConLeche ConLecheX86.Model.Store ConLecheX86.Link

/-! ## Intern hits on the store -/

/-! ## The monad -/

theorem run_bind_eq {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {a : α}
    {r : Except Stop (β × RState)} (hx : x.run s = .ok (a, s')) (hr : (f a).run s' = r) :
    (x >>= f).run s = r := by
  rw [StateT.run_bind, hx]
  exact hr

/-! ## Hits in the monad -/

/-! ## The fold -/

/-! ## The bridge -/

end ConLecheX86.Prove.F7.Slc
