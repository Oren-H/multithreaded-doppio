module

public import ConLecheX86.M3b.Runs
public import ConLecheX86.M3a.RedLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {α : Type} {s₀ : RState} {m : RM α} {Q : Store → α → Prop}

theorem Runs.asks (h : Runs P env fe s₀.asked m Q) : Runs P env fe s₀ (Model.asks m) Q := h

theorem Runs.asksIf {b : Bool} (h1 : Runs P env fe s₀.asked m Q) (h2 : Runs P env fe s₀ m Q) : Runs P env fe s₀ (Model.asksIf b m) Q := by
  cases b
  · exact h2
  · exact h1

end ConLecheX86.Link
