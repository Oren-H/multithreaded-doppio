import ConLecheX86.Prove.F11.Drv.FreshCtors33

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.Prove.F11.Drv.RecsTailTie

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

section Posts

variable {σ : Type} [IndCtx σ]

end Posts

/-- **t2: per group to per constructor**, at a free predicate: what holds of every constructor of every group of
`p.ctorGroups` holds of every constructor of `p.allCtors`. -/
theorem allCtors_of_ctorGroups {p : BlockShape} {P : CValH × Nat → Prop}
    (h : ∀ g ∈ p.ctorGroups, ∀ c ∈ g.2, P c) : ∀ c ∈ p.allCtors, P c := by
  intro c hc
  unfold BlockShape.allCtors at hc
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  exact h (m.cvT.name, m.ctors) (List.mem_map.mpr ⟨m, hm, rfl⟩) c hcl

end ConLecheX86.Prove.F11.Drv.RecsTailTie
