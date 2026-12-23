import ConLecheX86.Prove.F9.DeclIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)

namespace ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- **The view's `Inv` at a `wpS` goal**: if the precondition entails the view at `σ g` beside a frame,
the proof may assume `Inv σ g` - `wpS` hands a memory satisfying the precondition, and `inv_of` reads `Inv` off
it. -/
theorem wpS_of_inv (I : ConLecheX86.Prove.F9.Decl.Iface) {S B : BitVec 64} {σ : I.P.St} {g : I.G}
    {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} (hP : P ⊢ I.V S B σ g ∗ F) (h : I.Inv σ g → wpS p Q E s P.Satisfies) :
    wpS p Q E s P.Satisfies := by
  intro m hm
  obtain ⟨hh, hph, hk⟩ := hm
  exact h (I.inv_of S B σ g m F ⟨hh, hP hh hph, hk⟩) m ⟨hh, hph, hk⟩

end ConLecheX86.Prove.F11.Blk
