import X86WP

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Compose

/-- The copy's place and the word 0. -/
def Again0 (W : BitVec 64) : SepProp := memRegion (W + 57737216#64) 4096 ∗ ((W + 57741312#64) ↦₆₄ 0#64)

/-- The copy's place and any word. -/
def AgainAny (W : BitVec 64) : SepProp := memRegion (W + 57737216#64) 4096 ∗ ∃∗ v : BitVec 64, ((W + 57741312#64) ↦₆₄ v)

theorem again0_any (W : BitVec 64) : Again0 W ⊢ AgainAny W :=
  sepConj_mono_right (sepExists_intro (P := fun v : BitVec 64 => (W + 57741312#64) ↦₆₄ v) 0#64)

end ConLecheX86.F2.Compose
