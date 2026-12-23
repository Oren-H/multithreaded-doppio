import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F11.TierCall
import X86WP.Heap.Lend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P5.Lend

variable (V : KView) [XHost]

/-- Weakening the precondition of `wpS`. -/
theorem wpS_pre {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  fun m hm => h m (SepProp.Satisfies.mono he hm)

omit [XHost] in
theorem knotWords_noRO (S lim : BitVec 64) (φ : Nat) (e : Bool) : SepProp.NoRO (KnotWords S lim φ e) := by
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.pointsTo64 _ _))

/-! ## Owned cells as regions -/

end ConLecheX86.Prove.F11.G4.P5.Lend
