import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.F9.ClCheckCapSmall
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Prove.F10.HoistSpecC16
import ConLecheX86.Compose.FrPost.HalfMT

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.FrPostM.HalfMT (XT)
open ConLecheX86.Prove.F10.HoistC16 (hoistV HImg HCells depsA depsBytes)

namespace ConLecheX86.Compose.Supply.PartCarve

variable [XHost]

omit [XHost] in
theorem ptw32_eq : ∀ (vs : List (BitVec 32)) (a : BitVec 64),
    ConLecheX86.Prove.Store.pointsToWords32 a vs = (a ↦₃₂* vs)
  | [], _ => rfl
  | v :: vs, a => by
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons,
      ptw32_eq vs (a + 4#64)]

omit [XHost] in
/-- The rearrangement the carve needs, over ABSTRACT atoms: the
three arrays `A1 A2 A3` and the area `Ar` come out together, the two state words `W1 W2` and the deps table
`Dp` go together. -/
theorem carve_perm (A1 A2 A3 W1 W2 Ar Dp : SepProp) :
    (A1 ∗ (A2 ∗ (A3 ∗ (W1 ∗ (W2 ∗ (Ar ∗ Dp)))))) = ((A1 ∗ (A2 ∗ (A3 ∗ Ar))) ∗ (W1 ∗ (W2 ∗ Dp))) := by
  ac_rfl

end ConLecheX86.Compose.Supply.PartCarve
