import ConLecheX86.F2.Prove.F9.ClCheckCapTierLaw
import ConLecheX86.F2.Flush.TiersZ

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.F2.Flush.Tiers (ArgsZ outUnits scrBase)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap

/-- The words `cap_tiers` is called at, with the arena's units. -/
def argsZ {I : Iface} (TI : TierI I) (us : I.G → List (BitVec 32)) (S B : BitVec 64) (σ : I.P.St) (g : I.G)
    (wt : List (BitVec 32)) : ArgsZ :=
  { toArgs := TI.tw S B σ g, ws := us g ++ wt }

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- **The arena's units in the view and in the room behind it.** -/
structure ArenaI (I : Iface) (TI : TierI I) (Xt : BitVec 64 → BitVec 64 → SepProp)
    (XtO : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp) where
  /-- The units the view holds, from `B` on. -/
  us : I.G → List (BitVec 32)
  /-- The number of units with the room's. -/
  n : Nat
  /-- The view and the room without the state words and the units. -/
  Xr : BitVec 64 → BitVec 64 → I.P.St → I.G → List (BitVec 32) → SepProp
  /-- The second layout differs from the first in the unit at the top alone. -/
  Same : I.P.St → I.G → I.G → Prop
  /-- A live record is live in the second layout. -/
  same_live : ∀ {σ : I.P.St} {g g1 : I.G} {r : I.P.Rec}, Same σ g g1 → I.Live σ g r → I.Live σ g1 r
  v_in : ∀ S B σ g, (∃ b pb rs, I.P.front b pb = .ok (σ, rs)) →
    TI.VT S B σ g ∗ Xt S B ⊢ ∃∗ wt : List (BitVec 32),
      ⌜(us g ++ wt).length = n ∧
        ((TI.tw S B σ g).small ≠ 0 → scrBase (TI.tw S B σ g).P ≤ (TI.tw S B σ g).A → (TI.tw S B σ g).P + 1 < n)⌝ ∗
      (X86WP.Heap.pointsToWords32 B (us g ++ wt) ∗ Xr S B σ g wt)
  v_back : ∀ S B σ g wt, (∃ b pb rs, I.P.front b pb = .ok (σ, rs)) → (us g ++ wt).length = n →
    ((TI.tw S B σ g).small = 0 ∨ scrBase (TI.tw S B σ g).P ≤ (TI.tw S B σ g).A) →
    X86WP.Heap.pointsToWords32 B (outUnits (argsZ TI us S B σ g wt)) ∗ Xr S B σ g wt ⊢
      ∃∗ g1 : I.G, ⌜Same σ g g1 ∧ TI.tw S B σ g1 = TI.tw S B σ g ∧ (∀ lo, I.LoOK g lo → I.LoOK g1 lo)⌝ ∗
        (TI.VT S B σ g1 ∗ XtO S B σ g1)

end ConLecheX86.F2.Prove.F9.ClCheckCap
