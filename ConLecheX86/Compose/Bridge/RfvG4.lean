import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.Leaf.CloseTeleRK

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace
open ConLecheX86.Compose.Bridge (withArea meets_area freshT wTg dwT FreshFrom storeStep_of_fresh)
open ConLecheX86.Compose.Bridge.RfvK

namespace ConLecheX86.Compose.Bridge.RfvG4

/-! ## The callers' registers with the map's liveness -/

/-- **`G4.RfA.regs` with `FvMapOK` as its last conjunct**: `rdi` the
record, `rsi` the term (zero-extended, live), every handle the map hands out decodes. -/
def RfA.regsF (σ : RState) (x : G4.RfA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.mA ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ Replace.FvMapOK σ.store x.f

variable [XHost]

/-! ## Step 1: the read-only record lends as the native's -/

/-- `G4.FvmRO` is all read-only cells. -/
theorem roPlain_fvmRO (M : BitVec 64) (mws : List (BitVec 64)) : ∀ F : FvMap, ROPlain (G4.FvmRO M mws F)
  | .canon _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_hs _ _))
  | .keyMap _ _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
      ((roPlain_hs _ _).sepConj (roPlain_hs _ _)))
  | .holeImg _ _ _ => ROPlain.pure _
  | .erase => ROPlain.pure _

/-- **The callers' read-only record lends** as the native's `FvRO` (witness `mws` at `.canon` and `.keyMap`; the
other maps are `⌜False⌝`). -/
theorem lends_fvmRO (M : BitVec 64) (mws : List (BitVec 64)) : ∀ F : FvMap, Lends (G4.FvmRO M mws F) (Rfv.FvRO M F)
  | .canon pfvs => Lends.mono (Lends.ro (roPlain_fvmRO M mws (.canon pfvs)))
      (Entails.sepExists_right mws (entails_refl _))
  | .keyMap ds holes => Lends.mono (Lends.ro (roPlain_fvmRO M mws (.keyMap ds holes)))
      (Entails.sepExists_right mws (entails_refl _))
  | .holeImg _ _ _ => fun _ hh => hh.2.elim
  | .erase => fun _ hh => hh.2.elim

/-! ## Step 4: the knot form -/

section Knot

variable (L : WholeLaws)

end Knot

end ConLecheX86.Compose.Bridge.RfvG4
