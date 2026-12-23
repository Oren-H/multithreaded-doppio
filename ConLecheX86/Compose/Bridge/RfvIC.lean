import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Compose.Bridge.MentAnyI

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace
open ConLecheX86.Compose.Bridge (withArea meets_area freshT wTg dwT FreshFrom storeStep_of_fresh)
open ConLecheX86.Compose.Bridge.RfvK
open ConLecheX86.Compose.Bridge.WalkFuelK (ent_of_eq)
open ConLecheX86.Compose.Bridge.MentAnyI (keptAcc_keptOf)

namespace ConLecheX86.Compose.Bridge.RfvIC

variable [XHost]

/-! ## Step 1: the caller's read-only record lends as the native's -/

/-- **The caller's record is read-only through and through**: the pure facts, the five words at `mA`, and the
handle lists they reach. (`⌜False⌝` for the kinds group 4 does not pass.) -/
theorem roPlain_FvmRO (mA : BitVec 64) (mws : List (BitVec 64)) (f : FvMap) :
    ROPlain (G4.FvmRO mA mws f) := by
  match f with
  | .canon pfvs =>
    exact (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_hs _ _))
  | .keyMap ds holes =>
    exact (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
      ((roPlain_hs _ _).sepConj (roPlain_hs _ _)))
  | .holeImg ctx prog n => exact ROPlain.pure _
  | .erase => exact ROPlain.pure _

/-- **The caller's record IS the native's**, at the word list the caller names. -/
theorem fvmRO_fvRO (mA : BitVec 64) (mws : List (BitVec 64)) (f : FvMap) :
    G4.FvmRO mA mws f ⊢ Rfv.FvRO mA f := by
  match f with
  | .canon pfvs => exact Entails.sepExists_right mws (entails_refl _)
  | .keyMap ds holes => exact Entails.sepExists_right mws (entails_refl _)
  | .holeImg ctx prog n => exact fun _ h => h.2.elim
  | .erase => exact fun _ h => h.2.elim

/-! ## Steps 2 and 3: the stack area and the union over the entry's view, reservation and words -/

abbrev IxI : Type := StoreTImg × Store × Nat × List (BitVec 64)

/-! ## Step 4: the I-form -/

omit [XHost] in
theorem perm_preI (A B C D E W1 W2 W3 Lm Fu To Rm O M : SepProp) :
    ((A ∗ B ∗ C ∗ D ∗ E ∗ W1 ∗ W2 ∗ W3) ∗ (Lm ∗ Fu ∗ To) ∗ Rm ∗ O ∗ M) =
      (((O ∗ A ∗ B ∗ Lm ∗ W2 ∗ W1 ∗ W3) ∗ M) ∗ C ∗ D ∗ E ∗ Fu ∗ To ∗ Rm) := by
  ac_nf

omit [XHost] in
/-- The return's memory, reordered. -/
theorem perm_postI (A B C D E W1 W2 W3 Lm Fu To Rm O M : SepProp) :
    (O ∗ A ∗ B ∗ (Lm ∗ W2 ∗ W1 ∗ W3) ∗ M ∗ C ∗ D ∗ E ∗ Fu ∗ To ∗ Rm) =
      ((A ∗ B ∗ C ∗ D ∗ E ∗ W1 ∗ W2 ∗ W3) ∗ (Lm ∗ Fu ∗ To) ∗ Rm ∗ O ∗ M) := by
  ac_nf

section Ib

variable (L : WholeLaws) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (I_eq : I = indCtxK K IndCtx.checkConstantVal false)
  (cn : ∀ (S B : BitVec 64) (x : KImg (wholeKView L)), (KCells (wholeKView L) S B x).NoRO)

end Ib

end ConLecheX86.Compose.Bridge.RfvIC
