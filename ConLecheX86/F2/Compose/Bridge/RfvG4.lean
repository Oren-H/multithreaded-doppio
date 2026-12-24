import ConLecheX86.Compose.Bridge.RfvG4
import ConLecheX86.F2.Compose.Bridge.RfvCanonK
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.F2.Compose.Bridge (freshT wTg dwT FreshFrom storeStep_of_fresh)
open ConLecheX86.F2.Compose.Bridge.RfvK

namespace ConLecheX86.F2.Compose.Bridge.RfvG4

variable [XHost]

def replaceFVarsRK (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) :
    Contract (KArgs T.V ConLecheX86.Prove.F11.G4.RfA) :=
  ConLecheX86.F2.Prove.F7.rmC T.V
    { regs := ConLecheX86.Compose.Bridge.RfvG4.RfA.regsF, res := resH,
      xcells := fun x => ConLecheX86.Prove.F11.G4.FvmRO x.mA x.mws x.f, need := nd }
    (fun x _ _ => @replaceFVarsF2 RState T.I x.f x.e) fuelTop

/-! ## Step 1: the read-only record lends as the native's -/

def ownG (mws : List (BitVec 64)) {V : Tables2} (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t : MachineData) :
    SepProp :=
  ConLecheX86.Prove.F11.G4.FvmRO t.regs.rdi.toBitVec mws x.F

/-- **The lent contract**: `rfvTopC V` with the read-only record held by the caller. -/
theorem lent_meetsG (mws : List (BitVec 64)) {V : Tables2} {dm dd d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd).Meets d e) :
    (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd) (ownG mws) (qF V) (qF' V)).Meets d e :=
  meets_lend h (ownG mws) (fun x t => Rfv.FvRO t.regs.rdi.toBitVec x.F) (qF V) (qF' V)
    (fun x t => ConLecheX86.Compose.Bridge.RfvG4.lends_fvmRO t.regs.rdi.toBitVec mws x.F)
    (fun x t => by
      simp only [ConLecheX86.F2.Prove.F11.Rfv.rfvTopC, qF]
      rw [sepConj_comm]
      simp only [sepConj_assoc]
      exact entails_refl _)
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
      Lend.post_sepExists fun _ => post_keep3)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (storeCells_noRO _ _ _)
        (SepProp.NoRO.sepConj (V.noro _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (ConLecheX86.F2.Prove.Walk.twoCells_noro _ _)))))

abbrev IxG : Type := StoreTImg × Store × Nat × List (BitVec 64)

/-- The native's contract at an index, lent and with the stack area. -/
abbrev natCG (dm : Nat) (i : IxG) : Contract (ConLecheX86.F2.Prove.F11.Rfv.TA (rfvV i.1 i.2.1) × BitVec 64) :=
  withArea (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV i.1 i.2.1) dm i.2.2.1) (ownG i.2.2.2)
    (qF (rfvV i.1 i.2.1)) (qF' (rfvV i.1 i.2.1))) (i.2.2.1 + 32)

theorem natUG_meets {dm : Nat}
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32)
        (Kraken.Labels.label! "ib_replace_fvars")) :
    (uC (natCG dm)).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  uC_meets fun i => meets_area (lent_meetsG i.2.2.2 (h i.1 i.2.1 i.2.2.1))

/-! ## Step 4: the knot form -/

section Knot

variable {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

end Knot

end ConLecheX86.F2.Compose.Bridge.RfvG4
