import ConLecheX86.Compose.Bridge.RfvIC
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Compose.Bridge.MentAnyI
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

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
open ConLecheX86.F2.Compose.Bridge.MentAnyI (keptAcc_keptOf)
open ConLecheX86.Compose.Bridge.RfvIC (roPlain_FvmRO fvmRO_fvRO IxI perm_preI perm_postI)

namespace ConLecheX86.F2.Compose.Bridge.RfvIC

variable [XHost]

/-! ## Step 1: the caller's read-only record lends as the native's -/

def ownRO (mws : List (BitVec 64)) {V : Tables2} (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t : MachineData) :
    SepProp :=
  ConLecheX86.Prove.F11.G4.FvmRO t.regs.rdi.toBitVec mws x.F

/-- **The read-only record lends itself** as the native's `FvRO`. -/
theorem lends_ownRO (mws : List (BitVec 64)) {V : Tables2} (x : ConLecheX86.F2.Prove.F11.Rfv.TA V)
    (t : MachineData) :
    Lends (ownRO mws x t) (Rfv.FvRO t.regs.rdi.toBitVec x.F) :=
  Lends.mono (Lends.ro (roPlain_FvmRO _ _ _)) (fvmRO_fvRO _ _ _)

theorem lent_meetsI (mws : List (BitVec 64)) {V : Tables2} {dm dd d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd).Meets d e) :
    (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd) (ownRO mws) (qF V) (qF' V)).Meets d e :=
  meets_lend h (ownRO mws) (fun x t => Rfv.FvRO t.regs.rdi.toBitVec x.F) (qF V) (qF' V)
    (fun x t => lends_ownRO mws x t)
    (fun x t => by
      simp only [ConLecheX86.F2.Prove.F11.Rfv.rfvTopC, qF]
      rw [sepConj_comm]
      simp only [sepConj_assoc]
      exact entails_refl _)
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
      Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => post_keep3)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (storeCells_noRO _ _ _)
        (SepProp.NoRO.sepConj (V.noro _ _) (walkCells_noRO _ _ _ _ _))))

/-! ## Steps 2 and 3: the stack area and the union over the entry's view, reservation and words -/

/-- The native's contract at an index, lent and with the stack area. -/
abbrev natCI (dm : Nat) (i : IxI) :
    Contract (ConLecheX86.F2.Prove.F11.Rfv.TA (rfvV i.1 i.2.1) × BitVec 64) :=
  withArea (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV i.1 i.2.1) dm i.2.2.1) (ownRO i.2.2.2)
    (qF (rfvV i.1 i.2.1)) (qF' (rfvV i.1 i.2.1))) (i.2.2.1 + 32)

theorem natUI_meets {dm : Nat}
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32)
        (Kraken.Labels.label! "ib_replace_fvars")) :
    (uC (natCI dm)).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  uC_meets fun i => meets_area (lent_meetsI i.2.2.2 (h i.1 i.2.1 i.2.2.1))

/-! ## Step 4: the I-form -/

section Ib

variable {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (K : EnvV → Nat → Bool → KnotH)
  (I : IndCtx RState)
  (I_eq : I = ConLecheX86.F2.Prove.F11.indCtxK K IndCtx.checkConstantVal false)
  (cn : ∀ (S B : BitVec 64) (x : KImg (wholeKView L)), (KCells (wholeKView L) S B x).NoRO)

end Ib

end ConLecheX86.F2.Compose.Bridge.RfvIC
