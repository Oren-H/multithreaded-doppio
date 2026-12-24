import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.KCallees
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

namespace ConLecheX86.F2.Compose.Bridge.RfvCanonK

variable [XHost]

abbrev CanonOK (M : BitVec 64) (mws : List (BitVec 64)) (pfvs : List (BitVec 32)) : Prop :=
  mws.length = 5 ∧ mws.getD 0 0#64 = 3#64 ∧ (mws.getD 2 0#64).toNat = pfvs.length ∧ RdOK M 40 ∧
    RdOK (mws.getD 1 0#64) (4 * pfvs.length)

def ownC (mws : List (BitVec 64)) (pfvs : List (BitVec 32)) {V : Tables2}
    (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t : MachineData) : SepProp :=
  ⌜x.F = .canon (pfvs.map BitVec.toNat) ∧ CanonOK t.regs.rdi.toBitVec mws pfvs⌝ ∗
    ((t.regs.rdi.toBitVec ↦₆₄ᵣ* mws) ∗ ((mws.getD 1 0#64) ↦₃₂ᵣ* pfvs))

theorem lends_ownC (mws : List (BitVec 64)) (pfvs : List (BitVec 32)) {V : Tables2}
    (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t : MachineData) :
    Lends (ownC mws pfvs x t) (Rfv.FvRO t.regs.rdi.toBitVec x.F) :=
  Lends.mono ((Lends.pure _).sepConj (Lends.ro ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_w32 _ _))))
    (pure_elim fun ⟨hF, h5, h0, h2, hrd, hrdL⟩ => by
      rw [hF]
      refine Entails.sepExists_right mws (entails_trans ?_ (pure_intro ⟨h5, h0, by rw [List.length_map]; exact h2, hrd⟩))
      refine sepConj_mono_right ?_
      unfold HsRO
      exact Entails.sepExists_right pfvs (pure_intro ⟨rfl, hrdL⟩))

theorem ownC_of {mws : List (BitVec 64)} {pfvs : List (BitVec 32)} {V : Tables2}
    {x : ConLecheX86.F2.Prove.F11.Rfv.TA V} {t : MachineData}
    (hF : x.F = .canon (pfvs.map BitVec.toNat)) (hok : CanonOK t.regs.rdi.toBitVec mws pfvs) :
    ownC mws pfvs x t = ((t.regs.rdi.toBitVec ↦₆₄ᵣ* mws) ∗ ((mws.getD 1 0#64) ↦₃₂ᵣ* pfvs)) :=
  pure_sepConj_of_true ⟨hF, hok⟩ _

theorem lent_meetsC (mws : List (BitVec 64)) (pfvs : List (BitVec 32)) {V : Tables2} {dm dd d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd).Meets d e) :
    (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd) (ownC mws pfvs) (qF V) (qF' V)).Meets d e :=
  meets_lend h (ownC mws pfvs) (fun x t => Rfv.FvRO t.regs.rdi.toBitVec x.F) (qF V) (qF' V)
    (fun x t => lends_ownC mws pfvs x t)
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

abbrev IxC : Type := StoreTImg × Store × Nat × List (BitVec 64) × List (BitVec 32)

/-- The native's contract at an index, lent and with the stack area. -/
abbrev natCC (dm : Nat) (i : IxC) : Contract (ConLecheX86.F2.Prove.F11.Rfv.TA (rfvV i.1 i.2.1) × BitVec 64) :=
  withArea (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV i.1 i.2.1) dm i.2.2.1) (ownC i.2.2.2.1 i.2.2.2.2)
    (qF (rfvV i.1 i.2.1)) (qF' (rfvV i.1 i.2.1))) (i.2.2.1 + 32)

theorem natUC_meets {dm : Nat}
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32)
        (Kraken.Labels.label! "ib_replace_fvars")) :
    (uC (natCC dm)).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  uC_meets fun i => meets_area (lent_meetsC i.2.2.2.1 i.2.2.2.2 (h i.1 i.2.1 i.2.2.1))

/-! ## Step 4: the knot form -/

section Knot

variable {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

end Knot

end ConLecheX86.F2.Compose.Bridge.RfvCanonK
