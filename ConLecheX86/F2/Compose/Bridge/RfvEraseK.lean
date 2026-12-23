import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.LiftModel
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.StoreTables2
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
open_if_ns ConLecheX86.F2.Compose.Bridge.RfvK

namespace ConLecheX86.F2.Compose.Bridge.RfvEraseK
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

abbrev EraseOK (M : BitVec 64) (mws : List (BitVec 64)) : Prop :=
  mws.length = 5 ∧ mws.getD 0 0#64 = 2#64 ∧ RdOK M 40

def ownE (mws : List (BitVec 64)) {V : Tables2} (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t : MachineData) : SepProp :=
  ⌜x.F = .erase ∧ EraseOK t.regs.rdi.toBitVec mws⌝ ∗ (t.regs.rdi.toBitVec ↦₆₄* mws)

theorem lends_ownE (mws : List (BitVec 64)) {V : Tables2} (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t : MachineData) :
    Lends (ownE mws x t) (Rfv.FvRO t.regs.rdi.toBitVec x.F) :=
  Lends.mono ((Lends.pure _).sepConj (Lends.pointsToWords64 _ _)) (pure_elim fun ⟨hF, h5, h0, hrd⟩ => by
    rw [hF]
    exact Entails.sepExists_right mws (pure_intro ⟨h5, h0, hrd⟩))

theorem ownE_of {mws : List (BitVec 64)} {V : Tables2} {x : ConLecheX86.F2.Prove.F11.Rfv.TA V} {t : MachineData} (hF : x.F = .erase)
    (hok : EraseOK t.regs.rdi.toBitVec mws) : ownE mws x t = (t.regs.rdi.toBitVec ↦₆₄* mws) :=
  pure_sepConj_of_true ⟨hF, hok⟩ _

theorem lent_meetsE (mws : List (BitVec 64)) {V : Tables2} {dm dd d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd).Meets d e) :
    (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd) (ownE mws) (qF V) (qF' V)).Meets d e :=
  meets_lend h (ownE mws) (fun x t => Rfv.FvRO t.regs.rdi.toBitVec x.F) (qF V) (qF' V)
    (fun x t => lends_ownE mws x t)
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

abbrev IxE : Type := StoreTImg × Store × Nat × List (BitVec 64)

/-- The native's contract at an index, lent and with the stack area. -/
abbrev natCE (dm : Nat) (i : IxE) : Contract (ConLecheX86.F2.Prove.F11.Rfv.TA (rfvV i.1 i.2.1) × BitVec 64) :=
  withArea (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV i.1 i.2.1) dm i.2.2.1) (ownE i.2.2.2) (qF (rfvV i.1 i.2.1))
    (qF' (rfvV i.1 i.2.1))) (i.2.2.1 + 32)

theorem natUE_meets {dm : Nat}
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars")) :
    (uC (natCE dm)).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  uC_meets fun i => meets_area (lent_meetsE i.2.2.2 (h i.1 i.2.1 i.2.2.1))

/-! ## Step 4: the knot form -/

section Knot

variable {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

end Knot

end ConLecheX86.F2.Compose.Bridge.RfvEraseK
