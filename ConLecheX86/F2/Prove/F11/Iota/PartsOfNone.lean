import ConLecheX86.F2.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.PartsOfNone

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

variable [XHost] (T : TierI)

/-! ## The frame's cells as plain regions -/

/-! ## The shared tail `b7` -/

theorem po_ret_tail {nd : Nat} {a : IArgs T PO} {R : SepProp} {ra : Int64} {t st : MachineData}
    (v : Option IIotaParts) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (b : BitVec 64) (c0 c1 c2 c3 c4 : SepProp)
    (hb : b = t.regs.rsp.toBitVec - 72#64)
    (hlo : a.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat)
    (hc0 : c0 ⊢ memRegion b 8) (hc1 : c1 ⊢ memRegion (b + 8#64) 8) (hc2 : c2 ⊢ memRegion (b + 16#64) 8)
    (hc3 : c3 ⊢ memRegion (b + 24#64) 8) (hc4 : c4 ⊢ memRegion (b + 32#64) 8)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (@iotaPartsOfAtF2 RState T.I a.a.rr a.a.rP a.a.nIdx a.a.i a.a.rl a.σ = .ok (v, σ') ∧
      (sigPO nd).res v σ' st.noMem ∧ KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl) ∧
      x'.env = a.x.env)
    (hm : st.dmem ⊨ ConLecheX86.Prove.F11.Iota.PartsOf.FrameP ra t b c0 c1 c2 c3 c4 ∗
      ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
        (a.a.base ↦₆₄* a.a.ws) ∗ (sigPO nd).out a.a v st.noMem a.rt rt' ∗
        memRegion a.lo (b.toNat - a.lo.toNat)) ∗ R)) :
    (iotaPartsOfC T nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T v σ' x' φ' rt' hrsp hdf hsaved hkept hres (Satisfies.mono ?_ hm)
  subst hb
  have e72 : t.regs.rsp.toBitVec - 72#64 + 72#64 = t.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e64 : t.regs.rsp.toBitVec - 72#64 + 64#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e56 : t.regs.rsp.toBitVec - 72#64 + 56#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e48 : t.regs.rsp.toBitVec - 72#64 + 48#64 = t.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : t.regs.rsp.toBitVec - 72#64 + 40#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : t.regs.rsp.toBitVec - 72#64 + 32#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 72#64 + 24#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 72#64 + 16#64 = t.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 72#64 + 8#64 = t.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine entails_trans (sepConj_mono_left
    (ConLecheX86.Prove.F11.Iota.PartsOf.frameP_cells (t.regs.rsp.toBitVec - 72#64) c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4)) ?_
  rw [ConLecheX86.Prove.F11.Iota.PartsOf.frame9 (lo := a.lo) (r := t.regs.rsp.toBitVec) hlo]
  simp only [sigPO, e72, e64, e56, e48, e40, e32, e24, e16, e8]
  xent

/-! ## The region of the cut `.none` -/

set_option maxHeartbeats 4000000 in
theorem r_none {k : Nat} (hk : XInfixAt PartsOfT.code k) (nd : Nat)
    (a : IArgs T PO) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T nd a R ra t).Region ((iotaPartsOfC T nd).Outcome 0 a R ra t) .none := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, hal16, s0, hs0, hs014, hs015, h12, h13, hargs, hacc⟩, hmodel⟩ := hpre
  obtain ⟨⟨hS0, hB0, hregs, hrep, hφ, hlim, hneed, hroom⟩, hrt0⟩ := id hargs
  obtain ⟨hka, hra, hxacc, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have h72 : a.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea'.guard (by lia)
  have hsr' : RdOK s.regs.rsp.toBitVec 80 := by rw [hsp]; exact hsr
  have hsw' : WrOK s.regs.rsp.toBitVec 80 := by rw [hsp]; exact hsw
  have hS : s.regs.r14.toBitVec = a.S := by rw [h14t, ← hs014]; exact hS0
  have hwr944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS]; exact hra.2.1
  have hrd944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := RdOK.of_wr hwr944
  have ha72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [hsp]
  simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, IbRoom, ha72]
  rw [← hS]
  xrun hk
  xend
  have hb8 : t.regs.rsp.toBitVec - 72#64 + 8#64 = t.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hb16 : t.regs.rsp.toBitVec - 72#64 + 16#64 = t.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hb24 : t.regs.rsp.toBitVec - 72#64 + 24#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hb32 : t.regs.rsp.toBitVec - 72#64 + 32#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine po_ret_tail T none a.σ a.x a.φ a.rt (t.regs.rsp.toBitVec - 72#64)
    ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ a.rt)
    ((t.regs.rsp.toBitVec - 64#64) ↦₆₄ BitVec.ofNat 64 (nFOf a))
    (memRegion (t.regs.rsp.toBitVec - 56#64) 8)
    (memRegion (t.regs.rsp.toBitVec - 48#64) 8)
    (memRegion (t.regs.rsp.toBitVec - 40#64) 8)
    rfl h72 (pointsTo64_memRegion _ _) (by rw [hb8] <;> exact pointsTo64_memRegion _ _)
    (by rw [hb16] <;> exact entails_refl _) (by rw [hb24] <;> exact entails_refl _)
    (by rw [hb32] <;> exact entails_refl _)
    ?_ hdf ⟨rfl, rfl, rfl, rfl, h14t, h15t⟩ hkept
    ⟨⟨hmodel, ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ h => nomatch h⟩, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl a.x), hka,
      Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, rfl⟩ ?_
  · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show m ⊨ _
    rw [hS, ← ha72] at hm
    simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, IbRoom, sigPO, eq_self_iff_true, pure_true, emp_sepConj, sepConj_emp]
    xsep hm

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
