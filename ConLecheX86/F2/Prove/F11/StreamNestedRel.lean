import ConLecheX86.F2.Prove.F11.StreamNestedLev
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamNested
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamNested

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamNestedOkCode (code code_eq_text)

set_option linter.unusedSectionVars false

variable (T : TierI) [XHost] (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

/-- A 64-bit cell given back as an owned span. -/
private theorem rel_cell {P X : SepProp} {a v : BitVec 64} (h : P ⊢ (a ↦₆₄ v) ∗ X) : P ⊢ memRegion a 8 ∗ X :=
  SepProp.entails_trans h (sepConj_mono_left (pointsTo64_memRegion a v))

/-- A list of 32-bit cells is the owned span of its bytes. -/
private theorem rel_words32_ent (a : BitVec 64) (ws : List (BitVec 32)) (hb : 4 * ws.length ≤ 2 ^ 64) :
    (a ↦₃₂* ws) ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; omega)]
    refine sepConj_mono ?_ (ih _ (by simp only [List.length_cons] at hb; omega))
    have h4 := pointsToBytes_memRegion a
      [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]
    rw [← pointsTo32_eq] at h4
    exact h4

/-- The written u32 values given back as an owned span. -/
private theorem rel_words32 {P X : SepProp} {a : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    (h : P ⊢ (a ↦₃₂* ws) ∗ X) (hl : ws.length = n) (hb : 4 * n ≤ 2 ^ 64) :
    P ⊢ memRegion a (4 * n) ∗ X := by
  subst hl
  exact SepProp.entails_trans h (sepConj_mono_left (rel_words32_ent a ws hb))

set_option maxHeartbeats 8000000 in
theorem r_rel {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.rel g) := by
  xenter hk
  obtain ⟨hBs, hsp, hrb, hrax, hpsl, hbsl, hmd⟩ := hpre
  obtain ⟨hdf, hkept, h14, h15, hef, hrep, hgeo, hka, hext, hφ, hext_pk, hrt0, hfw, hroom, hfire⟩ := id hBs
  have hlim := hef.hlim
  unfold cStackSlack at hlim
  have hroomB : a.lim.toNat + 40 + bsz T g a.a ≤ t.regs.rsp.toBitVec.toNat := hrb
  have hbsz32 : 32 + 4 * (g.pins.length + nB a.a) ≤ bsz T g a.a := by unfold bsz; omega
  have hbsz64 : bsz T g a.a < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; omega
  have hbpN : (bp T g a t).toNat = t.regs.rsp.toBitVec.toNat - (40 + bsz T g a.a) := by
    unfold bp; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt; omega
  have hrspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - (40 + bsz T g a.a) := by
    rw [hsp]; exact hbpN
  obtain ⟨hsr0, hsw0⟩ := hef.harea.guard (slack := 40 + bsz T g a.a) (by omega)
  have hsr : RdOK s.regs.rsp.toBitVec (40 + bsz T g a.a + 8) := by rw [hsp]; exact hsr0
  have hsw : WrOK s.regs.rsp.toBitVec (40 + bsz T g a.a + 8) := by rw [hsp]; exact hsw0
  have hlen : (g.ps ++ g.bs).length = g.pins.length + nB a.a := by rw [List.length_append, hpsl, hbsl]
  have hsprel : BitVec.ofNat 64 (bsz T g a.a) + s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := by
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have haddr32 : s.regs.rsp.toBitVec + 32#64 + BitVec.ofNat 64 (4 * (g.ps ++ g.bs).length) =
      s.regs.rsp.toBitVec + BitVec.ofNat 64 (32 + 4 * (g.ps ++ g.bs).length) := by
    rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, BitVec.ofNat_add_ofNat]
  have hsplit : memRegion (s.regs.rsp.toBitVec + 32#64) (bsz T g a.a - 32) =
      memRegion (s.regs.rsp.toBitVec + 32#64) (4 * (g.ps ++ g.bs).length) ∗
        memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (32 + 4 * (g.ps ++ g.bs).length))
          (bsz T g a.a - (32 + 4 * (g.ps ++ g.bs).length)) := by
    rw [show bsz T g a.a - 32 =
        4 * (g.ps ++ g.bs).length + (bsz T g a.a - (32 + 4 * (g.ps ++ g.bs).length)) by rw [hlen]; omega,
      memRegion_split _ _ _ (by rw [hlen]; omega), haddr32]
  delta MB FrM BufM
  rw [← hsp]
  xrun hk
  xcut (.ret g)
  · exact ⟨hBs, hsprel, hrax, hmd⟩
  · delta MF FrM
    rw [lev_carve (lo := a.lo) (b := s.regs.rsp.toBitVec) (n := bsz T g a.a)
        (by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
            have := t.regs.rsp.toBitVec.isLt; omega)
        (by omega) (by omega), hsplit]
    have hm1 := Satisfies.mono (rel_cell (a := s.regs.rsp.toBitVec) (by xent)) hm
    have hm2 := Satisfies.mono (rel_cell (a := s.regs.rsp.toBitVec + 8#64) (by xent)) hm1
    have hm3 := Satisfies.mono (rel_cell (a := s.regs.rsp.toBitVec + 16#64) (by xent)) hm2
    have hm4 := Satisfies.mono (rel_words32 (a := s.regs.rsp.toBitVec + 32#64)
      (ws := List.map (BitVec.ofNat 32) (g.ps ++ g.bs)) (n := (g.ps ++ g.bs).length)
      (by xent) (by simp) (by rw [hlen]; omega)) hm3
    xsep hm4

end ConLecheX86.F2.Prove.F11.StreamNested
