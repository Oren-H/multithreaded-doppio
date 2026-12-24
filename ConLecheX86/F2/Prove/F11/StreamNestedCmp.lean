import ConLecheX86.F2.Prove.F11.StreamNestedLem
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
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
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
open ConLecheX86.F2.Prove.F11.StreamNestedOkCode (code)

set_option linter.unusedSectionVars false

variable (T : TierI) [XHost] (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

/-! ## Memory given back -/

private theorem cmp_cell {P X : SepProp} {a v : BitVec 64} (h : P ⊢ (a ↦₆₄ v) ∗ X) : P ⊢ memRegion a 8 ∗ X :=
  SepProp.entails_trans h (sepConj_mono_left (pointsTo64_memRegion a v))

private theorem cmp_words {P X : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (h : P ⊢ (a ↦₆₄* ws) ∗ X) :
    P ⊢ memRegion a (8 * ws.length) ∗ X := by
  refine SepProp.entails_trans h (sepConj_mono_left ?_)
  rw [pointsToWords64_eq_pointsToBytes, ← unpackL_length]
  exact pointsToBytes_memRegion _ _

private theorem cmp_give {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} (h1 : InRO R a1 r1)
    (h2 : InRO R a2 r2) {P F : SepProp} (hP : P ⊢ (a1 ↦₆₄ᵣ* r1) ∗ (a2 ↦₆₄ᵣ* r2) ∗ ROCells R ∗ F) :
    P ⊢ ROCells R ∗ F :=
  SepProp.entails_trans hP (give2 h1 h2 F)

/-- The room's used part around the FIRE record, as one span. -/
private theorem cmp_room {rt fire rt' : BitVec 64} {n : Nat} (h1 : rt.toNat ≤ fire.toNat)
    (h2 : fire.toNat + n ≤ rt'.toNat) :
    memRegion rt (rt'.toNat - rt.toNat) = memRegion rt (fire.toNat - rt.toNat) ∗ (memRegion fire n ∗
      memRegion (fire + BitVec.ofNat 64 n) (rt'.toNat - (fire.toNat + n))) := by
  have := rt'.isLt
  rw [← junk_join h1 (by lia : fire.toNat ≤ rt'.toNat)]
  rw [show rt'.toNat - fire.toNat = n + (rt'.toNat - (fire.toNat + n)) by lia, memRegion_split _ _ _ (by lia)]

set_option maxHeartbeats 8000000 in
theorem r_ret {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 40 ≤ nd) (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.ret g) := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hef, hrep, hgeo, hka, hext, hφ, hext_pk, hrf, hfr, hroom, hfire⟩, hsp, hrax, hmdl⟩ := hpre
  have hneed := hef.hneed
  have h40 : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := hef.harea.guard (slack := 40) h40
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  unfold MF FrM
  rw [ht]
  have e8 : s.regs.rsp.toBitVec + 40#64 - 32#64 = s.regs.rsp.toBitVec + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rsp.toBitVec + 40#64 - 24#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rsp.toBitVec + 40#64 - 16#64 = s.regs.rsp.toBitVec + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : s.regs.rsp.toBitVec + 40#64 - 8#64 = s.regs.rsp.toBitVec + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : s.regs.rsp.toBitVec + 40#64 - 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8, e16, e24, e32, e0]
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T g.b g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmdl, hrax, hrep, hgeo, hka, hext, hφ, hext_pk, by lia, hroom⟩ ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · have h40' : a.lo.toNat + 40 ≤ (s.regs.rsp.toBitVec + 40#64).toNat := by rw [← ht]; exact h40
    show _ ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
        IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗ memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
    rw [cmp_room hrf hfr, ht, frame5 h40', e8, e16, e24, e32, e0]
    have hm1 := Satisfies.mono (cmp_give hef.hrs hef.htm (by xent)) hm
    have hm2 := Satisfies.mono (cmp_words (a := g.fire) (by xent)) hm1
    have hm3 := Satisfies.mono (cmp_cell (a := s.regs.rsp.toBitVec + 40#64) (by xent)) hm2
    have hm4 := Satisfies.mono (cmp_cell (a := s.regs.rsp.toBitVec + 32#64) (by xent)) hm3
    have hm5 := Satisfies.mono (cmp_cell (a := s.regs.rsp.toBitVec + 24#64) (by xent)) hm4
    have hm6 := Satisfies.mono (cmp_cell (a := s.regs.rsp.toBitVec + 16#64) (by xent)) hm5
    have hm7 := Satisfies.mono (cmp_cell (a := s.regs.rsp.toBitVec + 8#64) (by xent)) hm6
    xsep hm7

theorem r_fls {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.fls g) := by
  xenter hk
  obtain ⟨hbs, hsp, hmdl⟩ := hpre
  xrun hk
  xcut (.ret { g with b := false })
  · exact ⟨hbs, hsp, rfl, hmdl⟩
  · exact hm

end ConLecheX86.F2.Prove.F11.StreamNested
