import ConLecheX86.F2.Prove.F11.G2.CapsCuts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.CapsR4

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.Caps

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

/-- Every arm of `capsV` answers the block's member names as `all`. -/
theorem r_done_all (T : TierI) (a : IArgs T CapsA) (nz : Bool) : (capsA T a nz).all = a.a.p.memberNames := by
  unfold capsA capsV
  split <;> rfl

section Regions

variable [XHost] (T : TierI)

theorem r_done_pf {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (a : IArgs T CapsA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FA nd a R ra t).Region ((capsC T FA nd).Outcome 0 a R ra t) (.done g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    ⟨hinH, hsh, hrun, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hA, hC, hgrt⟩ := hpre
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  xrun hk
  xend
  rw [capsC, ibWC_outcome]
  refine ibC.out_ret T (capsA T a g.nz) g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hrun, trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hA' : LpsAt (capsA T a g.nz).all g.aw := by rw [r_done_all]; exact hA
  rw [hr13] at hm
  have hout := r_done_out (D := a.a.D) (rt := a.rt) (rt' := g.rt) (Rest :=
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) ⟨hA', hC, hgrt⟩
  have hin4 := sepConj_mono_right (P := KCells T.V a.S a.B g.x) (sepConj_mono_right
    (P := KnotWords a.S a.lim g.φ false) (sepConj_mono_right (P := IbRoom a.S a.rb g.rt a.rl)
      (sepConj_mono_right (P := ROCells a.a.R) hout)))
  have hm1 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) hin4)))))) hm
  have hfr := r_done_frame5 (lo := a.lo) (r := t.regs.rsp.toBitVec) (by lia)
  have e2 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hts, e2, e3, e4, e5] at hfr
  rw [hfr, htsp]
  simp only [capsSig]
  show m ⊨ _
  xsep hm1

end Regions

end ConLecheX86.F2.Prove.F11.G2.Caps
