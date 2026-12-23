import ConLecheX86.F2.Prove.F11.G2.IsRecCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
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
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.IsRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.IsRec

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

/-- A record of the chunks taken out, at the tenth place of a loop head's chain. -/
theorem r_ctor_take {Rr : RO} {ad : BitVec 64} {rec : List (BitVec 64)}
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 Q : SepProp} {m : Mem 64} (hin : InRO Rr ad rec)
    (hm : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ ROCells Rr ∗ Q) :
    m ⊨ (ad ↦₆₄ᵣ* rec) ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ ROCells Rr ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (ro_take hin))))))))))) ?_
  xent

/-- The record given back. -/
theorem r_ctor_give {Rr : RO} {ad : BitVec 64} {rec : List (BitVec 64)}
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 Q : SepProp} {m : Mem 64} (hin : InRO Rr ad rec)
    (hm : m ⊨ (ad ↦₆₄ᵣ* rec) ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ ROCells Rr ∗ Q) :
    m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ ROCells Rr ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (ro_give hin)))))))))))
  xent

section Regions

variable [XHost] (T : TierI)

theorem r_ctor_pf {k : Nat} (hk : XInfixAt code k) (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G T) (i j : Nat) (e : List (BitVec 64)) :
    (cuts T a R ra t).Region ((isRecC T).Outcome 0 a R ra t) (.ctor g i j e) := by
  xenter hk
  obtain ⟨⟨hbp1, hbp2, hsp, hlim, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep, hgeo,
    hext, hφ, hext_pk⟩, hik, hr12, ⟨heIn, hel, hnc, hcs⟩, hj, hrbx, hrest⟩ := hpre
  obtain ⟨-, -, ⟨-, -, hlive⟩, -, -, hlo, -, -⟩ := id hargs
  obtain ⟨-, -, hRacc, harea⟩ := id hacc
  have hRacc' : ROAcc a.a.R := hRacc
  rw [hs0] at harea
  have hloS : a.lo.toNat + (32 + frF (kk T a)) ≤ t.regs.rsp.toBitVec.toNat := by
    have : a.lo.toNat ≤ a.lim.toNat := by omega
    omega
  obtain ⟨hsr, hsw⟩ := harea.guard hloS
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + frF (kk T a)) = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt
    omega
  rw [hts] at hsr hsw
  have hn32 := (hi32 e 2).isLt
  have hnc32 : nC T a i < 2 ^ 32 := by rw [← hnc]; exact hn32
  have hk32 : kk T a < 2 ^ 32 := by
    obtain ⟨-, hK, -⟩ := hH
    have := (lo32 g.hdr 0).isLt; unfold ShK BlockShape.k at hK; unfold kk; omega
  delta Fr
  xrun hk
  case ht.h.h.h.h =>
    rename_i hz
    have hz' : BitVec.ofNat 64 (nC T a i - j) = 0#64 := by assumption
    have hjn : nC T a i ≤ j := by
      have h := congrArg BitVec.toNat hz'
      simp only [BitVec.toNat_ofNat] at h
      omega
    have hc8 : BitVec.ofNat 64 (kk T a - i) - 1#64 = BitVec.ofNat 64 (kk T a - (i + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    xcut (.mem g (i + 1))
    · refine ⟨⟨hbp1, hbp2, hsp, hlim, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
        hgeo, hext, hφ, hext_pk⟩, by omega, ?_, ?_⟩
      · show s.regs.r12.toBitVec + 40#64 = MsAddr g.hdr (i + 1)
        rw [hr12]; unfold MsAddr; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [hrest, restC_end T.I a.a.p i j hjn]
    · rw [hc8] at hm
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
      delta Fr
      xnormt
      xsep hm'
    · show (kk T a - (i + 1)) * 2 ^ 70 < (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + (2 ^ 34 - 1)
      omega
  case h.hf =>
    rename_i hnz
    have hne : (BitVec.ofNat 64 (nC T a i - j) == 0#64) = false := by assumption
    have hjn : j < nC T a i := by
      have h0 := beq_eq_false_iff_ne.1 hne
      have : nC T a i - j ≠ 0 := by
        intro h; apply h0; rw [h]
      omega
    obtain ⟨cw, hcwIn, hcwl, -, htype, -, -⟩ := hcs j hjn
    have hcwIn' : InRO a.a.R s.regs.rbx.toBitVec cw := by rw [hrbx]; exact hcwIn
    have hrd : RdOK s.regs.rbx.toBitVec (8 * cw.length) := ro_acc hRacc' hcwIn'
    have hcw0 : 0 < cw.length := by rw [hcwl]; decide
    refine wpS_conseq (fun m hm => r_ctor_take hcwIn' hm) ?_
    xrun hk
    have hjl : j < (a.a.p.members.getD i default).ctors.length := hjn
    have hty32 := (hi32 cw 0).isLt
    have hr13 : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat =
        ((a.a.p.members.getD i default).ctors[j]'hjl).1.type := by
      rw [u32_toNat]; exact htype
    have hlivec : LiveE g.σ.store ((a.a.p.members.getD i default).ctors[j]'hjl).1.type := by
      have hms : a.a.p.members.getD i default ∈ a.a.p.members := by
        rw [getD_of_lt hik]; exact List.getElem_mem hik
      exact LiveE.ext hext ((hlive.1 _ hms).2.2 _ (List.getElem_mem hjl)).1.2
    xcut (.pi g i j coreWalkFuel ((a.a.p.members.getD i default).ctors[j]'hjl).1.type e)
    · refine ⟨⟨hbp1, hbp2, hsp, hlim, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
        hgeo, hext, hφ, hext_pk⟩, hik, hr12, ⟨heIn, hel, hnc, hcs⟩, hjn, hrbx, hr13, hlivec, ?_, ?_⟩
      · rw [← htype]; unfold coreWalkFuel; omega
      · rw [hrest, restC_step T.I a.a.p i j hjl]
    · have hm' := r_ctor_give hcwIn' hm
      delta Fr
      xnormt
      xsep hm'
    · show (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + ((a.a.p.members.getD i default).ctors[j]'hjl).1.type <
        (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + (2 ^ 34 - 1)
      omega

end Regions

end ConLecheX86.F2.Prove.F11.G2.IsRec
