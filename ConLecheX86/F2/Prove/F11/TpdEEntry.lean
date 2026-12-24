import ConLecheX86.F2.Prove.F11.TpdEForm
import ConLecheX86.Prove.F11.TpdEntry
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.TpdForm
import ConLecheX86.F2.Prove.F11.TpdModel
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

namespace ConLecheX86.F2.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code)
open ConLecheX86.F2.Prove.F11.Dmatch.TcmEC (tpdEC)

variable (T : TierI) [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entryE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 120 ≤ nd) (a : IArgs T Args)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsE T nd a R ra t).Region ((tpdEC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxacc, harea⟩ := id hacc
  obtain ⟨hdi, hsi, hdx, hcx, hr8, hshape, hhvk, hlv1, hlv2, hlv3, hlv4⟩ := id hregs
  obtain ⟨hrpa, hrms, hrhl⟩ := id hxacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h120 : a.lo.toNat + 120 ≤ s.regs.rsp.toBitVec.toNat := by lia
  refine wpS_conseq (M' := fun m => ∃ tm : List (BitVec 64),
      ∃ _ : TmOK a.a.M tm ∧ RdOK a.a.mA 64, m ⊨
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
          ((a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ IbList a.a.hA a.a.hv ∗
            TmajROw a.a.mA a.a.M tm ∗ HsRO a.a.edsA a.a.eds) ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)) ?hM ?_
  case hM =>
    intro m hm
    simp only [tpdC, TargetParamsDefeq.sig] at hm
    delta ibC MachineData.noMem at hm
    dsimp only at hm
    simp only [TargetParamsDefeq.cells, TmajRO, sepExists_sepConj_left, sepExists_sepConj_right] at hm
    obtain ⟨tm, hm⟩ := satisfies_sepExists hm
    have hpure : TmOK a.a.M tm ∧ RdOK a.a.mA 64 := by
      have h2 := hm
      simp only [TmajROw, sepConj_assoc, sepConj_pure_left_comm] at h2
      exact satisfies_pure h2
    exact ⟨tm, hpure, hm⟩
  refine wpS_exists (fun tm => ?_)
  refine wpS_exists (fun htm => ?_)
  obtain ⟨htmok, hrmA⟩ := htm
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) h120
  obtain ⟨hhl, hshk, hshlv, hmsn⟩ := id hshape
  simp only [TmajROw]
  rw [pure_sepConj_of_true ⟨htmok, hrmA⟩]
  rw [← hsp, frameDown15 h120, ← hdi, ← hdx]
  rw [← hdi] at hrpa
  have hrmA0 : RdOK a.a.mA 64 := hrmA
  rw [← hdx] at hrmA
  have htm6 : 6 < tm.length := by rw [htmok.len]; decide
  have hhl8 : 8 < a.a.hdr.length := by rw [hhl]; decide
  have hsh0 : a.a.hdr.getD 0 0#64 >>> 0 = a.a.hdr.getD 0 0#64 := by simp
  have hvpf : BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 32))
      = BitVec.ofNat 64 a.a.M.pfvs.length := by
    apply BitVec.eq_of_toNat_eq
    have h1 := htmok.npfvs
    simp only [TmNPfvs, hi32, BitVec.toNat_setWidth] at h1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  have hvd : BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))
        + BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 32))
      = BitVec.ofNat 64 (dArg a.a) := by
    apply BitVec.eq_of_toNat_eq
    have h1 := htmok.npfvs
    have h2 := hshk
    simp only [TmNPfvs, hi32, ShK, lo32, BitVec.toNat_setWidth] at h1 h2
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsh0, dArg]
    lia
  have hv8 : s.regs.r8.toBitVec = BitVec.ofNat 64 a.a.eds.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hr8]
    have := s.regs.r8.toBitVec.isLt
    lia
  have hsh1 : tm.getD 1 0#64 >>> 0 = tm.getD 1 0#64 := by simp
  have hv13 : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))).toNat
      = a.a.M.nPc := by
    have h1 := htmok.npc
    simp only [TmNPc, lo32, BitVec.toNat_setWidth] at h1
    simp only [BitVec.toNat_setWidth, hsh1]
    lia
  have hds := htmok.nds
  have hnpc32 : a.a.M.nPc < 2 ^ 32 := by
    rw [← hv13]
    simp only [BitVec.toNat_setWidth]
    lia
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xrun hk
  · have hult : s.regs.r8.toBitVec.ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))) = false := by assumption
    have hle : a.a.M.nPc ≤ a.a.eds.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hult
      lia
    xcut (.loop ⟨0, a.σ, a.x, a.φ, tm⟩)
    refine And.intro ?_ (rfl)
    · refine ⟨⟨?_, hdx, hdi, ?_, h14', h15', hdf, hkept, ?_, ?_,
          ⟨s, hsp, hargs, hacc⟩, ?_, htmok, hrep,
          ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩, hka,
          ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl⟩,
        rfl, Nat.zero_le _, ConLecheX86.F2.Prove.F11.PartTpd.Done.zero T a.a a.fe a.σ⟩
      · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · dsimp only [nmin]; lia
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
      · rw [← hsp]; exact hal
    · rw [hvd, hvpf, hv8, hsi, hcx, hdi, hdx, hbx, hbp, h12, h13] at hm
      simp only [CutMem, frameCells, argCells, mapWords, TmajROw, tmPfvs, pointsToWords64_cons,
        pointsToWords64_nil, sepConj_emp]
      rw [pure_sepConj_of_true ⟨htmok, hrmA0⟩]
      xnormt
      xsep hm
    · simp only [nmin]; lia
  · have hult : s.regs.r8.toBitVec.ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))) = true := by assumption
    have hlt : a.a.eds.length < a.a.M.nPc := by
      simp only [BitVec.ult, decide_eq_true_eq] at hult
      lia
    xcut (.loop ⟨0, a.σ, a.x, a.φ, tm⟩)
    refine And.intro ?_ (rfl)
    · refine ⟨⟨?_, hdx, hdi, ?_, h14', h15', hdf, hkept, ?_, ?_,
          ⟨s, hsp, hargs, hacc⟩, ?_, htmok, hrep,
          ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩, hka,
          ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl⟩,
        rfl, Nat.zero_le _, ConLecheX86.F2.Prove.F11.PartTpd.Done.zero T a.a a.fe a.σ⟩
      · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · dsimp only [nmin]; lia
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
      · rw [← hsp]; exact hal
    · rw [hvd, hvpf, hv8, hsi, hcx, hdi, hdx, hbx, hbp, h12, h13] at hm
      simp only [CutMem, frameCells, argCells, mapWords, TmajROw, tmPfvs, pointsToWords64_cons,
        pointsToWords64_nil, sepConj_emp]
      rw [pure_sepConj_of_true ⟨htmok, hrmA0⟩]
      xnormt
      xsep hm
    · simp only [nmin]; lia

end
end ConLecheX86.F2.Prove.F11.PartTpd
