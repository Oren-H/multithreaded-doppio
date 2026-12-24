import ConLecheX86.F2.Prove.F11.CrestKeepCanonCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.CrestCanonCuts
import ConLecheX86.F2.Prove.F11.CrestForms
import ConLecheX86.F2.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Prove.F11.CrestIpwOwnKeep
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Crest.Canon
open_if_ns ConLecheX86.Prove.F11.Crest.Canon
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest

open ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Crest

variable [XHost] (T : TierI)

set_option maxHeartbeats 2000000 in
theorem r_entryK {k : Nat} (hk : XInfixAt CrestCode.code k) (nd : Nat) (hnd : 72 ≤ nd) (a : IArgs T CCA)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsK T nd a R ra t).Region ((nccKC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hus, hls, hcx, hr8, hcty⟩, hnl⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  simp only [ConLecheX86.F2.Prove.F11.Nest.nccC, ccSig, ccSig0]
  delta ibC MachineData.noMem
  dsimp only
  simp only [KnotWords, LimitCell]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := id hsaved
  have hr := s.regs.rsp.toBitVec.isLt
  have hf : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsl : cStackSlack = 331776 := rfl
  rw [← hsp, frame9 h72, ← h14]
  by_cases hB : a.lo.toNat + bufSz a.a.n ≤ (s.regs.rsp.toBitVec - 72#64).toNat
  · rw [area_buf (bufSz_ge a.a.n) hB]
    refine wpS_conseq (fun m hm => by
      have hm' := hm
      simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm'
      exact sat_ex hm') (wpS_exists fun bw => ?_)
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨Exit.GiveUp.exhausted, h14', h15', hdf, hkept⟩, Satisfies.mono (by jxaf) hm⟩
    ·
      xend
      exact Or.inr ⟨⟨Exit.GiveUp.exhausted, h14', h15', hdf, hkept⟩, Satisfies.mono (by jxaf) hm⟩
    ·
      xend
      exact Or.inr ⟨⟨Exit.GiveUp.exhausted, h14', h15', hdf, hkept⟩, Satisfies.mono (by jxaf) hm⟩
    · have c1 : s.regs.rcx.toBitVec >>> 32 = 0#64 := by assumption
      have c2 : (s.regs.rsp.toBitVec - 72#64).ult a.lim = false := by assumption
      have c3 : BitVec.ult (s.regs.rsp.toBitVec - 72#64 - a.lim)
          (s.regs.rcx.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) = false := by assumption
      have hn32 : a.a.n < 2 ^ 32 := by
        have := congrArg BitVec.toNat c1
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
        simp only [BitVec.toNat_ofNat] at this
        have := s.regs.rcx.toBitVec.isLt
        lia
      have hbz := bufSz_bv (k := a.a.n) (by lia) hcx
      rw [hbz] at c3 ⊢
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub, BitVec.toNat_ofNat] at c2 c3
      have hbl := bufSz_lt a.a.n
      have hlimlt := a.lim.isLt
      have hsi' : s.regs.rsi.toBitVec = BitVec.ofNat 64 a.a.names.length := by
        apply BitVec.eq_of_toNat_eq; rw [hsi, BitVec.toNat_ofNat]; lia
      have hdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 a.a.us := by
        apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat]; lia
      have hr8' : s.regs.r8.toBitVec = BitVec.ofNat 64 a.a.cty := by
        apply BitVec.eq_of_toNat_eq; rw [hr8, BitVec.toNat_ofNat]
        have := s.regs.r8.toBitVec.isLt; lia
      xcut (.loop ⟨0, [], bw.1, a.σ, a.x, a.φ⟩)
      · refine ⟨rfl, ⟨?_, rfl, rfl, hcx, hn32, ?_, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
          by rw [← hsp]; exact hal⟩, trivial, Nat.zero_le _, bw.2, by simp, rfl, by simp, hrep,
          ConLecheX86.F2.Prove.F11.InstPis.igeom_refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl⟩
        · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
        · show a.lim.toNat + bufSz a.a.n ≤ (s.regs.rsp.toBitVec - 72#64).toNat
          lia
        · rw [← h14']; exact h14
        · rw [← h15']; exact h15
      · rw [hbx, hbp, h12, h13, hdi, hsi', hdx', hr8', h14] at hm
        simp only [FrameM, KnotWords, LimitCell]
        have e72 : s.regs.rsp.toBitVec - 72#64 + 72#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have e64 : s.regs.rsp.toBitVec - 72#64 + 64#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e56 : s.regs.rsp.toBitVec - 72#64 + 56#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e48 : s.regs.rsp.toBitVec - 72#64 + 48#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e40 : s.regs.rsp.toBitVec - 72#64 + 40#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e32 : s.regs.rsp.toBitVec - 72#64 + 32#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e24 : s.regs.rsp.toBitVec - 72#64 + 24#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e16 : s.regs.rsp.toBitVec - 72#64 + 16#64 = s.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e8 : s.regs.rsp.toBitVec - 72#64 + 8#64 = s.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e72, e64, e56, e48, e40, e32, e24, e16, e8]
        xsep hm
      · show a.a.n - 0 + 2 < 2 ^ 64 + 4
        lia
  · xrun hk
    · xend
      exact Or.inr ⟨⟨Exit.GiveUp.exhausted, h14', h15', hdf, hkept⟩, Satisfies.mono (by jxaf) hm⟩
    · xend
      exact Or.inr ⟨⟨Exit.GiveUp.exhausted, h14', h15', hdf, hkept⟩, Satisfies.mono (by jxaf) hm⟩
    · xend
      exact Or.inr ⟨⟨Exit.GiveUp.exhausted, h14', h15', hdf, hkept⟩, Satisfies.mono (by jxaf) hm⟩
    · exfalso
      have c1 : s.regs.rcx.toBitVec >>> 32 = 0#64 := by assumption
      have c2 : (s.regs.rsp.toBitVec - 72#64).ult a.lim = false := by assumption
      have c3 : BitVec.ult (s.regs.rsp.toBitVec - 72#64 - a.lim)
          (s.regs.rcx.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) = false := by assumption
      have hn32 : a.a.n < 2 ^ 32 := by
        have := congrArg BitVec.toNat c1
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
        simp only [BitVec.toNat_ofNat] at this
        have := s.regs.rcx.toBitVec.isLt
        lia
      rw [bufSz_bv (k := a.a.n) (by lia) hcx] at c3
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub, BitVec.toNat_ofNat] at c2 c3
      have := bufSz_lt a.a.n
      have := a.lim.isLt
      lia

end ConLecheX86.F2.Prove.F11.Crest.Canon
