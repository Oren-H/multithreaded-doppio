import ConLecheX86.F2.Prove.F11.Nest.ContNewDefs
import ConLecheX86.F2.Prove.F11.Nest.ContNewArea
import ConLecheX86.F2.Prove.F11.Nest.ContNewRet
import ConLecheX86.F2.Prove.F11.Nest.ContNewCell
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.Nest.ContKey
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.ContNew
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.ContNew

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (DCArgs WSArgs AGArgs resB01 walkStackSig dsClosedSig acceptSig)
open ConLecheX86.F2.Prove.F11.NestSt (dsClosedC walkStackC acceptC closedM)

variable (T : TierI) [XHost]

theorem r_done {k : Nat} (hk : XInfixAt newCode k) (nd : Nat) (x : IArgs T NKA) (R : SepProp) (ra : Int64)
    (t : MachineData) (M : Mid T) (v : NestFieldKind × NestState) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (rt' : BitVec 64) :
    (cuts2 T nd x R ra t).Region ((ncnC T nd).Outcome 0 x R ra t) (.done M v σ' x' φ' rt') := by
  xenter hk
  obtain ⟨hregs, hret, hfix, hmid⟩ := hpre
  obtain ⟨hsp, hbp, hbx, h13, h14, h15, hdf, hkept⟩ := hregs
  letI : IndCtx RState := T.I
  obtain ⟨hkind, hact⟩ := nestContNew_shape hret.run
  have hnsacc := hfix.nsacc
  have harea := hfix.area
  have hal := hfix.al
  simp only [DoneMem, NsCells, Slots, nkSig, pure_as_exists, sepExists_sepConj, sepConj_sepExists] at hmem ⊢
  refine wpS_openE fun kh => ?_
  refine wpS_openE fun ah => ?_
  refine wpS_openE fun nh => ?_
  refine wpS_openE fun nn => ?_
  refine wpS_openE fun hnn => ?_
  refine wpS_openE fun hnn2 => ?_
  rw [← hbp, ← hbx]
  rw [WordList.words_cell s.regs.rbp.toBitVec
      [BitVec.ofNat 64 x.a.fuel, x.a.P, BitVec.ofNat 64 x.a.kb, BitVec.ofNat 64 x.a.cty, M.L,
        BitVec.ofNat 64 (x.a.ctx.hiAt M.wp.length), M.G, M.ah] 7 (by simp),
    show s.regs.rbp.toBitVec + BitVec.ofNat 64 (8 * 7) = s.regs.rbp.toBitVec + 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rbp.toBitVec + 56#64 + 8#64 = s.regs.rbp.toBitVec + 64#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [WordList.words_cell s.regs.rbp.toBitVec
      [BitVec.ofNat 64 x.a.fuel, x.a.P, BitVec.ofNat 64 x.a.kb, BitVec.ofNat 64 x.a.cty, M.L,
        BitVec.ofNat 64 (x.a.ctx.hiAt M.wp.length), M.G] 2 (by simp),
    show s.regs.rbp.toBitVec + BitVec.ofNat 64 (8 * 2) = s.regs.rbp.toBitVec + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rbp.toBitVec + 16#64 + 8#64 = s.regs.rbp.toBitVec + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have hguard := hfix.guard
  have hslack := hfix.slack
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have hcs : cStackSlack = 331776 := rfl
    lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) h104
  have hnsw : WrOK (x.a.C + 88#64) 32 := hnsacc
  have hwC : WrOK (s.regs.rbx.toBitVec + 96#64) 8 := by
    rw [hbx]; exact hnsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr56 : RdOK (s.regs.rbp.toBitVec + 56#64) 8 := by
    rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr16 : RdOK (s.regs.rbp.toBitVec + 16#64) 8 := by
    rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hp72 : RdOK (s.regs.rbp.toBitVec + 72#64) 8 := by rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hp80 : RdOK (s.regs.rbp.toBitVec + 80#64) 8 := by rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hp88 : RdOK (s.regs.rbp.toBitVec + 88#64) 8 := by rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hp96 : RdOK (s.regs.rbp.toBitVec + 96#64) 8 := by rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hp104 : RdOK (s.regs.rbp.toBitVec + 104#64) 8 := by rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [show t.regs.rsp.toBitVec - 32#64 = s.regs.rbp.toBitVec + 72#64 from by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 24#64 = s.regs.rbp.toBitVec + 80#64 from by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 16#64 = s.regs.rbp.toBitVec + 88#64 from by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 8#64 = s.regs.rbp.toBitVec + 96#64 from by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 from by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xrun hk
  xend
  rw [ncnC]
  refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T v σ' x' φ' rt' ?_ ?_ ?_ ?_
    ⟨hret.run, ?_, hret.rep, hret.geom, hret.acc, hret.ext, hret.φle, hret.ext_pk, hret.rtle, hret.room⟩ hret.env ?_
  · show s.regs.rbp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
    rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · first | exact hdf | rfl | simp [hdf]
  · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
  · first | exact hkept | exact ⟨rfl, rfl, rfl, rfl⟩
  ·
    have hkbv : t.regs.rcx.toBitVec.toNat = x.a.kb := hfix.regs.2.2.2.1
    have hkb64 : x.a.kb < 2 ^ 64 := by rw [← hkbv]; exact t.regs.rcx.toBitVec.isLt
    simp only [nkSig, hkind, nkCode_nested]
    by_cases h0 : x.a.kb = 0
    · simp only [h0, BitVec.ofNat_eq_ofNat, beq_self_eq_true, Bool.toNat_true, BitVec.ofNat_eq_ofNat]
      simp only [BitVec.replaceLow]
      have hd : ((0#64 : BitVec 64).drop 8).toNat = 0 := rfl
      simp [hd]
    · have hne : BitVec.ofNat 64 x.a.kb ≠ 0#64 := by
        intro hc
        apply h0
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkb64, BitVec.toNat_ofNat] at this
        simpa using this
      have hfalse : (BitVec.ofNat 64 x.a.kb == 0#64) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hfalse, h0, Bool.toNat_false, Bool.toNat_true, bne_iff_ne, ne_eq, not_false_eq_true,
        if_pos, if_neg, decide_true, decide_false]
      simp only [BitVec.replaceLow]
      have hd : ((0#64 : BitVec 64).drop 8).toNat = 0 := rfl
      simp [hd, hfalse]
  · have hb : s.regs.rbp.toBitVec + 104#64 = t.regs.rsp.toBitVec := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [← hb]
    refine ret_mem104_b_slots (T := T) (x := x) (M := M)
      (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec)
      (v4 := t.regs.r13.toBitVec) (ra := ra.toBitVec) (by rw [hb]; lia) ?_
    rw [hbx, show ([BitVec.ofNat 64 x.a.fuel, x.a.P, BitVec.ofNat 64 x.a.kb, BitVec.ofNat 64 x.a.cty, M.L,
      BitVec.ofNat 64 (x.a.ctx.hiAt M.wp.length), M.G, M.ah] : List (BitVec 64)).getD 7 0#64 = M.ah from rfl]
      at hm
    rw [nkSig_out_eq T nd x v _ rt' hret.nsroom]
    simp only [nsOutR, NsCells, pure_as_exists, sepExists_sepConj, sepConj_sepExists, hact]
    refine sat_exists ah (sat_exists M.ah (sat_exists nn (sat_exists hnn (sat_exists ?_ ?_))))
    · exact hnn2
    ·
      simp only [nkSig]
      rw [show ([BitVec.ofNat 64 x.a.fuel, x.a.P, BitVec.ofNat 64 x.a.kb, BitVec.ofNat 64 x.a.cty, M.L,
        BitVec.ofNat 64 (x.a.ctx.hiAt M.wp.length), M.G] : List (BitVec 64)).getD 2 0#64
          = BitVec.ofNat 64 x.a.kb from rfl] at hm
      simp only [nsPreAt, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero] at hm
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (slots_carved (T := T) x s.regs.rbp.toBitVec M))))))) ?_
      refine SepProp.Satisfies.drop_left (P := KChain nh kh) ?_
      refine SepProp.Satisfies.drop_left (P := anyHeap) ?_
      xsep hm

end ConLecheX86.F2.Prove.F11.Nest.ContNew
