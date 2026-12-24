import ConLecheX86.F2.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfNone
import ConLecheX86.F2.Prove.F11.Iota.PartsOfAcc
import ConLecheX86.Prove.F11.Iota.PartsOfMem
import ConLecheX86.Prove.F11.Iota.PartsOfSegList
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
import ConLecheX86.Prove.F11.Iota.PartsOfIdxExit198

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Iota.PO198
open_if_ns ConLecheX86.Prove.F11.Iota.PO198
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota ConLecheX86.F2.Prove.F11.Iota.PartsOf
open ConLecheX86.Prove.F11.G0 (cells32)

variable [XHost] (T : TierI)

set_option maxHeartbeats 1600000 in
theorem room_out (a : IArgs T PO) (tys fds outI args : List Handle) (j : Nat)
    (w4 w5 w6 : BitVec 64)
    (htys : tys.length = nFOf a) (hfdl : fds.length = nFOf a) (houtl : outI.length = j)
    (hjle : j ≤ args.length)
    (hrt8 : a.rt.toNat % 8 = 0)
    (hgeoI : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a) + round8 (4 * args.length))
      ≤ a.rl.toNat)
    (hnF32 : nFOf a < 2 ^ 32) (hj64 : j < 2 ^ 64)
    (hfds32 : ∀ h ∈ fds, h < 2 ^ 32) (hout32 : ∀ h ∈ outI, h < 2 ^ 32)
    (hus : w4.toNat = a.a.rr.us) (hpar : w5.toNat = segW a.a.base a.a.ws (a.a.R + 40))
    (hnpar : w6.toNat = a.a.rr.params.length) :
    (IbList a.rt (cells32 tys) ∗
        memRegion (a.rt + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length)) ∗
      (IbList (FD0 a) (cells32 fds) ∗
          memRegion (FD0 a + BitVec.ofNat 64 (4 * fds.length)) (round8 (4 * fds.length) - 4 * fds.length)) ∗
        (IbList (rtF a) (cells32 outI) ∗
            IbList (rtF a + BitVec.ofNat 64 (4 * j)) (cells32 (args.drop j)) ∗
              memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
                (round8 (4 * args.length) - 4 * args.length)) ∗
          (P0 a) ↦₆₄ FD0 a ∗ (P0 a + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a) ∗ (P0 a + 16#64) ↦₆₄ rtF a ∗
            (P0 a + 24#64) ↦₆₄ BitVec.ofNat 64 j ∗ (P0 a + 32#64) ↦₆₄ w4 ∗ (P0 a + 40#64) ↦₆₄ w5 ∗
              (P0 a + 48#64) ↦₆₄ w6 ∗ (P0 a + 56#64) ↦₆₄ 0#64 ∗ (P0 a + 64#64) ↦₆₄ 0#64
      ⊢ ∃∗ ws' : List (BitVec 64),
        ⌜PartsOfIn a.a.base a.a.ws a.a.R a.rt ws' (P0 a).toNat
          ⟨fds, outI, a.a.rr.us, a.a.rr.params⟩⌝ ∗ RoomWords a.rt (rtI a args.length) ws' := by
  have hl := a.rl.isLt
  have hm8 : round8 (4 * nFOf a) % 8 = 0 := round8_mod _
  have hm8' : round8 (4 * args.length) % 8 = 0 := round8_mod _
  have hge8 : 4 * nFOf a ≤ round8 (4 * nFOf a) := round8_ge _
  have hge8' : 4 * args.length ≤ round8 (4 * args.length) := round8_ge _
  have hP0 : (P0 a).toNat = a.rt.toNat + round8 (4 * nFOf a) := by
    simp only [ConLecheX86.F2.Prove.F11.Iota.PartsOf.P0, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hFD0 : (FD0 a).toNat = a.rt.toNat + (round8 (4 * nFOf a) + 72) := by
    simp only [ConLecheX86.F2.Prove.F11.Iota.PartsOf.FD0, BitVec.toNat_add, BitVec.toNat_ofNat, hP0]; lia
  have hrtF : (rtF a).toNat = a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) := by
    simp only [ConLecheX86.F2.Prove.F11.Iota.PartsOf.rtF, BitVec.toNat_add, BitVec.toNat_ofNat, hFD0]; lia
  have hrtI : (rtI a args.length).toNat
      = a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a) + round8 (4 * args.length)) := by
    simp only [ConLecheX86.F2.Prove.F11.Iota.PartsOf.rtI, BitVec.toNat_add, BitVec.toNat_ofNat, hrtF]; lia
  have hlenI : (outI ++ args.drop j).length = args.length := by
    rw [List.length_append, List.length_drop, houtl]; lia
  have hjoin : (IbList (rtF a) (cells32 outI) ∗
        IbList (rtF a + BitVec.ofNat 64 (4 * j)) (cells32 (args.drop j)) ∗
          memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
            (round8 (4 * args.length) - 4 * args.length))
      = (IbList (rtF a) (cells32 (outI ++ args.drop j)) ∗
          memRegion (rtF a + BitVec.ofNat 64 (4 * (outI ++ args.drop j).length))
            (round8 (4 * (outI ++ args.drop j).length) - 4 * (outI ++ args.drop j).length)) := by
    rw [hlenI, ← sepConj_assoc]
    congr 1
    show X86WP.Heap.pointsToWords32 (rtF a) (cells32 outI) ∗ _
      = X86WP.Heap.pointsToWords32 (rtF a) (cells32 (outI ++ args.drop j))
    rw [show cells32 (outI ++ args.drop j) = cells32 outI ++ cells32 (args.drop j) by
        simp only [cells32, List.map_append], WordList.words32_append,
      show (cells32 outI).length = j by simp only [cells32, List.length_map, houtl]]
  rw [hjoin]
  refine entails_trans (sepConj_mono_left (ConLecheX86.Prove.F11.Iota.PO198.list_words tys a.rt)) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun W1 => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hW1 => ?_
  obtain ⟨hW1len, hW1c⟩ := hW1
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (ConLecheX86.Prove.F11.Iota.PO198.list_words fds (FD0 a)))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun W3 => ?_
  rw [sepConj_assoc, sepConj_pure_left_comm]
  refine Entails.pure_left fun hW3 => ?_
  obtain ⟨hW3len, hW3c⟩ := hW3
  refine entails_trans (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (ConLecheX86.Prove.F11.Iota.PO198.list_words (outI ++ args.drop j) (rtF a))))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun W4 => ?_
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm]
  refine Entails.pure_left fun hW4 => ?_
  obtain ⟨hW4len, hW4c⟩ := hW4
  have hW1l8 : 8 * W1.length = round8 (4 * nFOf a) := by rw [hW1len, htys]; lia
  have hW3l8 : 8 * W3.length = round8 (4 * nFOf a) := by rw [hW3len, hfdl]; lia
  have hW4l8 : 8 * W4.length = round8 (4 * args.length) := by rw [hW4len, hlenI]; lia
  obtain ⟨W2, hW2⟩ : ∃ W2 : List (BitVec 64), W2 =
      [FD0 a, BitVec.ofNat 64 (nFOf a), rtF a, BitVec.ofNat 64 j, w4, w5, w6, 0#64, 0#64] := ⟨_, rfl⟩
  have hW2len : W2.length = 9 := by rw [hW2]; rfl
  have hgetA : ∀ (B : List (BitVec 64)) (n : Nat),
      (W1 ++ B).getD (W1.length + n) 0#64 = B.getD n 0#64 := by
    intro B n
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by lia), show W1.length + n - W1.length = n by lia]
  have hgetB : ∀ (n : Nat), n < 9 → (W2 ++ (W3 ++ W4)).getD n 0#64 = W2.getD n 0#64 := by
    intro n hn
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by lia)]
  have hseg : ∀ (c n : Nat), n < 9 → c = 8 * n →
      segW a.rt (W1 ++ (W2 ++ (W3 ++ W4))) ((P0 a).toNat + c) = (W2.getD n 0#64).toNat := by
    intro c n hn hc
    simp only [segW]
    rw [show ((P0 a).toNat + c - a.rt.toNat) / 8 = W1.length + n by lia, hgetA, hgetB n hn]
  have hseg0 : segW a.rt (W1 ++ (W2 ++ (W3 ++ W4))) ((P0 a).toNat) = (W2.getD 0 0#64).toNat := by
    simp only [segW]
    rw [show ((P0 a).toNat - a.rt.toNat) / 8 = W1.length + 0 by lia, hgetA, hgetB 0 (by lia)]
  refine Entails.sepExists_right (W1 ++ (W2 ++ (W3 ++ W4))) (Entails.pure_right ?hparts ?hheap)
  case hparts =>
    have hrt4 : a.rt.toNat % 4 = 0 := by lia
    have hfdsc : ∀ i (hi : i < fds.length), segU32 W3 i = fds[i] := by
      intro i hi
      rw [hW3c i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hfds32 _ (List.getElem_mem hi))]
    have houtc : ∀ i (hi : i < outI.length), segU32 W4 i = outI[i] := by
      intro i hi
      have hi' : i < (outI ++ args.drop j).length := by rw [hlenI]; lia
      rw [hW4c i hi', List.getElem_append_left hi, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (hout32 _ (List.getElem_mem hi))]
    have hslF : SegList a.rt (W1 ++ (W2 ++ (W3 ++ W4))) ((FD0 a).toNat) fds := by
      have h := segList_mid a.rt (W1 ++ W2) W3 W4 fds hrt4 (by lia) hfdsc
      rw [show ((W1 ++ W2) ++ W3 ++ W4 : List (BitVec 64)) = W1 ++ (W2 ++ (W3 ++ W4)) by simp,
        show a.rt.toNat + 8 * (W1 ++ W2).length = (FD0 a).toNat by
          rw [List.length_append, hW2len]; lia] at h
      exact h
    have hslI : SegList a.rt (W1 ++ (W2 ++ (W3 ++ W4))) ((rtF a).toNat) outI := by
      have h := segList_mid a.rt (W1 ++ W2 ++ W3) W4 [] outI hrt4 (by lia) houtc
      rw [show ((W1 ++ W2 ++ W3) ++ W4 ++ [] : List (BitVec 64)) = W1 ++ (W2 ++ (W3 ++ W4)) by simp,
        show a.rt.toNat + 8 * (W1 ++ W2 ++ W3).length = (rtF a).toNat by
          rw [List.length_append, List.length_append, hW2len]; lia] at h
      exact h
    refine ⟨⟨by lia, by lia, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (P0 a).toNat + 8 * 9 ≤ a.rt.toNat + 8 * (W1 ++ (W2 ++ (W3 ++ W4))).length
      rw [List.length_append, List.length_append, List.length_append, hW2len]
      lia
    · show segW a.rt _ ((P0 a).toNat + 8) = fds.length
      rw [hseg 8 1 (by lia) (by lia), hW2]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), hfdl]
    · show SegList a.rt _ (segW a.rt (W1 ++ (W2 ++ (W3 ++ W4))) (P0 a).toNat) fds
      rw [hseg0, show (W2.getD 0 0#64) = FD0 a by rw [hW2]; rfl]
      exact hslF
    · show segW a.rt _ ((P0 a).toNat + 24) = outI.length
      rw [hseg 24 3 (by lia) (by lia), hW2]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), houtl]
    · show SegList a.rt _ (segW a.rt (W1 ++ (W2 ++ (W3 ++ W4))) ((P0 a).toNat + 16)) outI
      rw [hseg 16 2 (by lia) (by lia), show (W2.getD 2 0#64) = rtF a by rw [hW2]; rfl]
      exact hslI
    · show segW a.rt _ ((P0 a).toNat + 32) = a.a.rr.us
      rw [hseg 32 4 (by lia) (by lia), hW2]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact hus
    · show segW a.rt _ ((P0 a).toNat + 40) = segW a.a.base a.a.ws (a.a.R + 40)
      rw [hseg 40 5 (by lia) (by lia), hW2]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact hpar
    · show segW a.rt _ ((P0 a).toNat + 48) = a.a.rr.params.length
      rw [hseg 48 6 (by lia) (by lia), hW2]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact hnpar
    · show segW a.rt _ ((P0 a).toNat + 56) = 0
      rw [hseg 56 7 (by lia) (by lia), hW2]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rfl
    · show segW a.rt _ ((P0 a).toNat + 64) = 0
      rw [hseg 64 8 (by lia) (by lia), hW2]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rfl
  case hheap =>
    have eA : a.rt + BitVec.ofNat 64 (8 * W1.length) = P0 a := by rw [hW1l8]
    have eB : P0 a + BitVec.ofNat 64 (8 * W2.length) = FD0 a := by rw [hW2len]
    have eC : FD0 a + BitVec.ofNat 64 (8 * W3.length) = rtF a := by rw [hW3l8]
    have f2 : P0 a + 8#64 + 8#64 = P0 a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have f3 : P0 a + 16#64 + 8#64 = P0 a + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have f4 : P0 a + 24#64 + 8#64 = P0 a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have f5 : P0 a + 32#64 + 8#64 = P0 a + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have f6 : P0 a + 40#64 + 8#64 = P0 a + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have f7 : P0 a + 48#64 + 8#64 = P0 a + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have f8 : P0 a + 56#64 + 8#64 = P0 a + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [RoomWords, pure_sepConj_of_true (by
      rw [hrtI, List.length_append, List.length_append, List.length_append, hW2len]; lia)]
    rw [WordList.words_append, eA, WordList.words_append, eB, WordList.words_append, eC, hW2]
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, f2, f3, f4, f5, f6, f7, f8]
    xent

set_option maxHeartbeats 800000 in
theorem idx_exit {k : Nat} (hk : XInfixAt PartsOfT.code k) (nd : Nat)
    (a : IArgs T PO) (R : SepProp) (ra : Int64) (t s s0 : MachineData)
    (tys : List Handle) (inner : Handle) (fds : List Handle) (tt : Nat × Handle) (args : List Handle)
    (j : Nat) (outI : List Handle) (σk : RState) (xk : KImg T.V) (φk : Nat)
    (hsp0 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64) (hdf : s.df = false) (hkept : Kept t s)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hal16 : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hs0 : s0.regs.rsp = t.regs.rsp) (hs014 : s0.regs.r14 = t.regs.r14) (hs015 : s0.regs.r15 = t.regs.r15)
    (hr12 : s.regs.r12 = s0.regs.rdi) (hr13 : s.regs.r13 = s0.regs.rdx)
    (hargs : (iotaPartsOfC T nd).args a s0) (hacc : (iotaPartsOfC T nd).acc a s0)
    (hstrip : StripOK T a tys inner)
    (hrbx : s.regs.rbx.toBitVec = P0 a) (hrbp : s.regs.rbp.toBitVec.toNat = j)
    (hjle : j ≤ min args.length a.a.nIdx) (houtl : outI.length = j) (hfdl : fds.length = nFOf a)
    (hdone : DoneAll T a fds tt args j outI σk)
    (hlv : ∀ h ∈ args, LiveE σk.store h)
    (hroomok : IbRoomOK a.rb (rtI a args.length) a.rl)
    (hgeoI : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a) + round8 (4 * args.length))
      ≤ a.rl.toNat)
    (htt : tt.1 < 2 ^ 64)
    (hrep : KRep T.V a.fe xk σk) (hgeo : KGeom T.V a.x xk) (hext : a.σ.store.Ext σk.store)
    (hφ : φk ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σk.store a.x.img xk.img) (hka : KAcc T.V a.S a.B xk)
    (hge : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (min args.length a.a.nIdx)) = false)
    (hfdsL : ∀ h ∈ fds, LiveE σk.store h) (houtL : ∀ h ∈ outI, LiveE σk.store h) :
    ExitS
      (fun ra' s' =>
        Runs ra' s' ((cuts2 T nd a R ra t).Tgt ((iotaPartsOfC T nd).Outcome 0 a R ra t)
          (min args.length a.a.nIdx - j)))
      (Kraken.Labels.label! "ib_iota_parts_of__idxdone")
      { s with status := Flags.sub s.regs.rbp.toBitVec (BitVec.ofNat 64 (min args.length a.a.nIdx)) }
      (((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec ∗
            (s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec ∗
              (s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec ∗
                (s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec ∗
                  (s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec ∗
                    (s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 tt.1 ∗
                      (s.regs.rsp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 args.length ∗
                        (s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (amtOf a) ∗
                          (s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a) ∗
                            s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
          (KCells T.V a.S a.B xk ∗
              KnotWords a.S a.lim φk false ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗
            (IbRoom a.S a.rb (rtI a args.length) a.rl ∗
                (IbList a.rt (cells32 tys) ∗
                    memRegion (a.rt + BitVec.ofNat 64 (4 * tys.length))
                      (round8 (4 * tys.length) - 4 * tys.length)) ∗
                  (s.regs.rbx.toBitVec ↦₆₄ FD0 a ∗
                      (s.regs.rbx.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a) ∗
                        (s.regs.rbx.toBitVec + 16#64) ↦₆₄ rtF a ∗
                          (s.regs.rbx.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 (min args.length a.a.nIdx) ∗
                            memRegion (s.regs.rbx.toBitVec + 32#64) 40) ∗
                    (IbList (FD0 a) (cells32 fds) ∗
                        memRegion (FD0 a + BitVec.ofNat 64 (4 * fds.length))
                          (round8 (4 * fds.length) - 4 * fds.length)) ∗
                      IbList (rtF a) (cells32 outI) ∗
                        IbList (rtF a + BitVec.ofNat 64 (4 * j)) (cells32 (args.drop j)) ∗
                          memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
                            (round8 (4 * args.length) - 4 * args.length)) ∗
              a.a.base ↦₆₄* a.a.ws ∗ R).Satisfies := by
  obtain ⟨⟨hS0, hB0, ⟨hrdi, hsi, hdx, -, -, hnF, hrec, -, -, hb8, hbw⟩, -, hφt, hlim, hneed, hroom0⟩, hrt0⟩ :=
    id hargs
  obtain ⟨-, hra, hxacc, harea0⟩ := id hacc
  rw [hs0] at hneed harea0
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsnat : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have e : s.regs.rsp.toBitVec.toNat = (2 ^ 64 - 72 % 2 ^ 64 + t.regs.rsp.toBitVec.toNat) % 2 ^ 64 := by
      rw [hsp0]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; all_goals lia
    have := t.regs.rsp.toBitVec.isLt
    lia
  have h72 : a.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea0.guard (by lia)
  rw [← hsp0] at hsr hsw
  have hsr' : RdOK s.regs.rsp.toBitVec 80 := by simpa using hsr
  have hsw' : WrOK s.regs.rsp.toBitVec 80 := by simpa using hsw
  have hjeq : j = min args.length a.a.nIdx := by
    have h := hge
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
    lia
  have hgeoF : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) ≤ a.rl.toNat := by lia
  have hw : ∀ i, i < 9 → WrOK (s.regs.rbx.toBitVec + BitVec.ofNat 64 (8 * i)) 8 := by
    intro i hi; rw [hrbx]; exact (po_rec_acc T hra hgeoF i hi).2
  have hw32 : WrOK (s.regs.rbx.toBitVec + 32#64) 8 := by
    have h := hw 4 (by lia); rwa [show (BitVec.ofNat 64 (8 * 4) : BitVec 64) = 32#64 from rfl] at h
  have hw40 : WrOK (s.regs.rbx.toBitVec + 40#64) 8 := by
    have h := hw 5 (by lia); rwa [show (BitVec.ofNat 64 (8 * 5) : BitVec 64) = 40#64 from rfl] at h
  have hw48 : WrOK (s.regs.rbx.toBitVec + 48#64) 8 := by
    have h := hw 6 (by lia); rwa [show (BitVec.ofNat 64 (8 * 6) : BitVec 64) = 48#64 from rfl] at h
  have hw56 : WrOK (s.regs.rbx.toBitVec + 56#64) 8 := by
    have h := hw 7 (by lia); rwa [show (BitVec.ofNat 64 (8 * 7) : BitVec 64) = 56#64 from rfl] at h
  have hw64 : WrOK (s.regs.rbx.toBitVec + 64#64) 8 := by
    have h := hw 8 (by lia); rwa [show (BitVec.ofNat 64 (8 * 8) : BitVec 64) = 64#64 from rfl] at h
  obtain ⟨hRlo, hR8, hRhi⟩ := hrec.1
  have hr12n : s.regs.r12.toBitVec.toNat = a.a.R := by rw [hr12]; exact hrdi
  have hrdOff : ∀ c : Nat, c ≤ 48 →
      (s.regs.r12.toBitVec + BitVec.ofNat 64 c - a.a.base).toNat = a.a.R + c - a.a.base.toNat := by
    intro c hc
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr12n]
    have := a.a.base.isLt
    lia
  have hrd32 : RdOK (s.regs.r12.toBitVec + 32#64) 8 :=
    RdOK.within hxacc (by rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, hrdOff 32 (by lia)]; lia)
  have hrd40 : RdOK (s.regs.r12.toBitVec + 40#64) 8 :=
    RdOK.within hxacc (by rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, hrdOff 40 (by lia)]; lia)
  have hrd48 : RdOK (s.regs.r12.toBitVec + 48#64) 8 :=
    RdOK.within hxacc (by rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, hrdOff 48 (by lia)]; lia)
  have hmodel : @iotaPartsOfAtF2 RState T.I a.a.rr a.a.rP a.a.nIdx a.a.i a.a.rl a.σ
      = .ok (some ⟨fds, outI, a.a.rr.us, a.a.rr.params⟩, σk) := by
    have h := hdone [] σk (by
      rw [List.drop_eq_nil_of_le (by rw [List.length_take]; lia), @liftIdxArgsF2.eq_1 RState T.I]; rfl)
    rwa [List.append_nil] at h
  have hl := a.rl.isLt
  have hP0 : (P0 a).toNat = a.rt.toNat + round8 (4 * nFOf a) := by
    simp only [ConLecheX86.F2.Prove.F11.Iota.PartsOf.P0, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hFD0 : (FD0 a).toNat = a.rt.toNat + (round8 (4 * nFOf a) + 72) := by
    simp only [ConLecheX86.F2.Prove.F11.Iota.PartsOf.FD0, BitVec.toNat_add, BitVec.toNat_ofNat, hP0]; lia
  have hrtF : (rtF a).toNat = a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) := by
    simp only [ConLecheX86.F2.Prove.F11.Iota.PartsOf.rtF, BitVec.toNat_add, BitVec.toNat_ofNat, hFD0]; lia
  have hrtI : (rtI a args.length).toNat
      = a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a) + round8 (4 * args.length)) := by
    simp only [ConLecheX86.F2.Prove.F11.Iota.PartsOf.rtI, BitVec.toNat_add, BitVec.toNat_ofNat, hrtF]; lia
  xrun hk
  xend
  refine po_ret_tail T (some ⟨fds, outI, a.a.rr.us, a.a.rr.params⟩) σk xk φk (rtI a args.length)
    s.regs.rsp.toBitVec
    (s.regs.rsp.toBitVec ↦₆₄ a.rt)
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a))
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (amtOf a))
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 args.length)
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 tt.1)
    hsp0 h72 (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)
    (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)
    ?hrsp hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨⟨hmodel, ?hres, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, hka, hext,
      hφ, hext_pk, ?hrtle, hroomok⟩, hgeo.2.2.1⟩ ?hmem
  case hrsp => show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
               rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hrtle => show a.rt.toNat ≤ (rtI a args.length).toNat
                lia
  case hres =>
    refine ⟨⟨fun h => ?_, fun h => absurd h (by simp)⟩, fun p hp => ?_⟩
    · exfalso
      have h' : P0 a = 0#64 := by rw [← hrbx]; exact h
      have h0 : (P0 a).toNat = 0 := by rw [h']; rfl
      lia
    · obtain rfl := Option.some.inj hp
      exact ⟨hfdsL, houtL⟩
  case hmem =>
    show m ⊨ _
    have e32 : (s.regs.r12.toBitVec + 32#64 - a.a.base).toNat = a.a.R + 32 - a.a.base.toNat := by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl]; exact hrdOff 32 (by lia)
    have e40 : (s.regs.r12.toBitVec + 40#64 - a.a.base).toNat = a.a.R + 40 - a.a.base.toNat := by
      rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl]; exact hrdOff 40 (by lia)
    have e48 : (s.regs.r12.toBitVec + 48#64 - a.a.base).toNat = a.a.R + 48 - a.a.base.toNat := by
      rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl]; exact hrdOff 48 (by lia)
    rw [hrbx, e32, e40, e48, ← hjeq] at hm
    have hch : m ⊨ (((IbList a.rt (cells32 tys) ∗
          memRegion (a.rt + BitVec.ofNat 64 (4 * tys.length))
            (round8 (4 * tys.length) - 4 * tys.length)) ∗
        (IbList (FD0 a) (cells32 fds) ∗
            memRegion (FD0 a + BitVec.ofNat 64 (4 * fds.length))
              (round8 (4 * fds.length) - 4 * fds.length)) ∗
          (IbList (rtF a) (cells32 outI) ∗
              IbList (rtF a + BitVec.ofNat 64 (4 * j)) (cells32 (args.drop j)) ∗
                memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
                  (round8 (4 * args.length) - 4 * args.length)) ∗
            (P0 a) ↦₆₄ FD0 a ∗ (P0 a + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a) ∗
              (P0 a + 16#64) ↦₆₄ rtF a ∗ (P0 a + 24#64) ↦₆₄ BitVec.ofNat 64 j ∗
                (P0 a + 32#64) ↦₆₄ a.a.ws.getD ((a.a.R + 32 - a.a.base.toNat) / 8) 0#64 ∗
                  (P0 a + 40#64) ↦₆₄ a.a.ws.getD ((a.a.R + 40 - a.a.base.toNat) / 8) 0#64 ∗
                    (P0 a + 48#64) ↦₆₄ a.a.ws.getD ((a.a.R + 48 - a.a.base.toNat) / 8) 0#64 ∗
                      (P0 a + 56#64) ↦₆₄ 0#64 ∗ (P0 a + 64#64) ↦₆₄ 0#64) ∗
      (((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec ∗
            (s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec ∗
              (s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec ∗
                (s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec ∗
                  (s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec ∗
                    (s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 tt.1 ∗
                      (s.regs.rsp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 args.length ∗
                        (s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (amtOf a) ∗
                          (s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a) ∗
                            s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
        (KCells T.V a.S a.B xk ∗
            KnotWords a.S a.lim φk false ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗
          IbRoom a.S a.rb (rtI a args.length) a.rl ∗ (a.a.base ↦₆₄* a.a.ws) ∗ R)) := by
      xsep hm
    have hwf : σk.store.WF := hrep.1.wf
    have hout := Satisfies.mono (sepConj_mono_left (room_out T a tys fds outI args j
      (a.a.ws.getD ((a.a.R + 32 - a.a.base.toNat) / 8) 0#64)
      (a.a.ws.getD ((a.a.R + 40 - a.a.base.toNat) / 8) 0#64)
      (a.a.ws.getD ((a.a.R + 48 - a.a.base.toNat) / 8) 0#64)
      hstrip.2.2.2.1 hfdl houtl (by lia) hroom0.al_top hgeoI hnF
      (by rw [← hrbp]; exact s.regs.rbp.toBitVec.isLt)
      (fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hfdsL h hh)) (fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (houtL h hh))
      hrec.2.2.2.2.2.1 rfl hrec.2.2.2.2.2.2.1)) hch
    simp only [hrbx, sigPO, ConLecheX86.Prove.F11.Iota.PartsOf.FrameP]
    xsep hout

end ConLecheX86.F2.Prove.F11.Iota.PO198
