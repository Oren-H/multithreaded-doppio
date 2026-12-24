import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN lpGoC LpCells LArgs wpS_callLp LpAns LpNo)
open ConLecheX86.Hand.Lp (usedN allLP_of_usedN LpInvU DictOK Claim)
open ConLecheX86.Hand.Prove.Lpu (UArgs RCells tOff tOff8 tWords uslot uidx slotA slot_key slot_mask uslot_words idx_eq)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu2.Top (TArgs2 RInv2 TCells2 TArgsOK2 TPost2 TAcc2 allLPU2 firstC firstW FirstSays)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- Every question of the list is asked (`names_replay`); the answer is 2. -/
theorem f_late {k : Nat} (hk : XInfixAt firstCode k) (hrep : replayC.Meets 0 (Kraken.Labels.label! "names_replay")) (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : BitVec 32) (aws : List (BitVec 64)) (v : BitVec 64) : (fcuts x R ra t).Region (firstC.Outcome 0 x R ra t) (.late g aws v) := by
  xenter hk
  obtain ⟨hmid, hwk⟩ := hpre
  obtain ⟨hsp, ⟨hbp, h13, h14, h15⟩, hr12, hdf, hkept, hargs, hacc, hal16, hretT, hlpT⟩ := id hmid
  obtain ⟨hargsN, ⟨hR1, hRb, hR2, hRb2, hlo48, hq0⟩, hlo64⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS, hqa⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.n.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hRd : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
    exact this
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← e0]; exact hretT
  have hc8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  obtain ⟨D, dw, ws, D2, dw2, ws2, hD, hdw, hws, hD2, hdw2, hws2⟩ : ∃ D dw ws D2 dw2 ws2, x.D = D ∧ x.dw = dw ∧ x.ws = ws ∧ x.D2 = D2 ∧ x.dw2 = dw2 ∧ x.ws2 = ws2 :=
    ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, acct x.q v = q := ⟨_, rfl⟩
  have hqh : FrLater.Holds x.n.st q := by rw [← hq]; exact FrLater.Holds.setSum hq0 v
  have hqc : FrLater.Acc s.regs.r14.toBitVec q := by rw [h14, ← hq]; exact FrLater.Acc.same (a := x.q) rfl hqa
  simp only [FMem, NCells]
  rw [← hsp, e1, e2, e0, ← h14, ← h15, area_cut (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by lia), hD, hdw, hws, hD2, hdw2, hws2, hq]
  rw [← h14] at hrL hwR hwT hwD2 hwS hRb2
  rw [← h15] at hrB
  rw [hD, hdw, hws] at hR1
  rw [hD, hD2, hdw2, hws2] at hR2
  xrun hk
  xcallHe hrep with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.n.st, x.n.us, x.n.lim, x.n.lo, ⟨D, dw, ws, D2, dw2, ws2⟩, q⟩ : NamesLater.LArgs) (frame := Fs)
  case Fs =>
    exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ g) ∗
      ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗ (x.n.A ↦₆₄* aws) ∗ R
  case hd => lia
  case hmem =>
    simp only [replayC, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hc8, memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; lia
  case hdf => exact hdf
  case hargs =>
    refine ⟨rfl, rfl, ⟨hwf, har, ⟨hR1, hR2⟩, hqh, hRb2, hlo48⟩, ?_⟩
    show x.n.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
    lia
  case hacc => exact ⟨hrB, hrL, hwR, hwT, hwD2, hwS, hqc, hsa8⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hc8]
    exact hsa8.guard (by lia)
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg.1 h14 h15 hkept, hg.2⟩, any1 (any1 (any1 (any1 (any1 (any1 (any1 (any1 hm')))))))⟩))
  case hret =>
    intro s2 _ mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [replayC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hv', hle⟩, hh1⟩ := hh1

    refine (show wpS _ _ _ _ (Satisfies _) from ?_) mm ⟨hh, hh1, hh2⟩
    simp only [LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hc8, memRegion_zero, SepProp.emp_sepConj]
    xrun hk
    xend
    refine f_ret (x := x) g aws v' (FrLater.zero q) none ?_ rfl ⟨rfl, hbp, rfl, h13, h14, h15⟩ hkept hwk hv' (by rw [hD, hD2]; exact hle) (FrLater.Holds.none hqh.1 rfl) (fun b h => by cases h) rfl ?_
    · show s.regs.rsp.toBitVec + 32#64 = _
      rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [NCells]
      rw [area_cut3 (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by lia), ← hsp, e1, e2, e0, ← h14, ← h15, area_cut (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by lia)]
      have hm2 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.n.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.n.lim) ∗ RCells (s.regs.r14.toBitVec + rOff) v'.D v'.dw v'.ws ∗
          R2Cells (s.regs.r14.toBitVec + rOff) v'.D2 v'.dw2 v'.ws2 ∗ FrLater.cells s.regs.r14.toBitVec (FrLater.zero q) ∗ memRegion x.n.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.n.lo.toNat) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ g) ∗
          ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗ (x.n.A ↦₆₄* aws) ∗ R := by xsep hm
      have hm3 := Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)))) hm2
      xsep hm3

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
