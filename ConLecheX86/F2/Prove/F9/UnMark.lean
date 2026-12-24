import ConLecheX86.F2.Prove.F9.UnAsk
import ConLecheX86.F2.Prove.F9.CrMarkB
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.F2.Prove.F9.Cr (MOK SameNum MOK.put SameNum.put)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc IsPlace Place keyP numW)
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Un

def PutRest (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (W : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ W) ∗
    ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R

theorem mem1_eq (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (i : Place) : Mem1 x R ra t c i = NumCells x.S c ∗ PutRest x R ra t (packB i.off t.regs.rbp.toBitVec) := by
  unfold Mem1 UnCells PutRest
  generalize NumCells x.S c = N
  ac_rfl

variable [XHost]

set_option maxHeartbeats 2000000 in
theorem r_mark {k : Nat} (hk : XInfixAt code_go k) (ans : Handle → Option Bool) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (c : NumSt) (i : Place) :
    (cuts ans x R ra t).Region (Out ans x R ra t) (.mark v c i) := by
  xenter hk
  obtain ⟨⟨hrs, hbx1, h121, h131, h141, h151, hbp, hdf, hkept⟩, hent, hv, hans, hi, haok⟩ := hpre
  obtain ⟨⟨h14, h15, hbp0, h13, hdi, hmd, hwf, har, hve, hspec, -, hlo⟩, ⟨hrB, hwS, hwN, hsa⟩, hal16, hlim, hretT⟩ := id hent
  have hmo : MOK ans c := haok.1
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h141]; exact h14
  have hh32 := live_lt hwf har hv
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hrs.symm
  have hR : RdOK s.regs.rsp.toBitVec 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec from e1] at this
    exact RdOK.of_wr this
  have hrN : RdOK (x.S + 3640#64) 4 := RdOK.of_wr (hwS.sub 3640 4 (by decide))
  rw [← h14s] at hrN hwN
  have hplace := place_sar hi hbp0
  have hlow := low_pack i.off hbp0
  have hkey : s.regs.rbp.toBitVec + BitVec.setWidth 64 (numW c.num) <<< 32 = keyP x.h 0 c.num := by
    rw [BitVec.add_comm]; unfold Wn.numW; exact Wn.keyP_reg0 hmo.pos hmo.ok.num hh32 hbp
  have hcells := fun c' => mem1_eq x R ra t c' i
  rw [hcells, ← h14s]
  generalize packB i.off t.regs.rbp.toBitVec = W at hplace hlow hcells ⊢
  generalize hK : keyP x.h 0 c.num = K at hkey
  have hrd : X86WP.MemRd (Satisfies (NumCells s.regs.r14.toBitVec c ∗ PutRest x R ra t W)) (s.regs.r14.toBitVec + 3640#64) .W32 (numW c.num) :=
    MemRd.of_pts32 (Entails.of_eq (by unfold NumCells; rw [sepConj_assoc]))
  have hput : PutRest x R ra t W = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ W) ∗
      ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R := by
    unfold PutRest; rw [e1]
  rw [hput]
  generalize hN : NumCells s.regs.r14.toBitVec c = N
  xstep 3
  rw [← hN, ← hput]
  xstep 4
  rw [hkey, hplace]
  refine Wn.Key.wpS_putK (S := s.regs.r14.toBitVec) (c := c) (i := i) (F := PutRest x R ra t W) rfl hmo.ok hi rfl hwN.1 hwN.2.2 (Entails.refl _) ?_
  show wpS _ _ _ _ (Satisfies (NumCells s.regs.r14.toBitVec (Wn.Key.putK c i K _) ∗ _))
  generalize hc' : Wn.Key.putK c i K _ = c'
  have haok' : AOK ans x c' := by
    subst hc'; subst hK
    exact ⟨hmo.put hi hh32 hans _, haok.2.trans (SameNum.put _ _ _ _)⟩
  unfold PutRest
  rw [e1, e0]
  xrun hk
  xend
  refine un_ret1 (c := c') (i := i) (b := true) hlo8 (by show s.regs.rsp.toBitVec + 16#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
    ⟨hbx1, UInt64.toBitVec_inj.mp hlow, h121, h131, h141, h151⟩ hkept haok' hans rfl ?_
  rw [hcells, ← h14s]
  unfold PutRest
  rw [e1, e0]
  xsep hm

end ConLecheX86.F2.Prove.F9.Un
