import ConLecheX86.F2.Prove.F11.RfvBGoSlot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.RfvGoCuts

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvB
variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_memo {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) :
    (cuts V dm dd x R ra t).Region ((goC V dm dd).Outcome dd x R ra t) (.memo v) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsaved, hdf, hkept, hE, hge⟩, hrax, hv, hcomp⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hh32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hE.h32
  have hr32 : t.regs.r12.toBitVec.toNat < 2 ^ 32 := hE.r12
  have hnw := hE.wnw
  have hlen2 : x.ws.length = 2097152 := hE.wlen
  have hwA2 : WrOK x.wbase 16777216 := hE.wA
  have h928 := hE.r928
  have h532 := hE.w532
  rw [← h14] at h928 h532
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hE.stk.ret hE.dd64
  have hkey := key_of hdi h12 hh32 hr32
  obtain ⟨hJ16, hJdiv, hJlt⟩ := slotJ_facts t
  have hJ : 16 * slotIx t / 8 + 1 < x.ws.length := by rw [hlen2]; simp only [aWords, kWords] at hJlt; lia
  have hrcx : (x.wbase + BitVec.ofNat 64 (16 * slotIx t)).toNat = x.wbase.toNat + 16 * slotIx t :=
    slotAddr_toNat x t hnw
  have hj2 := slotIx_lt t
  simp only [Mem0, GCells, RCells, StoreCells, HotCells, WalkCells, GS.ofA]
  rw [slot_split x.wbase x.ws hJ16 hJ]
  rw [← hsp, ← h14, ← h15, ← hbx]
  xnormt
  xstep 10
  rw [slot_text10 _ _ t hkey, hkey]
  have ho0 : (x.wbase + BitVec.ofNat 64 (16 * slotIx t) - x.wbase).toNat = 16 * slotIx t := by
    have e : x.wbase + BitVec.ofNat 64 (16 * slotIx t) - x.wbase = BitVec.ofNat 64 (16 * slotIx t) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat]; simp only [aWords, kWords] at hj2; lia
  generalize hrc : x.wbase + BitVec.ofNat 64 (16 * slotIx t) = rc at hrcx ho0 ⊢
  have hrd16 : RdOK rc 16 := RdOK.within_wr hwA2 (by simp only [aWords, kWords] at hj2; lia)
  have hrcB : True ∧ x.wbase + BitVec.ofNat 64 (16 * slotIx t) = rc := ⟨trivial, hrc⟩
  clear hrc hrcx ho0
  as_aux_lemma =>
    xstep
    ·
      xcut (.miss v)
      · exact ⟨⟨hsp, hdi, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hE, hge⟩, hrax, hrcB.2.symm, rfl, hv, hcomp⟩
      · simp only [Mem0, GCells, RCells, StoreCells, HotCells, WalkCells, GS.ofA]
        rw [slot_split x.wbase x.ws hJ16 hJ, hrcB.2, ← hsp, ← h14, ← h15, ← hbx]
        xsep hm
    ·
      xcut (.miss v)
      · exact ⟨⟨hsp, hdi, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hE, hge⟩, hrax, hrcB.2.symm, rfl, hv, hcomp⟩
      · simp only [Mem0, GCells, RCells, StoreCells, HotCells, WalkCells, GS.ofA]
        rw [slot_split x.wbase x.ws hJ16 hJ, hrcB.2, ← hsp, ← h14, ← h15, ← hbx]
        xsep hm
    ·
      xend
      have hkw : wKey x.ws (16 * slotIx t / 16) = keyOf t := by
        first | assumption | exact Eq.symm (by assumption)
      have hgw : wGen x.ws (16 * slotIx t / 16) = x.gen := by
        first | assumption | exact Eq.symm (by assumption)
      rw [hJdiv] at hkw hgw
      have hlive := memo_hit hE.memo (slotOf_lt (keyOf t)) hkw hgw
      have hrun := hlive (ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf t) (ConLecheX86.F2.Prove.F11.Rfv.GoM.lvOf t) hh32 hr32 rfl
      have hres : (BitVec.setWidth 64 (wRes x.ws (16 * slotIx t / 16))).toNat =
          (wRes x.ws (kslot rfvKind (slotOf (keyOf t)))).toNat := by
        rw [BitVec.toNat_setWidth, hJdiv]
        exact Nat.mod_eq_of_lt (by have := (wRes x.ws (slotIx t)).isLt; lia)
      refine go_ret' (GS.ofA x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by have := hE.dd64; lia) (by dsimp only; rw [hres]; exact hrun) hE.gs ?_
      simp only [GCells, RCells, StoreCells, HotCells, WalkCells, GS.ofA]
      rw [slot_split x.wbase x.ws hJ16 hJ, hrcB.2, ← hsp, ← h14, ← h15, ← hbx]
      xsep hm

end ConLecheX86.F2.Prove.F11.RfvB.GoM
