import ConLecheX86.F2.Prove.F11.RfvBGoArm
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.RfvGoArm
import ConLecheX86.F2.Prove.F11.RfvGoCuts
import ConLecheX86.F2.Prove.F11.RfvGoREntry

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.GoM

open ConLecheX86.F2.Prove.F11.Rfv.GoM (hdr_tag8 split40 stack_top)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvB
variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_miss_let {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (a b c : Handle) :
    (cuts V dm dd x R ra t).Region ((goC V dm dd).Outcome dd x R ra t) (.miss (.letE a b c)) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsaved, hdf, hkept, hE, hge⟩, hrax, hrcx, hrdx, hv, -⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have hd64 := hE.dd64
  have hal : BitVec.setWidth 8 s.regs.rax.toBitVec = 8#8 := by
    rw [hrax]
    first
    | exact hdr_tag8 hE.iok hv
    | (rw [BitVec.setWidth_setWidth_of_le _ (by lia)]; exact hdr_tag8 hE.iok hv)
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 48) (by lia)
  rw [← hsp] at hrs hws
  have hrcB : True ∧ s.regs.rcx.toBitVec = slotAddr x t := ⟨trivial, hrcx⟩
  have hrdB : True ∧ s.regs.rdx.toBitVec = keyOf t := ⟨trivial, hrdx⟩
  clear hrcx hrdx
  simp only [Mem0, GCells, RCells, StoreCells, HotCells, WalkCells, GS.ofA]
  rw [split40 _ (by lia) hd64, ← hsp, ← h14, ← h15, ← hbx]
  xnormt
  as_aux_lemma =>
    xrun hk
    all_goals first | xtagno hal | skip
    xcut (.lett a b c)
    · exact ⟨⟨⟨by dsimp only; rw [hsp], hbx, h12, h14, h15, hdf, hkept⟩, hE, hge⟩, hdi, hv⟩
    · simp only [Mem5, Pushed5, GCells, RCells, StoreCells, HotCells, WalkCells, GS.ofA]
      rw [← hsp, ← hdi, ← hrcB.2, ← hrdB.2, ← hbp, ← h13, ← h14, ← h15, ← hbx]
      xnormt
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_miss_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (sn : Handle) (i : Nat) (e : Handle) :
    (cuts V dm dd x R ra t).Region ((goC V dm dd).Outcome dd x R ra t) (.miss (.proj sn i e)) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsaved, hdf, hkept, hE, hge⟩, hrax, hrcx, hrdx, hv, -⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have hd64 := hE.dd64
  have hal : BitVec.setWidth 8 s.regs.rax.toBitVec = 11#8 := by
    rw [hrax]
    first
    | exact hdr_tag8 hE.iok hv
    | (rw [BitVec.setWidth_setWidth_of_le _ (by lia)]; exact hdr_tag8 hE.iok hv)
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 48) (by lia)
  rw [← hsp] at hrs hws
  have hrcB : True ∧ s.regs.rcx.toBitVec = slotAddr x t := ⟨trivial, hrcx⟩
  have hrdB : True ∧ s.regs.rdx.toBitVec = keyOf t := ⟨trivial, hrdx⟩
  clear hrcx hrdx
  simp only [Mem0, GCells, RCells, StoreCells, HotCells, WalkCells, GS.ofA]
  rw [split40 _ (by lia) hd64, ← hsp, ← h14, ← h15, ← hbx]
  xnormt
  as_aux_lemma =>
    xrun hk
    all_goals first | xtagno hal | skip
    xcut (.proj sn i e)
    · exact ⟨⟨⟨by dsimp only; rw [hsp], hbx, h12, h14, h15, hdf, hkept⟩, hE, hge⟩, hdi, hv⟩
    · simp only [Mem5, Pushed5, GCells, RCells, StoreCells, HotCells, WalkCells, GS.ofA]
      rw [← hsp, ← hdi, ← hrcB.2, ← hrdB.2, ← hbp, ← h13, ← h14, ← h15, ← hbx]
      xnormt
      xsep hm

end ConLecheX86.F2.Prove.F11.RfvB.GoM
