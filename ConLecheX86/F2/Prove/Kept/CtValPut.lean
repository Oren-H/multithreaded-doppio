import ConLecheX86.F2.Prove.Kept.CtPut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.Prove.Kept.CtPut (frame48 low32 sat_open2 wpS_open2)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.CtPut

def valB0 : Program := ⸨prog|
kr_ctval_put:
    testl $1024, 0(%r15,%rdi,4)
    jne kr_ctval_put__fresh
    movl %esi, 28(%r15,%rdi,4)
    retq⸩

def valB1 : Program := ⸨prog|
kr_ctval_put__fresh:
    pushq %rdi
    pushq %rsi
    subq $8, %rsp
    callq kr_fresh
    addq $8, %rsp
    popq %rsi
    popq %rdi
    testl $1024, 0(%r15,%rdi,4)
    jne kr_ctval_put__skip
    movl %esi, 28(%r15,%rdi,4)⸩

def valB2 : Program := ⸨prog|
kr_ctval_put__skip:
    retq⸩

def valCode : Program := valB0 ++ valB1 ++ valB2

variable [XHost]

set_option maxHeartbeats 1000000 in

theorem val_entry {k : Nat} (hk : XInfixAt valCode k) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts 4 "kr_ctval_put" x R ra t).Region ((ctPutC 4).Outcome 48 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hhh, hlen, hsi, hfok, cn, cu, hcn⟩, ⟨hacc, harea⟩, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hC3 := (hacc.nodes hfok.1).c3 hcn hdi
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  have hCw : WrOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 28#64) 4 := by first | exact hC3.2 | (rw [h15]; exact hC3.2)
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * x.fx.img.us.length) := hBw
  have hlen32 : x.fx.img.us.length ≤ 2 ^ 32 := by
    rw [hfok.1.arena.len]; exact hfok.1.wf.cap_le
  rw [ctPutC_pre]
  simp only [fCells, StoreCells2]
  rw [← h14, ← h15, ← hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  obtain ⟨hsr, hsw⟩ := hstk
  have hh32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by lia
  xrun hk
  ·
    have hg : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
        = 0#32 := by assumption
    rw [hdi] at hg
    have hn : nresW x.fx.img.us x.h = false := by
      have := guard_nres x.fx.img.us x.h; rw [hg] at this; simpa using this
    xend
    refine cp_ret (st' := x.fx.st) (img' := { x.fx.img with us := put3 4 x.fx.img.us x.h x.v })
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      (post_clear hn ⟨rfl, rfl⟩) ?_
    rw [hsp, h14, h15, hdi, low32 hsi] at hm
    simp only [fCells, StoreCells2, put3_def]
    rw [show t.regs.rsp.toBitVec - 32#64 - 16#64 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm
  ·
    have hg : ((x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
        == 0#32) = false := by assumption
    rw [hdi, guard_nres] at hg
    have hn : nresW x.fx.img.us x.h = true := by simpa using hg
    have e32 : memRegion (s.regs.rsp.toBitVec - 48#64) 32 = memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗
        (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8) := by
      rw [show (32 : Nat) = 16 + 16 from rfl, memRegion_split _ 16 16 (by decide),
        show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show (16 : Nat) = 8 + 8 from rfl, memRegion_split (s.regs.rsp.toBitVec - 32#64) 8 8 (by decide),
        show s.regs.rsp.toBitVec - 32#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rw [e32]
    xcallHe hf with x.fx (frame := F)
    case hd => lia
    case hmem =>
      simp only [freshC, fCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 32#64 - 16#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfok
      exact ⟨f1, hdi.trans hhh.symm, f2, f3, f4, f5, f6, f7⟩
    case hend =>
      intro ra' a' s' hends hm'
      have hg' := GiveUpAt.trans (t := t) hends h14 h15 hkept
      repeat (first
        | exact Runs.done (Or.inl (Or.inr ⟨hg', hm'⟩))
        | replace hm' := ConLecheX86.Prove.Kept.Fresh.any_absorb hm')
    case hacc =>
      refine ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, ?_⟩
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hret =>
      intro s' _
      simp only [freshC]
      refine wpS_open2 (fun st1 img1 hφ => ?_)
      obtain ⟨hfs, hok1, hfw, hrax⟩ := hφ
      have hlen1 : img1.us.length = x.fx.img.us.length := hfw.2.1
      have hB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hB
      simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hdi, guard_nres] at hg1
        have hn1 : nresW img1.us x.h = true := by simpa using hg1
        xend
        refine cp_ret2 (a := s.regs.rsi.toBitVec) (b := s.regs.rdi.toBitVec) (st' := st1) (img' := img1)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
          (post_set hn ⟨img1, hfs, hok1, hfw, by rw [if_pos hn1]⟩) ?_
        rw [hsp, h14, h15] at hm
        simp only [fCells, StoreCells2]
        rw [show t.regs.rsp.toBitVec - 32#64 - 16#64 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hdi] at hg1
        have hn1 : nresW img1.us x.h = false := by
          have := guard_nres img1.us x.h; rw [hg1] at this; simpa using this
        xend
        refine cp_ret2 (a := s.regs.rsi.toBitVec) (b := s.regs.rdi.toBitVec) (st' := st1)
          (img' := { img1 with us := put3 4 img1.us x.h x.v })
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
          (post_set hn ⟨img1, hfs, hok1, hfw, by rw [if_neg (by rw [hn1]; decide)]⟩) ?_
        rw [hsp, h14, h15, hdi, low32 hsi] at hm
        simp only [fCells, StoreCells2, put3_def]
        rw [show t.regs.rsp.toBitVec - 32#64 - 16#64 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xsep hm

theorem valPut_meets_code {k : Nat} (hk : XInfixAt valCode k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh")) :
    (ctPutC 4).Meets 48 (Kraken.Labels.label! "kr_ctval_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts 4 "kr_ctval_put" x R ra t).runs_label (fun | .entry => val_entry hk hf x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩ hmem

end ConLecheX86.F2.Prove.Kept.CtPut
