import ConLecheX86.F2.Prove.F9.Sg.TryCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg.Try

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR} {W S : BitVec 64} {T2 : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T2) (hV : PinsVIR A T2 W) (hFL : DmCertCheck.FvLiftR A) (hGE : DivModPin.GrowsExt A)
  (x : AArgsR A TryA) (R : SepProp) (ra : Int64) (t : MachineData) (ha : ArgOK A W S x t)

include hk hV ha in
/-- **From the entry**: the four saved registers and the frame, the arguments in their registers, `m = min ns np`. -/
theorem r_entry : (cuts A W S x R ra t).Region ((tryA A W S).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hrsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hroom := ha.room
  have hr40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hrd, hwr, -, -, -, -⟩ := stk ha hr40
  have hsT : s.regs.rsi.toBitVec = x.a.T := by rw [hsi]; exact ha.rsi
  have hsB : s.regs.rdi.toBitVec = blk W x.a := by rw [hdi]; exact ha.rdi
  have hsP : s.regs.rdx.toBitVec = x.a.P := by rw [hdx]; exact ha.rdx
  have hrdT : RdOK s.regs.rsi.toBitVec 32 := by rw [hsT]; exact ha.rdT
  rw [try_pre] at hmem ⊢
  have hH : VHeldR A x.S x.B x.σ x.g := by
    have h := hmem
    simp only [ACellsR] at h
    exact vheld_ofR A h (by xent)
  have hk0 := Keep.init ha
  obtain ⟨hrdB, hmb⟩ := blk_words hV ha hk0 hH
  have hrb8 := hrdB.sub 8 8 (by decide)
  rw [← hsB] at hrb8 hmb
  rw [noMem_rsp t, frame_top (u := t.regs.rsp.toBitVec) (by lia), ← hrsp]
  simp only [TryX, TaskCells]
  rw [← hsT]
  xrun hk
  refine wpS_rd (hmb _ ?Rm ?hent).2.1 (fun hw => ?_)
  case hent =>
    simp only [ACellsR]
    xent
  xrun hk
  xcut (.cg x.σ x.g 0)
  · exact ⟨⟨hr40, h14, h15, hdf, hkept, hsT, hsB, hsP⟩, hk0, trivial, Nat.zero_le _, rfl⟩
  · have e1 : s.regs.rsp.toBitVec - 40#64 + 4#64 = s.regs.rsp.toBitVec - 36#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e2 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e3 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e4 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e5 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e6 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [min_word ha.ns8 ha.sp8] at hm
    simp only [MemF, TryX, TaskCells]
    rw [← hsT, ← hbx, ← hbp, ← h12, ← h13, e1, e2, e3, e4, e5, e6]
    xsep hm

end

end ConLecheX86.F2.Prove.F9.Sg.Try
