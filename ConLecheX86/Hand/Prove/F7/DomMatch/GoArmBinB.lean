import ConLecheX86.Hand.Prove.F7.DomMatch.GoFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_bin_b {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .bin_b := by
  xenter hk
  obtain ⟨hAt, ⟨hg, hc⟩, ty, b, ty', b', hor, hgm⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  obtain ⟨-, hb, -, hdb, -, hdb', -, hw2, -, hw2t, hu, hut⟩ := bin_kids hok hde hdt hor
  have h32 := lt32' hok hde
  have h32t := lt32' hok hdt
  have hb32 := (kid_facts2 hok hdb).2.2
  have hb32' := (kid_facts2 hok hdb').2.2
  have hbv := unit_val hw2 hb32
  have hbv' := unit_val hw2t hb32'
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hAt0 : At n x t s := ⟨hsp, hsv, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB,
    hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hdx : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
    have : s.regs.rdx.toBitVec.toNat < 65535 := by simpa [satLbr] using hd
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    have hlt : s.regs.rdx.toBitVec.toNat + 1 < satLbr := by
      have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = true›
      simp only [BitVec.ult, decide_eq_true_eq, hdx] at h
      simpa [satLbr] using h
    xcut .top
    · refine ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_, hg⟩
      · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat).isSome
        rw [hbv]; exact hdb
      · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat).isSome
        rw [hbv']; exact hdb'
      · show (s.regs.rdx.toBitVec + 1#64).toNat < satLbr
        rw [hdx]; exact hlt
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < n
        rw [hbv]; omega
      · rw [hgm]; simp only [goModel]; rw [hbv, hbv', hdx, decide_eq_true hlt, Bool.true_and]
    · exact arm_mem hsp h14 h15 hm
    · show 3 * (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2 <
        3 * s.regs.rdi.toBitVec.toNat
      rw [hbv]; omega
  ·
    have hge : ¬ (s.regs.rdx.toBitVec.toNat + 1 < satLbr) := by
      have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, hdx] at h
      simpa [satLbr] using h
    xend
    refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
    rw [hmod, hgm, decide_eq_false hge, Bool.false_and]; rfl

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
