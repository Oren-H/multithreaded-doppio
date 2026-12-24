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

set_option maxHeartbeats 20000000 in
theorem r_proj {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : GoA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .proj := by
  xenter hk
  obtain ⟨hAt, ⟨hg, hc⟩, sn, i, e, sn', i', e', hv, hvt⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB, hrS, hrA, hsa,
    hstk, hmod, hp10, hp11⟩ := hAt
  obtain ⟨-, hfl, -, hu, h32⟩ := live_facts2 hok hv
  obtain ⟨-, hflt, -, hut, h32t⟩ := live_facts2 hok hvt
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hu hut
  obtain ⟨hsn, he, hde'⟩ := kids_of_decodeE hde hv
  obtain ⟨hsn', he', hdt'⟩ := kids_of_decodeE hdt hvt
  have hsn : @LT.lt Nat instLTNat sn s.regs.rdi.toBitVec.toNat := hsn
  have he : @LT.lt Nat instLTNat e s.regs.rdi.toBitVec.toNat := he
  have hsn' : @LT.lt Nat instLTNat sn' s.regs.rsi.toBitVec.toNat := hsn'
  have he' : @LT.lt Nat instLTNat e' s.regs.rsi.toBitVec.toNat := he'
  obtain ⟨hw2, hw3⟩ := u64At_pack hfl.1 (by omega) (by omega)
  obtain ⟨hw2t, hw3t⟩ := u64At_pack hflt.1 (by omega) (by omega)
  have hi6 : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 i := hfl.2
  have hi6t : u64At x.img.us (s.regs.rsi.toBitVec.toNat + 6) = BitVec.ofNat 64 i' := hflt.2
  have hi := proj_fits hok hv
  have hi' := proj_fits hok hvt
  have hw2n : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 sn := hw2
  have hw2tn : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 sn' := hw2t
  have hw3n : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 e := hw3
  have hw3tn : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 e' := hw3t
  have hev := unit_val hw3n (by omega)
  have hev' := unit_val hw3tn (by omega)
  have hdm := dm_proj (args := x.args) (n := x.cs.length) (k := x.cs.length) hc hv hvt he
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hAt0 : At n x t s := ⟨hsp, hsv, hdf, hkept, hal, hok, hlim, ⟨hbx, hbp, htop, hde, hdt, hd, hcs⟩, hn, hrB,
    hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hsn32 : @LT.lt Nat instLTNat sn (2 ^ 32) := by omega
  have hsn32' : @LT.lt Nat instLTNat sn' (2 ^ 32) := by omega
  xstep 3
  xstep 1
  ·
    rename_i hne
    have hF : @BEq.beq Nat _ sn sn' = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl
      rw [hw2n, hw2tn] at hne; simp at hne
    xrun hk
    xend
    refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
    rw [hmod]; simp only [goModel]; rw [hdm, hF, Bool.false_and, Bool.false_and]; rfl
  · rename_i heq
    have hT : @BEq.beq Nat _ sn sn' = true := by
      rw [hw2n, hw2tn] at heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      rw [beq_iff_eq]; omega
    xstep 3
    ·
      rename_i hne
      have hF : @BEq.beq Nat _ i i' = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl
        rw [hi6, hi6t] at hne; simp at hne
      clear hne
      xrun hk
      xend
      refine arm_ret (by rw [hsp]) hdf hsv hp10 hp11 ?_ (arm_mem_ret hsp h14 h15 hm)
      rw [hmod]; simp only [goModel]; rw [hdm, hT, hF, Bool.true_and, Bool.false_and]; rfl
    · rename_i heq'
      have hTi : @BEq.beq Nat _ i i' = true := by
        rw [hi6, hi6t] at heq'
        have := congrArg BitVec.toNat heq'
        simp only [BitVec.toNat_ofNat] at this
        rw [beq_iff_eq]; omega
      xrun hk
      xcut .top
      · refine ⟨At.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ hd ?_ ?_, hg⟩
        · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat).isSome
          rw [hev]; exact hde'
        · show (x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 3) 0#32)).toNat).isSome
          rw [hev']; exact hdt'
        · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < n
          rw [hev]; omega
        · simp only [goModel]; rw [hdm, hT, hTi, Bool.true_and, Bool.true_and, hev, hev']
      · exact arm_mem hsp h14 h15 hm
      · show 3 * (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat + 2 <
          3 * s.regs.rdi.toBitVec.toNat + 1
        rw [hev]; omega

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
