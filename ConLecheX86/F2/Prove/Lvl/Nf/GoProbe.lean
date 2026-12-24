import ConLecheX86.F2.Prove.Lvl.Nf.GoTail
import ConLecheX86.F2.Prove.Lvl.Nf.Get
import ConLecheX86.F2.Store.GivenSlots
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

variable [XHost]

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 8000000 in
theorem r_probe (f : Fr) (σ : St) (r : Nat × Nat) (n e : Nat) : Goal x d lo R ra t (.probe f σ r n e) := by
  xenter hk
  obtain ⟨hE, hG, hr1, hr2, hF, hn, he, hcx, hj, hrun⟩ := hpre
  obtain ⟨b1, b2, b3⟩ := hE.bas
  obtain ⟨hrs, hws⟩ := hE.stk
  have hT := hG.st.tab
  have hbl := hT.blen
  have htl := hT.tlen
  have hFw := hE.fr.wr
  have hbp : x.F = s.regs.rbp.toBitVec := by rw [hG.rbp]; exact hE.rbp.symm
  have hsp := hG.sp
  obtain ⟨i, hi, hci⟩ : ∃ i, i < 2048 ∧ s.regs.rcx.toBitVec.toNat = i := ⟨_, Nat.mod_lt _ (by decide), hcx⟩
  rw [hci] at hcx
  rw [hbp] at hFw
  have hR1 : RdOK (s.regs.rbp.toBitVec + 32#64) (8 * f.bits.length) := by
    rw [hbl]; exact RdOK.of_wr (hFw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia))
  have ha1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec >>> 6)).toNat = i / 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, hci, Nat.shiftRight_eq_div_pow]; lia
  have ha2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec >>> 6) * 8#64).toNat / 8 < f.bits.length := by
    rw [BitVec.toNat_mul, ha1, BitVec.toNat_ofNat, hbl]; lia
  have hcl := cl_mod hci
  have ha3 : (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec >>> 6) * 8#64 + 32#64 - (s.regs.rbp.toBitVec + 32#64)).toNat / 8 = i / 64 := by
    generalize BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec >>> 6) = X at ha1
    rw [show s.regs.rbp.toBitVec + X * 8#64 + 32#64 - (s.regs.rbp.toBitVec + 32#64) = X * 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_mul, ha1, BitVec.toNat_ofNat]; lia
  simp only [cutMem]
  unfold BM FrM Tab
  rw [hbp]
  dsimp only
  xstep 7
  ·
    rename_i h0
    rw [ha3, hcl, bit_test _ (Nat.mod_lt _ (by decide))] at h0
    have hW1 : WrOK (s.regs.rbp.toBitVec + 32#64) (8 * f.bits.length) := by
      rw [hbl]; exact hFw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
    have hW2 : WrOK (s.regs.rbp.toBitVec + 328#64) (4 * f.tab.length) := by
      rw [htl]; exact hFw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
    have hW3 : WrOK (s.regs.rbp.toBitVec + 292#64) 4 := hFw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
    have hb1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4)).toNat = 16 * i := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hci, Nat.shiftLeft_eq]; lia
    have hb2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4)).toNat / 4 < f.tab.length := by rw [hb1, htl]; lia
    have hb3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 8#64).toNat / 4 < f.tab.length := by
      rw [BitVec.toNat_add, hb1, htl, BitVec.toNat_ofNat]; lia
    have hb4 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 12#64).toNat / 4 < f.tab.length := by
      rw [BitVec.toNat_add, hb1, htl, BitVec.toNat_ofNat]; lia
    have hk1 : (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 328#64 - (s.regs.rbp.toBitVec + 328#64)).toNat = 4 * (4 * i) := by
      generalize BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) = X at hb1
      rw [show s.regs.rbp.toBitVec + X + 328#64 - (s.regs.rbp.toBitVec + 328#64) = X by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hb1]; lia
    have hk2 : (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 336#64 - (s.regs.rbp.toBitVec + 328#64)).toNat = 4 * (4 * i + 2) := by
      generalize BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) = X at hb1
      rw [show s.regs.rbp.toBitVec + X + 336#64 - (s.regs.rbp.toBitVec + 328#64) = X + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_add, hb1, BitVec.toNat_ofNat]; lia
    have hk3 : (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 340#64 - (s.regs.rbp.toBitVec + 328#64)).toNat = 4 * (4 * i + 3) := by
      generalize BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) = X at hb1
      rw [show s.regs.rbp.toBitVec + X + 340#64 - (s.regs.rbp.toBitVec + 328#64) = X + 12#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_add, hb1, BitVec.toNat_ofNat]; lia
    have hvh : (BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat = x.h := by
      have h1 : x.h < 2 ^ 32 := decodeL_lt32 hE.ar.wf.toWF hE.dl
      rw [BitVec.toNat_setWidth, hG.rbx]; lia
    have hroom := hG.st.room
    have hvf : (BitVec.setWidth 32 (s.regs.rax.toBitVec - s.regs.rbp.toBitVec)).toNat = 33096 + 40 * r.1 := by rw [hF.1, ← hbp]; exact off_word (by lia)
    have hve : (BitVec.setWidth 32 (s.regs.rdx.toBitVec - s.regs.rbp.toBitVec)).toNat = 33096 + 40 * r.2 := by rw [hF.2, ← hbp]; exact off_word (by lia)
    have hdep : (f.dep + 1#32).toNat = d + 1 := by
      have h1 := hG.st.dep
      have h2 := hE.dlt
      rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; lia
    have hS := hG.st.kept hE.dl hG.new hn hcx he hj h0 hvh hvf hve hr1 hr2 hdep
    have hback := BM_back (R := R) (ra := ra) hE ⟨f.bits.set (i / 64) (f.bits.getD (i / 64) 0#64 ||| 1#64 <<< (i % 64)), BitVec.ofNat 32 n, f.dep + 1#32, f.np,
      putTab f.tab i (BitVec.setWidth 32 s.regs.rbx.toBitVec) (BitVec.setWidth 32 (s.regs.rax.toBitVec - s.regs.rbp.toBitVec)) (BitVec.setWidth 32 (s.regs.rdx.toBitVec - s.regs.rbp.toBitVec)), f.W⟩
    rw [← hsp] at hrs hws ⊢
    intro m0 hm0
    xgoto hk hm0
    xstep 4
    refine ConLecheX86.F2.Store.Given.wpS_wr (ea := s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 328#64) (w := .W32)
      (ConLecheX86.F2.Store.Given.wr_cell (B := s.regs.rbp.toBitVec + 328#64) (k := 4 * i) (v := BitVec.setWidth 32 s.regs.rbx.toBitVec)
        (by xent) hk1 (by first | lia | (simp only [List.length_set]; lia))) (fun wr328 => ?_)
    have aw328 : WrOK (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 328#64) 4 := hW2.within (by rw [hk1]; lia)
    xstep 3
    refine ConLecheX86.F2.Store.Given.wpS_wr (ea := s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 336#64) (w := .W32)
      (ConLecheX86.F2.Store.Given.wr_cell (B := s.regs.rbp.toBitVec + 328#64) (k := 4 * i + 2) (v := BitVec.setWidth 32 (s.regs.rax.toBitVec - s.regs.rbp.toBitVec))
        (by xent) hk2 (by first | lia | (simp only [List.length_set]; lia))) (fun wr336 => ?_)
    have aw336 : WrOK (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 336#64) 4 := hW2.within (by rw [hk2]; lia)
    xstep 3
    refine ConLecheX86.F2.Store.Given.wpS_wr (ea := s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 340#64) (w := .W32)
      (ConLecheX86.F2.Store.Given.wr_cell (B := s.regs.rbp.toBitVec + 328#64) (k := 4 * i + 3) (v := BitVec.setWidth 32 (s.regs.rdx.toBitVec - s.regs.rbp.toBitVec))
        (by xent) hk3 (by first | lia | (simp only [List.length_set]; lia))) (fun wr340 => ?_)
    have aw340 : WrOK (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 340#64) 4 := hW2.within (by rw [hk3]; lia)
    xrun hk
    rw [ha3, hcl]
    xend
    refine Proc.out_ret (c := goAt (d + 1)) _ (by lia) hE.top ?_ hG.df ⟨rfl, hG.rbp, hG.r14, hG.r15⟩ ⟨hS.lens, ?_⟩ ?_
    · show s.regs.rsp.toBitVec + 80#64 = _
      rw [b2, hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [hrun, keep_some hn]
      refine ⟨hF.congr rfl rfl, hG.r12, hG.r13, ?_⟩
      rw [hE.hd]; exact hS
    · refine Satisfies.mono hback ?_
      unfold BM FrM Tab putTab
      rw [← hsp, hbp]
      dsimp only
      xsep hm
  rename_i h0
  rw [ha3, hcl] at h0
  have htk : taken f.bits i = true := by
    unfold taken
    cases hb : (f.bits.getD (i / 64) 0#64).getLsbD (i % 64) with
    | true => rfl
    | false => rw [(bit_test _ (Nat.mod_lt _ (by decide))).mpr hb, beq_self_eq_true] at h0; cases h0
  have hj' : ∀ j, j < e + 1 → taken f.bits ((home x.h + j) % 2048) = true := by
    intro j hje
    rcases Nat.lt_or_ge j e with h | h
    · exact hj j h
    · obtain rfl : j = e := by lia
      rw [← hcx]; exact htk
  have he' := hT.free hj'
  clear h0 ha1 ha2 ha3 hcl
  xstep 3
  xcut (.probe f σ r n (e + 1))
  · refine ⟨hE, ⟨⟨hG.sp, hG.rbp, hG.r15, hG.r14, hG.df⟩, hG.rbx, hG.r12, hG.r13, hG.ble, hG.st, hG.ok, hG.new⟩, hr1, hr2, hF.congr rfl rfl, hn, he', ?_, hj', hrun⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32 &&& 2047#32)).toNat = (home x.h + (e + 1)) % 2048
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (2047#32).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_setWidth, hci, hcx,
      BitVec.toNat_ofNat]
    have := home_lt x.h
    lia
  · simp only [cutMem]; unfold BM FrM Tab; rw [hbp]; dsimp only; xsep hm
  · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; lia

end

end ConLecheX86.F2.Prove.Lvl.Nf
