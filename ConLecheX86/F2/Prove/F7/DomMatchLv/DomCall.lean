import ConLecheX86.F2.Prove.F7.DomMatchLv.DomArms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel any_of bin_b_of_z bin_b_of_nz bin_split32 fits_app)
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

/-- The stack below a call with three words pushed: what the call's frame needs. -/
theorem room32 {lo lim : BitVec 64} {r : BitVec 64} (hlim : lo.toNat + 64 ≤ lim.toNat) (hg : lim.toNat ≤ r.toNat) (hal : r.toNat % 16 = 8) (hsa : StackArea lo r) :
    lo.toNat + 32 ≤ r.toNat ∧ StackArea lo (r - 24#64 - 8#64) ∧ StackAt 0 (r - 24#64 - 8#64) ∧ r - 24#64 - 8 = r - 32#64 ∧ (r - 24#64).toNat % 16 = 0 ∧
      RdOK (r - 24#64) 32 ∧ WrOK (r - 24#64) 32 := by
  have hsN := r.isLt
  have hlo : lo.toNat + 32 ≤ r.toNat := by lia
  have hsa32 : StackArea lo (r - 24#64 - 8#64) := by
    rw [show r - 24#64 - 8#64 = r - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackArea.below hsa (by lia)
  have hst0 : StackAt 0 (r - 24#64 - 8#64) := StackArea.guard hsa32 (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  obtain ⟨hr24, hw24⟩ := StackArea.guard (slack := 24) hsa (by lia)
  exact ⟨hlo, hsa32, hst0, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia, hr24, hw24⟩

set_option maxHeartbeats 16000000 in
/-- The argument of an application, by a call. -/
theorem rd_call {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (hrec : (dmBelow n).Meets 0 (Kraken.Labels.label! "dom_match_lv")) (x : LvA) (R : SepProp) (ra : Int64)
    (t : MachineData) (f a f' a' : Nat) : (dcuts (n + 1) x R ra t).Region ((dmBelow (n + 1)).Outcome 0 x R ra t) (.call f a f' a') := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow (n + 1)).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hAt, ⟨hg, hlp⟩, ⟨hv, hvt⟩, hcx, h8⟩ := hpre
  have hAt0 := hAt
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, ⟨p10, p11, htop, hde, hdt, hd, hcs⟩, hn, hmod, hft⟩ := hAt
  obtain ⟨hf, ha, -, hdA, -, -⟩ := app_kids hok hv
  have hfta := (fits_app hok.wf hde hv hft).2
  obtain ⟨-, -, -, hdA', -, -⟩ := app_kids hok hvt
  have ha32 := (kid_facts2 hok hdA).2.2
  have ha32' := (kid_facts2 hok hdA').2.2
  have ec : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = a := by
    simp only [BitVec.toNat_setWidth, hcx]; clear hd; lia
  have e8 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat = a' := by
    simp only [BitVec.toNat_setWidth, h8]; clear hd; lia
  have hmdl : dmModel x s = (dmM x a s.regs.rdx.toBitVec.toNat a' && dmM x f s.regs.rdx.toBitVec.toNat f') := by
    simp only [dmModel, dmM]; rw [dl_app hlp hv hvt hf ha]
  obtain ⟨hlo, hsa32, hst0, e32, hal', hr24, hw24⟩ := room32 hlim hg hal hsa
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15, ← hsp, bin_split32 (T := s.regs.rsp.toBitVec) hlo]
  have E := fun (_ : Unit) => (⟨ec, e8, e32, hal', hlim, hg⟩ : _ ∧ _ ∧ s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 ∧ _ ∧ _ ∧ _)
  have H := fun (_ : Unit) => (⟨hn, ha, hlo, hd⟩ : s.regs.rdi.toBitVec.toNat < n + 1 ∧ a < s.regs.rdi.toBitVec.toNat ∧ x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat ∧ _)
  clear ec e8 e32 hal' hal hlo hlim hg hcx h8 ha32 ha32' hn ha hf hd
  xrun hk
  xcallHe hrec with x (frame := F)
  case hd => decide
  case hmem =>
    simp only [dmBelow, dmLvC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    try rw [memRegion_zero]
    rw [(E ()).2.2.1]
    xent
  case hal => exact (E ()).2.2.2.1
  case hdf => exact hdf
  case hargs =>
    simp only [dmBelow, dmLvC, goC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨⟨hok, (E ()).2.2.2.2.1, p10, p11, htop, by rw [(E ()).1]; exact hdA, by rw [(E ()).2.1]; exact hdA', (H ()).2.2.2, hcs⟩, hLs, by rw [(E ()).1]; exact hfta⟩,
      by rw [(E ()).1]; exact Nat.lt_of_lt_of_le (H ()).2.1 (Nat.le_of_lt_succ (H ()).1)⟩
  case hacc =>
    simp only [dmBelow, dmLvC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hrB, hrS, hrA, hsa32⟩, hLa⟩
  case hstk => exact hst0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (by rw [hO]; exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    obtain ⟨hres, hr10', hr11'⟩ := hres
    simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
    rw [(E ()).1, (E ()).2.1] at hres
    change s'.regs.rax.toBitVec.toNat = (dmM x a s.regs.rdx.toBitVec.toNat a').toNat at hres
    simp only [dmBelow, dmLvC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc]
    xrun hk
    ·
      have hbt := bin_b_of_nz hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
      xcut (.f f a f' a')
      · refine ⟨DAt.same hAt0 rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm) hr10' hr11' rfl rfl rfl, ⟨(E ()).2.2.2.2.2, hlp⟩, ⟨hv, hvt⟩, ?_⟩
        rw [hbt, Bool.true_and] at hmdl
        exact hmdl
      · refine dm_mem h14 h15 ?_
        simp only [DCells]
        rw [← hsp, bin_split32 (T := s.regs.rsp.toBitVec) (H ()).2.2.1]
        try simp only [(E ()).2.2.1] at hm
        xsep hm
      · show (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 7 < (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 8
        exact Nat.lt_succ_self _
    ·
      have hbf := bin_b_of_z hres ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
      xend
      rw [hO]
      refine dm_ret ?_ ?_ hsv Kept.intro (hr10'.trans h10) (hr11'.trans h11) ?_ (dm_mem_ret hsp h14 h15 ?_)
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · first | rfl | exact hdf
      · rw [hmod, hmdl, hbf]; dsimp only; rw [hres, hbf]; first | rfl | (simp only [Bool.false_and]; rfl)
      · simp only [DCells]
        rw [← hsp, bin_split32 (T := s.regs.rsp.toBitVec) (H ()).2.2.1]
        try simp only [(E ()).2.2.1] at hm
        xsep hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
