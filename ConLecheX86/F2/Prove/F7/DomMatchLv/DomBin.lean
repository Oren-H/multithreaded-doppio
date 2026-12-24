import ConLecheX86.F2.Prove.F7.DomMatchLv.DomCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel any_of bin_b_of_z bin_b_of_nz bin_split32 fits_bin)
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

omit [XHost] in
/-- The parts of a binder on both sides, and the model's step. -/
theorem bin_facts {x : LvA} {s : MachineData} (hok : StoreImgOK2 x.st x.img) (hlp : x.st.hasLP s.regs.rdi.toBitVec.toNat = true) {ty b ty' b' : Nat}
    (hor : Views x s (.lam ty b) (.lam ty' b') ∨ Views x s (.forallE ty b) (.forallE ty' b')) :
    ty < s.regs.rdi.toBitVec.toNat ∧ b < s.regs.rdi.toBitVec.toNat ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE b).isSome ∧ (x.st.decodeE ty').isSome ∧
      (x.st.decodeE b').isSome ∧ (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = ty ∧
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat = ty' ∧
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b ∧
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat = b' ∧ s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length ∧
      s.regs.rsi.toBitVec.toNat + 2 < x.img.us.length ∧
      dmModel x s = (dmM x ty s.regs.rdx.toBitVec.toNat ty' && (decide (s.regs.rdx.toBitVec.toNat + 1 < satLbr) && dmM x b (s.regs.rdx.toBitVec.toNat + 1) b')) := by
  obtain ⟨v, v', hv, hvt, h⟩ : ∃ v v', x.st.viewE? s.regs.rdi.toBitVec.toNat = some v ∧ x.st.viewE? s.regs.rsi.toBitVec.toNat = some v' ∧
      (v = .lam ty b ∧ v' = .lam ty' b' ∨ v = .forallE ty b ∧ v' = .forallE ty' b') := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, h1, h2, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h1, h2, .inr ⟨rfl, rfl⟩⟩
  have k1 := kids_of_decodeE (decodeE_isSome_of_view hok.wf hv) hv
  have k2 := kids_of_decodeE (decodeE_isSome_of_view hok.wf hvt) hvt
  have f1 := hdrE hok hv
  have f2 := hdrE hok hvt
  have k1' : ty < s.regs.rdi.toBitVec.toNat ∧ b < s.regs.rdi.toBitVec.toNat ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE b).isSome := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact k1
  have k2' : ty' < s.regs.rsi.toBitVec.toNat ∧ b' < s.regs.rsi.toBitVec.toNat ∧ (x.st.decodeE ty').isSome ∧ (x.st.decodeE b').isSome := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact k2
  have g1 : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty ∧ x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact f1.2.2.2.2
  have g2 : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty' ∧ x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b' := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact f2.2.2.2.2
  have hm : dmModel x s = (dmM x ty s.regs.rdx.toBitVec.toNat ty' && (decide (s.regs.rdx.toBitVec.toNat + 1 < satLbr) && dmM x b (s.regs.rdx.toBitVec.toNat + 1) b')) := by
    simp only [dmModel, dmM]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [dl_lam hlp hv hvt k1'.1 k1'.2.1, Bool.and_assoc]
    · rw [dl_pi hlp hv hvt k1'.1 k1'.2.1, Bool.and_assoc]
  exact ⟨k1'.1, k1'.2.1, k1'.2.2.1, k1'.2.2.2, k2'.2.2.1, k2'.2.2.2, unit_val g1.1 (kid_facts2 hok k1'.2.2.1).2.2, unit_val g2.1 (kid_facts2 hok k2'.2.2.1).2.2,
    unit_val g1.2 (kid_facts2 hok k1'.2.2.2).2.2, unit_val g2.2 (kid_facts2 hok k2'.2.2.2).2.2, f1.1, f2.1, hm⟩

set_option maxHeartbeats 16000000 in
/-- A binder. -/
theorem rd_bin {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (hrec : (dmBelow n).Meets 0 (Kraken.Labels.label! "dom_match_lv")) (x : LvA) (R : SepProp) (ra : Int64)
    (t : MachineData) (ty b ty' b' : Nat) : (dcuts (n + 1) x R ra t).Region ((dmBelow (n + 1)).Outcome 0 x R ra t) (.bin ty b ty' b') := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow (n + 1)).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hAt, ⟨hg, hlp⟩, hor⟩ := hpre
  have hAt0 := hAt
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, ⟨p10, p11, htop, hde, hdt, hd, hcs⟩, hn, hmod, hft⟩ := hAt
  obtain ⟨hty, hb, hdty, hdb, hdty', hdb', e1, e1', e2, e2', hj2, hj2', hmdl⟩ := bin_facts hok hlp hor
  have hftk := fits_bin hok.wf hde (hor.imp (·.1) (·.1)) hft
  have hj1 : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := Nat.lt_of_succ_lt hj2
  have hj1' : s.regs.rsi.toBitVec.toNat + 1 < x.img.us.length := Nat.lt_of_succ_lt hj2'
  obtain ⟨hlo, hsa32, hst0, e32, hal', hr24, hw24⟩ := room32 hlim hg hal hsa
  have hdx : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
    have : s.regs.rdx.toBitVec.toNat < 65535 := by simpa [satLbr] using hd
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; clear hd; omega
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15, ← hsp, bin_split32 (T := s.regs.rsp.toBitVec) hlo]
  have E := fun (_ : Unit) => (⟨⟨e1, e1', e2, e2'⟩, e32, hal', hlim, hg⟩ : (_ ∧ _ ∧ _ ∧ _) ∧ s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 ∧ _ ∧ _ ∧ _)
  have H := fun (_ : Unit) => (⟨hn, hty, hlo, hd, hb, hdx⟩ : s.regs.rdi.toBitVec.toNat < n + 1 ∧ ty < s.regs.rdi.toBitVec.toNat ∧
    x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat ∧ _ ∧ b < s.regs.rdi.toBitVec.toNat ∧ _)
  clear e1 e1' e2 e2' e32 hal' hal hlo hlim hg hn hty hb hd hdx hor
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  xrun hk
  xcallHe hrec with x (frame := F)
  case hd => decide
  case hmem =>
    simp only [dmBelow, dmLvC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    try rw [memRegion_zero]
    rw [(E ()).2.1]
    xent
  case hal => exact (E ()).2.2.1
  case hdf => exact hdf
  case hargs =>
    simp only [dmBelow, dmLvC, goC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨⟨hok, (E ()).2.2.2.1, p10, p11, htop, by rw [(E ()).1.1]; exact hdty, by rw [(E ()).1.2.1]; exact hdty', (H ()).2.2.2.1, hcs⟩, hLs, by rw [(E ()).1.1]; exact hftk.1⟩,
      by rw [(E ()).1.1]; exact Nat.lt_of_lt_of_le (H ()).2.1 (Nat.le_of_lt_succ (H ()).1)⟩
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
    rw [(E ()).1.1, (E ()).1.2.1] at hres
    change s'.regs.rax.toBitVec.toNat = (dmM x ty s.regs.rdx.toBitVec.toNat ty').toNat at hres
    simp only [dmBelow, dmLvC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc]
    xrun hk
    ·
      have hbt := bin_b_of_nz hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
      have hlt : s.regs.rdx.toBitVec.toNat + 1 < satLbr := by
        have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = true›
        simp only [BitVec.ult, decide_eq_true_eq, (H ()).2.2.2.2.2] at h
        simpa [satLbr] using h
      xcut .top
      · refine ⟨DAt.tail hAt0 rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm) hr10' hr11' (by dsimp only; rw [(E ()).1.2.2.1]; exact hdb)
          (by dsimp only; rw [(E ()).1.2.2.2]; exact hdb') (by dsimp only; rw [(H ()).2.2.2.2.2]; exact hlt)
          (by dsimp only; rw [(E ()).1.2.2.1]; exact Nat.lt_trans (H ()).2.2.2.2.1 (H ()).1) ?_
          (by dsimp only; rw [(E ()).1.2.2.1, (H ()).2.2.2.2.2]; exact hftk.2), (E ()).2.2.2.2⟩
        rw [hmdl, hbt, Bool.true_and, decide_eq_true hlt, Bool.true_and]
        simp only [dmModel]; rw [(E ()).1.2.2.1, (E ()).1.2.2.2, (H ()).2.2.2.2.2]
      · refine dm_mem h14 h15 ?_
        simp only [DCells]
        rw [← hsp, bin_split32 (T := s.regs.rsp.toBitVec) (H ()).2.2.1]
        try simp only [(E ()).2.1] at hm
        xsep hm
      · show ((BitVec.setWidth 64 _).toNat + 2) * 2 ^ 80 < (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 9
        rw [(E ()).1.2.2.1]
        have h1 : (b + 2) * 2 ^ 80 ≤ (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 := Nat.mul_le_mul_right _ (Nat.succ_le_succ (H ()).2.2.2.2.1)
        exact Nat.lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right (by decide))
    ·
      have hbf := bin_b_of_z hres ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
      xend
      rw [hO]
      refine dm_ret ?_ ?_ hsv Kept.intro (hr10'.trans h10) (hr11'.trans h11) ?_ (dm_mem_ret hsp h14 h15 ?_)
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · first | rfl | exact hdf
      · rw [hmod, hmdl, hbf, Bool.false_and]; rfl
      · simp only [DCells]
        rw [← hsp, bin_split32 (T := s.regs.rsp.toBitVec) (H ()).2.2.1]
        try simp only [(E ()).2.1] at hm
        xsep hm
    ·
      have hbt := bin_b_of_nz hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
      have hge : ¬ s.regs.rdx.toBitVec.toNat + 1 < satLbr := by
        have h := ‹(s.regs.rdx.toBitVec + 1#64).ult 65535#64 = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, (H ()).2.2.2.2.2] at h
        simpa [satLbr] using h
      xend
      rw [hO]
      refine dm_ret ?_ ?_ hsv Kept.intro (hr10'.trans h10) (hr11'.trans h11) ?_ (dm_mem_ret hsp h14 h15 ?_)
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · first | rfl | exact hdf
      · rw [hmod, hmdl, decide_eq_false hge, Bool.false_and, Bool.and_false]; rfl
      · simp only [DCells]
        rw [← hsp, bin_split32 (T := s.regs.rsp.toBitVec) (H ()).2.2.1]
        try simp only [(E ()).2.1] at hm
        xsep hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
