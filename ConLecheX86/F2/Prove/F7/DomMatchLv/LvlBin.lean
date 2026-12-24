import ConLecheX86.F2.Prove.F7.DomMatchLv.LvlLook

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC any_of sete_eq bin_b_of_z bin_b_of_nz bin_split32)
open ConLecheX86.F2.Prove.Lvl.Subst (lnode kid_lt kidHdr and512 tag8 tagNe8 rd32 rd32u eq32 look_found look_none)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

set_option maxHeartbeats 16000000 in
/-- Two parts: the first by a call, the second by a jump. -/
theorem rl_bin {k : Nat} (hk : XInfixAt codeL k) (n : Nat) (hrec : (lvlBelow n).Meets 0 (Kraken.Labels.label! "lvl_match")) (x : LvA) (R : SepProp) (ra : Int64)
    (t : MachineData) (a b a' b' : Nat) : (lcuts (n + 1) x R ra t).Region ((lvlBelow (n + 1)).Outcome 0 x R ra t) (.bin a b a' b') := by
  obtain ⟨O, hO⟩ : ∃ O, O = (lvlBelow (n + 1)).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hAt, hg, hlp, hor⟩ := hpre
  have hAt0 := hAt
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hlim, hLs, hdu, hdv⟩, hn⟩, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, hmod, hrdx, hr9, hr10, hr11⟩ := hAt
  obtain ⟨hau, hdA, hbu, hdB, hda', hdb', hwu, hwv, hlu, hlv, hmdl⟩ : a < s.regs.rdi.toBitVec.toNat ∧ (x.st.decodeL a).isSome ∧ b < s.regs.rdi.toBitVec.toNat ∧
      (x.st.decodeL b).isSome ∧ (x.st.decodeL a').isSome ∧ (x.st.decodeL b').isSome ∧ u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = pack a b ∧
      u64At x.img.us (s.regs.rsi.toBitVec.toNat + 2) = pack a' b' ∧ s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length ∧ s.regs.rsi.toBitVec.toNat + 6 ≤ x.img.us.length ∧
      lvlModel x s = (lvlMatch x.st x.L.ksL x.L.vsL a a' && lvlMatch x.st x.L.ksL x.L.vsL b b') := by
    obtain ⟨c, hc, hkc⟩ := lv_view hok.wf hdu
    obtain ⟨c', hc', hkc'⟩ := lv_view hok.wf hdv
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl := Option.some.inj (h1.symm.trans hc)
      obtain rfl := Option.some.inj (h2.symm.trans hc')
      exact ⟨hkc.1.1, hkc.1.2, hkc.2.1, hkc.2.2, hkc'.1.2, hkc'.2.2, (hdr_facts hok h1).2.2.2.2, (hdr_facts hok h2).2.2.2.2, (hdr_facts hok h1).1, (hdr_facts hok h2).1,
        lm_max hlp h1 h2 hkc.1.1 hkc.2.1⟩
    · obtain rfl := Option.some.inj (h1.symm.trans hc)
      obtain rfl := Option.some.inj (h2.symm.trans hc')
      exact ⟨hkc.1.1, hkc.1.2, hkc.2.1, hkc.2.2, hkc'.1.2, hkc'.2.2, (hdr_facts hok h1).2.2.2.2, (hdr_facts hok h2).2.2.2.2, (hdr_facts hok h1).1, (hdr_facts hok h2).1,
        lm_imax hlp h1 h2 hkc.1.1 hkc.2.1⟩
  have hua := u64At_pack hwu (lv32 hok hdA) (lv32 hok hdB)
  have hva := u64At_pack hwv (lv32 hok hda') (lv32 hok hdb')
  have ea := unit_val hua.1 (lv32 hok hdA)
  have eb := unit_val hua.2 (lv32 hok hdB)
  have ea' := unit_val hva.1 (lv32 hok hda')
  have eb' := unit_val hva.2 (lv32 hok hdb')
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hlo : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsN := s.regs.rsp.toBitVec.isLt
  have hsa32 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackArea.below hsa (by lia)
  have hst0 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64) := StackArea.guard hsa32 (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  obtain ⟨hr24, hw24⟩ := StackArea.guard (slack := 24) hsa (by lia)
  have e32 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [LMem, lvlBelow, lvlC, GoCells, MachineData.noMem]
  rw [← h14, ← h15, ← hsp, bin_split32 (T := s.regs.rsp.toBitVec) (by lia)]
  have H := fun (_ : Unit) => (⟨hlim, hg, hn, hau, hbu, hal, hlo, hsN⟩ : x.lo.toNat + 64 ≤ x.lim.toNat ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
    s.regs.rdi.toBitVec.toNat < n + 1 ∧ a < s.regs.rdi.toBitVec.toNat ∧ b < s.regs.rdi.toBitVec.toNat ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rsp.toBitVec.toNat < 2 ^ 64)
  have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have Hsa := fun (_ : Unit) => (⟨hsa, hstk, hsa32, hst0⟩ : StackArea x.lo s.regs.rsp.toBitVec ∧ StackAt 0 s.regs.rsp.toBitVec ∧
    StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) ∧ StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64))
  have E := fun (_ : Unit) => (⟨ea, ea', eb, eb', e32, hal'⟩ : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = a ∧
    (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat = a' ∧ (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = b ∧
    (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 3) 0#32)).toNat = b' ∧ s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 ∧
    (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0)
  have h32u : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := lv32 hok hdu
  have h32v : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := lv32 hok hdv
  have hr15 : s.regs.r15.toBitVec.toNat < 2 ^ 64 := s.regs.r15.toBitVec.isLt
  have hl1 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by lia
  have hl2 : s.regs.rsi.toBitVec.toNat + 2 < x.img.us.length := by lia
  have hl3 : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
  have hl4 : s.regs.rsi.toBitVec.toNat + 3 < x.img.us.length := by lia
  clear hwu hwv hua hva hor hlim hg hn hau hbu hal hlo hsN hsa hstk hsa32 hst0 ea ea' eb eb' e32 hal' hlu hlv
  xrun hk
  xcallHe hrec with x (frame := F)
  case hd => decide
  case hmem =>
    simp only [lvlBelow, lvlC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    try rw [memRegion_zero]
    rw [(E ()).2.2.2.2.1]
    xent
  case hal => exact (E ()).2.2.2.2.2
  case hdf => exact hdf
  case hargs =>
    simp only [lvlBelow, lvlC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, (H ()).1, hLs, by rw [(E ()).1]; exact hdA, by rw [(E ()).2.1]; exact hda'⟩, by rw [(E ()).1]; exact Nat.lt_of_lt_of_le (H ()).2.2.2.1 (Nat.le_of_lt_succ (H ()).2.2.1)⟩
  case hacc =>
    simp only [lvlBelow, lvlC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hrB, hrS, hrA, (Hsa ()).2.2.1⟩, hLa⟩
  case hstk => exact (Hsa ()).2.2.2
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (by rw [hO]; exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    obtain ⟨hres, hrdx', hr9', hr10', hr11'⟩ := hres
    simp only [lvlBelow, lvlC, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
    rw [(E ()).1, (E ()).2.1] at hres
    simp only [lvlBelow, lvlC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc]
    xrun hk stops ["lvl_match__top"]
    ·
      have hbt := bin_b_of_nz hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
      xcut .top
      · refine ⟨LAt.tail hAt0 rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm) hrdx' hr9' hr10' hr11' (by dsimp only; rw [(E ()).2.2.1]; exact hdB)
          (by dsimp only; rw [(E ()).2.2.2.1]; exact hdb') (by dsimp only; rw [(E ()).2.2.1]; exact Nat.lt_trans (H ()).2.2.2.2.1 (H ()).2.2.1) ?_, (H ()).2.1⟩
        rw [hmdl, hbt, Bool.true_and]
        simp only [lvlModel]; rw [(E ()).2.2.1, (E ()).2.2.2.1]
      · simp only [LMem, lvlBelow, lvlC, GoCells, MachineData.noMem]
        try rw [memRegion_zero]
        rw [← hsp, ← h14, ← h15, bin_split32 (T := s.regs.rsp.toBitVec) (by have := (H ()).2.2.2.2.2.2.1; lia)]
        try simp only [(E ()).2.2.2.2.1] at hm
        xsep hm
      · show ((BitVec.setWidth 64 _).toNat + 2) * 2 ^ 64 < (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 64 - 1
        rw [(E ()).2.2.1]
        have h1 : (b + 2) * 2 ^ 64 + 2 ^ 64 ≤ (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 64 := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (H ()).2.2.2.2.1 2)
        have h2 : (1 : Nat) < 2 ^ 64 := by decide
        exact Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) h1)
    ·
      have hbf := bin_b_of_z hres ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
      xend
      rw [hO]
      refine lvl_ret ?_ ?_ ?_ Kept.intro ?_ ?_ ?_ ?_ ?_ ?_
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · first | rfl | exact hdf
      · exact hsv
      · exact hrdx'.trans hrdx
      · exact hr9'.trans hr9
      · exact hr10'.trans hr10
      · exact hr11'.trans hr11
      · rw [hmod, hmdl, hbf]; first | rfl | (simp only [Bool.false_and]; rfl)
      · simp only [GoCells]
        rw [← hsp, ← h14, ← h15, bin_split32 (T := s.regs.rsp.toBitVec) (by have := (H ()).2.2.2.2.2.2.1; lia)]
        try simp only [(E ()).2.2.2.2.1] at hm
        xsep hm

/-- **`lvl_match` meets its contract** for handles below any bound. -/
theorem lvl_below {k : Nat} (hk : XInfixAt codeL k) : ∀ n, (lvlBelow n).Meets 0 (Kraken.Labels.label! "lvl_match")
  | 0 => by intro x R ra t hcall hargs hacc hstk; exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := lvl_below hk n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (lcuts (n + 1) x R ra t).runs_label
      (fun | .go => rl_go hk (n + 1) x R ra t | .top => rl_top hk n hrec x R ra t | .param nm => rl_param hk (n + 1) x R ra t nm
           | .look nm i => rl_look hk (n + 1) x R ra t nm i | .bin a b a' b' => rl_bin hk n hrec x R ra t a b a' b') .go rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, Kept.intro, hal, hargs, hacc, hstk, rfl, rfl, rfl, rfl, rfl⟩ hmem

/-- **`lvl_match` meets its contract.** -/
theorem lvl_meets {k : Nat} (hk : XInfixAt codeL k) : lvlC.Meets 0 (Kraken.Labels.label! "lvl_match") := by
  intro x R ra t hcall hargs hacc hstk
  exact lvl_below hk (t.regs.rdi.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.F7.DomMatchLv
