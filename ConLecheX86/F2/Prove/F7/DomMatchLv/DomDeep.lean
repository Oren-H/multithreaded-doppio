import ConLecheX86.F2.Prove.F7.DomMatchLv.DomCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel any_of bin_b_of_z bin_b_of_nz bin_split32)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

omit [XHost] in
/-- The unit under an address of the arena: its place, its value. -/
theorem unit_at {us : List (BitVec 32)} {r B : BitVec 64} {j v : Nat} (h : r = B + BitVec.ofNat 64 (4 * j)) (hj : 4 * j < 2 ^ 64) (hv : (us.getD j 0#32).toNat = v) :
    (r - B).toNat = 4 * j ∧ us.getD ((r - B).toNat / 4) 0#32 = BitVec.ofNat 32 v := by
  have h1 : (r - B).toNat = 4 * j := by
    rw [h, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hj
  refine ⟨h1, ?_⟩
  rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 4), ← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The loop's facts at a state with the same frame, addresses and count. -/
theorem LoopAt.same {x : LvA} {t s s' : MachineData} {A B : List Handle} (h : LoopAt x t s A B) (hF : DFr x t s') (hrsp : s'.regs.rsp = s.regs.rsp)
    (h9 : s'.regs.r9 = s.regs.r9) (hdi : s'.regs.rdi = s.regs.rdi) (hsi : s'.regs.rsi = s.regs.rsi) (h15 : s'.regs.r15 = s.regs.r15) : LoopAt x t s' A B := by
  obtain ⟨-, h1, h2, h3, h4, la, lb, h5, h6, h7, h8⟩ := h
  exact ⟨hF, by rw [hrsp]; exact h1, h2, h3, by rw [h9]; exact h4, la, lb, by rw [hdi, h15]; exact h5, by rw [hsi, h15]; exact h6, h7, h8⟩

set_option maxHeartbeats 16000000 in
/-- Two levels of a constant: which way. -/
theorem rd_lvl {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) (u v : Nat) (A B : List Handle) :
    (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) (.lvl u v A B) := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hLp, hmod⟩ := hpre
  have hLp0 := hLp
  obtain ⟨hFr, hg, hlen, hl33, h9, la, lb, hdi, hsi, hA, hB⟩ := hLp
  have hFr0 := hFr
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩ := hFr
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hla, hua, hdu⟩ := hA.head
  obtain ⟨hlb, hvb, hdv⟩ := hB.head
  have h64 := hok.wf2.cap_le
  have h65 := hok.wf2.top_le
  have h66 := hok.arena.len
  have hu32 := lv32 hok hdu
  have hv32 := lv32 hok hdv
  obtain ⟨hoa, hga⟩ := unit_at hdi (by omega) hua
  obtain ⟨hob, hgb⟩ := unit_at hsi (by omega) hvb
  have hlaL : (s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat / 4 < x.img.us.length := by rw [hoa]; omega
  have hlbL : (s.regs.rsi.toBitVec - s.regs.r15.toBitVec).toNat / 4 < x.img.us.length := by rw [hob]; omega
  have hra4 : RdOK s.regs.rdi.toBitVec 4 := hrB.within (by rw [hoa]; omega)
  have hrb4 : RdOK s.regs.rsi.toBitVec 4 := hrB.within (by rw [hob]; omega)
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15]
  have F := fun (_ : Unit) => (⟨hga, hgb⟩ : _ ∧ _)
  clear hdi hsi hga hgb
  xstep 3
  rw [(F ()).1, (F ()).2]
  clear hra4 hrb4 hoa hob hlaL hlbL F
  obtain ⟨U, hU⟩ : ∃ U : BitVec 64, BitVec.setWidth 64 (BitVec.ofNat 32 u) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : BitVec 64, BitVec.setWidth 64 (BitVec.ofNat 32 v) = V := ⟨_, rfl⟩
  have hUn : U.toNat = u := by rw [← hU, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hVn : V.toNat = v := by rw [← hV, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [hU, hV]
  obtain ⟨a, hva, hka⟩ := lv_view hok.wf hdu
  rw [← hUn] at hva
  obtain ⟨hlu, h32u, htu, -, hfu⟩ := hdr_facts hok hva
  have hju : U.toNat < x.img.us.length := by omega
  xrun hk stops ["dom_match_lv__deep", "dom_match_lv__look"]
  ·
    xcut (.deep u v A B)
    · exact ⟨hLp0.same (hFr0.same rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm) rfl rfl) rfl rfl rfl rfl rfl, hmod, hUn, hVn⟩
    · refine dm_mem h14 h15 ?_
      simp only [DCells]
      xsep hm
    · show (A.length + 1) * 2 ^ 40 - 1 < (A.length + 1) * 2 ^ 40
      omega
  ·
    have h20 := ‹BitVec.setWidth 8 (x.img.us.getD U.toNat 0#32) = 20#8›
    have ha20 : tagOf (.l a) = 20 := by
      rw [htu] at h20; cases a <;> simp only [tagOf] at h20 ⊢ <;> first | rfl | exact absurd h20 (by decide)
    obtain ⟨nm, rfl⟩ : ∃ nm, a = .param nm := by cases a <;> simp [tagOf] at ha20 <;> exact ⟨_, rfl⟩
    rw [hUn] at hva hfu
    have hnm : nm < 2 ^ 32 := Nat.lt_trans (show nm < u from hka) hu32
    have hnv := unit_val (u64At_pack (hfu : u64At _ _ = pack nm 0) hnm (by decide)).1 hnm
    have hlp : x.st.hasLP u = true := by
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hdu
      obtain ⟨N, rfl⟩ : ∃ N, T = .param N := by
        rw [Store.decodeL.eq_def, hva] at hT; simp only at hT
        obtain ⟨N, -, rfl⟩ := Option.map_eq_some_iff.1 hT; exact ⟨N, rfl⟩
      rw [hasLP_specL hok.wf hT]; rfl
    obtain ⟨m0, hm1, hkl, -⟩ := hLs
    xcut (.look u v nm 0 A B)
    · refine ⟨hLp0.same (hFr0.same rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm) rfl rfl) rfl rfl rfl rfl rfl, hmod, hlp, hva, hnm, hVn, ?_, trivial,
        by rw [hkl]; exact hm1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      show (BitVec.setWidth 64 (x.img.us.getD (U.toNat + 2) 0#32)).toNat = nm
      rw [hUn]; exact hnv
    · refine dm_mem h14 h15 ?_
      simp only [DCells]
      xsep hm
    · show (A.length + 1) * 2 ^ 40 - 1 - 0 < (A.length + 1) * 2 ^ 40
      omega

set_option maxHeartbeats 16000000 in
/-- Two levels of a constant, compared by `lvl_match`. -/
theorem rd_deep {k : Nat} (hk : XInfixAt codeM k) (hlv : lvlC.Meets 0 (Kraken.Labels.label! "lvl_match")) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64)
    (t : MachineData) (u v : Nat) (A B : List Handle) : (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) (.deep u v A B) := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hLp, hmod, hax, hcx⟩ := hpre
  have hLp0 := hLp
  obtain ⟨hFr, hg, -, -, -, la, lb, -, -, hA, hB⟩ := hLp
  have hFr0 := hFr
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩ := hFr
  obtain ⟨-, -, hdu⟩ := hA.head
  obtain ⟨-, -, hdv⟩ := hB.head
  have hu32 := lv32 hok hdu
  have hv32 := lv32 hok hdv
  have ec : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = u := by simp only [BitVec.toNat_setWidth, hax]; omega
  have e8 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = v := by simp only [BitVec.toNat_setWidth, hcx]; omega
  have hmdl : lvlsMatch x.st x.L.ksL x.L.vsL (u :: A) (v :: B) = (lvlMatch x.st x.L.ksL x.L.vsL u v && lvlsMatch x.st x.L.ksL x.L.vsL A B) := rfl
  obtain ⟨hlo, hsa32, hst0, e32, hal', hr24, hw24⟩ := room32 hlim hg hal hsa
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15, ← hsp, bin_split32 (T := s.regs.rsp.toBitVec) hlo]
  have E := fun (_ : Unit) => (⟨ec, e8, e32, hal', hlim, hlo⟩ : _ ∧ _ ∧ s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 ∧ _ ∧ _ ∧ _)
  clear ec e8 e32 hal' hal hlo hlim hg hax hcx hu32 hv32
  xrun hk
  xcallHe hlv with x (frame := F)
  case hd => decide
  case hmem =>
    simp only [lvlC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    try rw [memRegion_zero]
    rw [(E ()).2.2.1]
    xent
  case hal => exact (E ()).2.2.2.1
  case hdf => exact hdf
  case hargs =>
    simp only [lvlC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hok, (E ()).2.2.2.2.1, hLs, by rw [(E ()).1]; exact hdu, by rw [(E ()).2.1]; exact hdv⟩
  case hacc =>
    simp only [lvlC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hrB, hrS, hrA, hsa32⟩, hLa⟩
  case hstk => exact hst0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (by rw [hO]; exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    obtain ⟨hres, -, -, hr10', hr11'⟩ := hres
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hres
    rw [(E ()).1, (E ()).2.1] at hres
    simp only [lvlC, GoCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc]
    xrun hk
    ·
      have hbt := bin_b_of_nz hres ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
      xcut (.next u v A B)
      · refine ⟨hLp0.same (hFr0.same rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf.symm) hr10' hr11') rfl rfl rfl rfl rfl, ?_⟩
        rw [hmod, hmdl, hbt, Bool.true_and]
      · refine dm_mem h14 h15 ?_
        simp only [DCells]
        rw [← hsp, bin_split32 (T := s.regs.rsp.toBitVec) (E ()).2.2.2.2.2]
        try simp only [(E ()).2.2.1] at hm
        xsep hm
      · show A.length * 2 ^ 40 + 1 < (A.length + 1) * 2 ^ 40 - 1
        omega
    ·
      have hbf := bin_b_of_z hres ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
      xend
      rw [hO]
      refine dm_ret ?_ ?_ hsv Kept.intro (hr10'.trans h10) (hr11'.trans h11) ?_ (dm_mem_ret hsp h14 h15 ?_)
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · first | rfl | exact hdf
      · rw [hmod, hmdl, hbf]; dsimp only; rw [hres, hbf]; first | rfl | (simp only [Bool.false_and]; rfl)
      · simp only [DCells]
        rw [← hsp, bin_split32 (T := s.regs.rsp.toBitVec) (E ()).2.2.2.2.2]
        try simp only [(E ()).2.2.1] at hm
        xsep hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
