import ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

namespace ConLecheX86.Hand.Prove.F1.PsLinesInlineLeaf
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
open ConLecheX86.Prove.F1.PsLines (off Win win_cmp bytesU_drop)
open ConLecheX86.Prove.F1.PsNat (dist parse_pos parse_negzero val_lt val_succ digits_le_lf isD_of_ult
  not_isD_of_ult digit_val step_val not_isDigit_of)
open ConLecheX86.Prove.F1.PfNat (low8_eq_minus_iff)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem)

variable {V : Tables2} {W : RestView} [XHost]

/-! ## Copy 1: the argument (field `a1 x j`) -/

theorem r_z1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hend : EndH R t T) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .z1 := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hz, n, hn, h1, hd, hnd, hc⟩ := hpre
  have hdf : s.df = false := hB.1.2.2.2.2.1
  xrun hk
  ·
    xend
    exact hend _ _ (giveUpAt_of hB.1 (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩) (loopMem_any hm)
  ·
    rename_i h15 _
    have hn1 : n = 1 := by
      have h := congrArg BitVec.toNat h15
      rw [hc] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    subst hn1
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 1) (Nat.le_refl 1) (by omega) hd hnd (Or.inr rfl)
    have hv : val (a1 x j).L 1 = 0 := by
      have h := val_succ (L := (a1 x j).L) (n := 0) (by omega)
      simp only [Nat.zero_add] at h
      rw [h, hz]
      simp [val, ConLeche.Json.digitsValue]
    rw [hv] at hparse
    xcut .r1
    · refine ⟨hB,
        Or.inl ⟨1, 0, ?_, rfl, by decide, by omega, hnolf, hparse⟩⟩
      show s.regs.rdi.toBitVec + 1#64 = (a1 x j).p + BitVec.ofNat 64 1
      rw [hdi]
    · exact hm
    all_goals omega

theorem r_d1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hend : EndH R t T) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .d1 := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hnd⟩ := hpre
  have hdf : s.df = false := hB.1.2.2.2.2.1
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have r2 := rd_fld (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (a := x.base) (L := x.L) (A := a1 x j)
    (O := off x.ls j + 14) rfl rfl 2 .W8 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega)
    (addr := s.regs.rdi.toBitVec + 2#64) (by rw [hdi])
  have hrd2 : X86WP.RdOK (s.regs.rdi.toBitVec + 2#64) 1 := X86WP.RdOK.within hrA (by
    rw [hdi, show (2#64) = BitVec.ofNat 64 2 from rfl, off_toNat (by omega)]; omega)
  xrun hk
  ·
    xend
    exact hend _ _ (giveUpAt_of hB.1 (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩) (loopMem_any hm)
  ·
    xend
    exact hend _ _ (giveUpAt_of hB.1 (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩) (loopMem_any hm)
  ·
    rename_i _ h29 hnd2 _
    obtain ⟨hm0, hz1⟩ := (low16_eq_iff h8).1 (by rw [← hax]; exact h29)
    have hnd' : ¬ IsD ((a1 x j).L[2]'(by omega)) := not_isD_of_ult (by omega) hnd2
    obtain ⟨hnolf, hparse⟩ := parse_negzero (by omega) hm0 hz1 hnd'
    xcut .r1
    · refine ⟨hB,
        Or.inl ⟨2, 0, ?_, rfl, by decide, by omega, hnolf, hparse⟩⟩
      show s.regs.rdi.toBitVec + 2#64 = (a1 x j).p + BitVec.ofNat 64 2
      rw [hdi]
    · exact hm
    all_goals omega
  ·
    rename_i hal _
    have hmin : (a1 x j).L[0]'(by omega) ≠ 0x2D#8 := by
      intro hc
      have h := (low8_eq_minus_iff h8).2 hc
      rw [hax, h] at hal
      exact absurd hal (by decide)
    xcut .r1
    · exact ⟨hB,
        Or.inr ⟨rfl, rfl, (a1 x j).L[0]'(by omega), List.getElem?_eq_getElem (by omega), not_isDigit_of hnd, hmin⟩⟩
    · exact hm
    all_goals omega

theorem r_l1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hend : EndH R t T) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .l1 := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, h8, hax, hd⟩ := hpre
  have hdf : s.df = false := hB.1.2.2.2.2.1
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have he8 : 8 ≤ e := digits_le_lf he h8 hd
  have hel : e < (a1 x j).L.length := by
    rcases Nat.lt_or_ge e (a1 x j).L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
  have hAl : (a1 x j).L.length = x.L.length - (off x.ls j + 14) := List.length_drop ..
  have r8 := rd_fld (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (a := x.base) (L := x.L) (A := a1 x j)
    (O := off x.ls j + 14) rfl rfl 8 .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega)
    (addr := s.regs.rdi.toBitVec + 8#64) (by rw [hdi])
  have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 4 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have r8b := rd_fld (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (a := x.base) (L := x.L) (A := a1 x j)
    (O := off x.ls j + 14) rfl rfl 8 .W8 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega)
    (addr := s.regs.rdi.toBitVec + 8#64) (by rw [hdi])
  have hrd8b : X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) 1 := X86WP.RdOK.within hrA (by
    rw [hdi, show (8#64) = BitVec.ofNat 64 8 from rfl, off_toNat (by omega)]; omega)
  have hbig : Swar.fold s.regs.rax.toBitVec = BitVec.ofNat 64 (val (a1 x j).L 8) := by
    rw [hax]; exact fold_eight h8 hd
  xrun hk
  ·
    xend
    exact hend _ _ (giveUpAt_of hB.1 (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩) (loopMem_any hm)
  ·
    rename_i hz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc
    have h0 : (a1 x j).L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    rw [← Swar.fold.eq_1, hbig]
    have wS : Win (bytesU (a1 x j).L) 8 (kApp1.take 4) :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hc (by decide)
    have hnd8 : ¬ IsD ((a1 x j).L[8]'(by omega)) := nd_win (by omega) wS (by decide) (by decide)
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 8) (by omega) (by omega) hd hnd8 (Or.inl h0)
    have hlt : val (a1 x j).L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    have wF : Win (bytesU x.L) (off x.ls j + 14 + 8) (kApp1.take 4) := by
      have e1 := wS
      unfold Win at e1 ⊢
      rw [show (a1 x j).L = x.L.drop (off x.ls j + 14) from rfl, bytesU_drop, List.drop_drop] at e1
      exact e1
    xcut (.s1 8 (val (a1 x j).L 8))
    · refine ⟨hB, ?_, rfl, ⟨hlt, by omega, hnolf, hparse⟩, wF⟩
      show s.regs.rdi.toBitVec + 8#64 = (a1 x j).p + BitVec.ofNat 64 8
      rw [hdi]
    · exact hm
  ·
    rename_i hz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnd
    have h0 : (a1 x j).L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    rw [← Swar.fold.eq_1, hbig]
    have hnd8 : ¬ IsD ((a1 x j).L[8]'(by omega)) := not_isD_of_ult (by omega) hnd
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := 8) (by omega) (by omega) hd hnd8 (Or.inl h0)
    have hlt : val (a1 x j).L 8 < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xcut .r1
    · refine ⟨hB, Or.inl ⟨8, val (a1 x j).L 8, ?_, rfl, hlt, by omega, hnolf, hparse⟩⟩
      show s.regs.rdi.toBitVec + 8#64 = (a1 x j).p + BitVec.ofNat 64 8
      rw [hdi]
    · exact hm
  ·
    rename_i hz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdig
    have h0 : (a1 x j).L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [hax, (low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    rw [← Swar.fold.eq_1, hbig]
    have hdj : IsD ((a1 x j).L[8]'(by omega)) := isD_of_ult (by omega) hdig
    have hd' : ∀ i (hi : i < 9), IsD ((a1 x j).L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i 8 with h | h
      · exact hd i h
      · have : i = 8 := by omega
        subst this; exact hdj
    have he9 : 9 ≤ e := digits_le_lf he (by omega) hd'
    have hv9 : val (a1 x j).L 9 = 10 * val (a1 x j).L 8 + (((a1 x j).L[8]'(by omega)).toNat - 0x30) :=
      val_succ (n := 8) (by omega)
    xcut .t1
    · refine ⟨hB, hdi, hinv, hrA, 9, by omega, by omega, ?_, hd', h0, ?_⟩
      · show s.regs.rdi.toBitVec + 9#64 = (a1 x j).p + BitVec.ofNat 64 9
        rw [hdi]
      · rw [hv9, digit_val (by omega) hdj, step_val]
    · exact hm
    · simp only [dist]; omega

theorem r_t1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hend : EndH R t T) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .t1 := by
  xenter hk
  obtain ⟨hB, hdi, hinv, hrA, n, hmL, h8n, hdx, hd, h0, hax⟩ := hpre
  have hdf : s.df = false := hB.1.2.2.2.2.1
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  have r0 := rd_fld (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (a := x.base) (L := x.L) (A := a1 x j)
    (O := off x.ls j + 14) rfl rfl n .W8 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega)
    (addr := s.regs.rdx.toBitVec) hdx
  have hdist : (s.regs.rdx.toBitVec - (a1 x j).p).toNat = n := by rw [hdx]; exact off_toNat (by omega)
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrA (by rw [hdist]; omega)
  have he' : n ≤ e := digits_le_lf he (by omega) hd
  xrun hk
  ·
    xend
    exact hend _ _ (giveUpAt_of hB.1 (Or.inl rfl) rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩) (loopMem_any hm)
  ·
    rename_i hnd19 hj19
    have hnd : ¬ IsD ((a1 x j).L[n]) := not_isD_of_ult hmL hnd19
    have hj19' : n ≤ 19 := by
      have hsub : (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec).toNat = n := by rw [hdi]; exact hdist
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hsub] at hj19
      exact hj19
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := n) (by omega) hmL hd hnd (Or.inl h0)
    have hlt : val (a1 x j).L n < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) hj19')
    xcut .r1
    · exact ⟨hB,
        Or.inl ⟨n, val (a1 x j).L n, hdx, hax, hlt, by omega, hnolf, hparse⟩⟩
    · exact hm
    all_goals omega
  ·
    rename_i hdig
    have hdj : IsD ((a1 x j).L[n]) := isD_of_ult hmL hdig
    have hd' : ∀ i (hi : i < n + 1), IsD ((a1 x j).L[i]'(by omega)) := by
      intro i hi
      rcases Nat.lt_or_ge i n with h | h
      · exact hd i h
      · have : i = n := by omega
        subst this; exact hdj
    have he'' : n + 1 ≤ e := digits_le_lf he (by omega) hd'
    have hel : e < (a1 x j).L.length := by
      rcases Nat.lt_or_ge e (a1 x j).L.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at he; exact absurd he (by simp)
    have h1 : s.regs.rdx.toBitVec + 1#64 = (a1 x j).p + BitVec.ofNat 64 (n + 1) := by
      rw [hdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    xcut .t1
    · refine ⟨hB, hdi, hinv, hrA, n + 1, by omega, by omega,
        h1, hd', h0, ?_⟩
      rw [digit_val hmL hdj, hax, step_val, val_succ hmL]
    · exact hm
    · show 37 * 2 ^ 64 + ((a1 x j).L.length - (s.regs.rdx.toBitVec + 1#64 - (a1 x j).p).toNat) <
        37 * 2 ^ 64 + ((a1 x j).L.length - (s.regs.rdx.toBitVec - (a1 x j).p).toNat)
      rw [h1, off_toNat (by omega), hdist]; omega

end ConLecheX86.Hand.Prove.F1.PsLinesInlineLeaf
