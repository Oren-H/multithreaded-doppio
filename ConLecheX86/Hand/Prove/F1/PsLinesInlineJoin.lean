import ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesInlineJoin
open ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt Win appHead win_app win_app' win_lend win_line win_prefix
  win_cmp win_cmp' win_join win_head win_sub nat_text nlf_bytesU bytesU_take_length rd_at_off rd_sub in_bytes nat_in_line
  lineInv_in wpS_rd ofNat_add3)
open ConLecheX86.Prove.F1.PsNat (NatRes dist entry_n parse_pos val_lt)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem D)

variable {V : Tables2} {W : RestView} [XHost]

/-- The head of an application line, and the first number read as `pf_nat`'s entry reads it. -/
theorem r_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .app := by
  xenter hk
  obtain ⟨hL, hj, hhead⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  have r0 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rbx.toBitVec + 6#64)
    (off x.ls j + 6) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega)
    (by rw [hbx, BitVec.add_assoc, BitVec.ofNat_add])
  have hrd : X86WP.RdOK (s.regs.rbx.toBitVec + 6#64) 8 :=
    rd_at_off hrL (o := off x.ls j + 6) (by omega) hLlt (by rw [hbx, ofNat_add3])
  have ho1 : off x.ls j + 14 ≤ x.L.length := by omega
  xstep 4
  ·
    exact exit_end fun m hm =>
      hgen _ (ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm
  rename_i hc0
  have w0 : Win (bytesU x.L) (off x.ls j) (kApp0.take 8) := win_head hhead
  have w6 : Win (bytesU x.L) (off x.ls j + 6) (kApp0.drop 6) :=
    win_cmp (w := .W64) (by omega) rfl rfl hc0 (by decide)
  have wK : Win (bytesU x.L) (off x.ls j) kApp0 :=
    win_join kApp0 6 (by decide) (by have := win_sub w0 0 (kApp0.take 6) (by decide) (by decide); simpa using this) w6
  have h14le : 14 ≤ x.ls[j].length := win_prefix hLA hj (P := kApp0) (by decide) wK
  have hB : Base room dc x t j p q s := ⟨hL0, hj, wK⟩
  have hinv : LineInv (a1 x j).L := lineInv_in hLA hj h14le
  have hrA : X86WP.RdOK (a1 x j).p (a1 x j).L.length := rd_sub hrL ho1 hLlt
  have hdi : s.regs.rbx.toBitVec + 14#64 = (a1 x j).p := by
    show _ = x.base + _
    rw [hbx, ofNat_add3]
  have hinv' := hinv
  obtain ⟨⟨e, he, hlenA⟩, hL64⟩ := hinv'
  have h8 : 8 ≤ (a1 x j).L.length := by omega
  have r1 := rd_fld (A := a1 x j) (O := off x.ls j + 14) rfl rfl 0 .W64
    (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (by simp only [LoopMem]; xent)
    (by simp only [Width.bytes]; omega) (addr := s.regs.rbx.toBitVec + 14#64) (by rw [hdi]; simp)
  have hrd1 : X86WP.RdOK (s.regs.rbx.toBitVec + 14#64) 8 := X86WP.RdOK.within hrA (by rw [hdi]; simp; omega)
  xstep 9
  rw [show wordOfBytes Width.W64 (List.take 8 (a1 x j).L) ^^^ 3472328296227680304#64 = xw (a1 x j).L from rfl,
    ← mk.eq_1]
  xstep 9
  ·
    rename_i hmz
    xcut .l1
    · exact ⟨hB, hdi, hinv, hrA, h8, rfl, (mk_eq_zero_iff h8).1 hmz⟩
    · exact hm
  ·
    rename_i hm0 _ _ h7
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    have hn0 : n = 0 := (pos_zero (pos_bswap_mk h8 hn hd hnd)).1 h7
    subst hn0
    xcut .d1
    · exact ⟨hB, hdi, hinv, hrA, h8, rfl, hnd⟩
    · exact hm
  ·
    rename_i hm0 _ _ h7 _ hz
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    xcut .z1
    · exact ⟨hB, hdi, hinv, hrA, h8, (low8_eq_zero_iff h8).1 hz, n, hn, hn1, hd, hnd, zero32 hp hn⟩
    · exact hm
  ·
    rename_i hm0 _ _ h7 _ hz _ _
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    have h0 : (a1 x j).L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [(low8_eq_zero_iff h8).2 h] at hz
      exact absurd hz (by decide)
    generalize BitVec.setWidth 32 (63#64 - (X86WP.bswap64 (mk (a1 x j).L)).clz) ^^^ 63#32 = E at hp h7 ⊢
    rw [advance8 hp hn]
    xstep 3
    rw [shift_count8 hp hn1 hn]
    xstep 11
    rw [← Swar.fold.eq_1, fold_short h8 hn1 hn hd]
    obtain ⟨hnolf, hparse⟩ := parse_pos (n := n) hn1 (by omega) hd hnd (Or.inl h0)
    have hlt : val (a1 x j).L n < 10 ^ 19 :=
      Nat.lt_of_lt_of_le (val_lt (by omega) hd) (Nat.pow_le_pow_right (by decide) (by omega))
    xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
    xcut .r1
    · refine ⟨hB, Or.inl ⟨n, val (a1 x j).L n, ?_, rfl, hlt, by omega, hnolf, hparse⟩⟩
      show s.regs.rbx.toBitVec + 14#64 + BitVec.ofNat 64 n = (a1 x j).p + BitVec.ofNat 64 n
      rw [hdi]
    · exact hm
  ·
    rename_i hm0
    obtain ⟨n, hn, hd, hnd, -⟩ := entry_n h8 hm0
    exact bswap_mk_ne h8 hn hd hnd

/-- The argument's join: `r8` takes it, and the first four bytes of `,"fn":` follow it. -/
theorem r_r1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .r1 := by
  xenter hk
  obtain ⟨hB, hres⟩ := hpre
  have hL0 := hB.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hB.1
  have hj := hB.2.1
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  have hJ0 := hB.len
  rcases hres with ⟨n, v, hdx, hax, hv, hn, hno, hp⟩ | ⟨hdx, hax, -⟩
  ·
    have hn' : n ≤ (x.L.drop (off x.ls j + (14))).length := by
      have := hn; simp only [a1, List.length_drop] at this ⊢; omega
    have hno' : 0x0A#8 ∉ (x.L.drop (off x.ls j + (14))).take n := by
      rw [show off x.ls j + (14) = off x.ls j + 14 by omega]; exact hno
    have hJ := nat_in_line hLA hj (J := 14) hJ0 hn' hno'
    have hb := in_bytes hLA hj hJ (show 7 ≤ 64 by omega)
    have hdx' : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14 + n) := by
      rw [hdx]; show x.base + _ + _ = _; simp only [BitVec.ofNat_add]; try ac_rfl
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + 14 + n) .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx'
    have hrd1 : X86WP.RdOK s.regs.rdx.toBitVec 4 :=
      rd_at_off hrL (o := off x.ls j + 14 + n) (by omega) hLlt hdx'
    xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
    · exact exit_end fun m hm =>
        hgen _ (ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm
    rename_i hc1
    xcut (.s1 n v)
    · exact ⟨hB, hdx, hax, ⟨hv, hn, hno, hp⟩,
        win_cmp (w := .W32) (o := off x.ls j + 14 + n) (n := 4) (by omega) rfl rfl hc1 (by decide)⟩
    · exact hm
  ·
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (a := nilAddr) (L := nilBytes) 0 .W32 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx]; simp)
    have hrd1 : X86WP.RdOK s.regs.rdx.toBitVec 4 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx]; simp)
    have hne : wordOfBytes Width.W32 (List.take 4 (List.drop 0 nilBytes)) ≠ 1852187180#32 := by decide
    xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
    exact exit_end fun m hm =>
        hgen _ (ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm

end ConLecheX86.Hand.Prove.F1.PsLinesInlineJoin
