import ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
import ConLecheX86.Hand.Prove.F1.PsLinesP2Open
import ConLecheX86.Hand.Prove.F1.PsLinesCarryStep

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesInlineIx
open ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt Win appHead win_app win_app' win_lend win_line win_prefix
  win_cmp win_cmp' win_join win_head win_sub nat_text nlf_bytesU bytesU_take_length rd_at_off rd_sub in_bytes nat_in_line
  lineInv_in wpS_rd ofNat_add3 lend_split stk_call)
open ConLecheX86.Prove.F1.PsNat (NatRes dist entry_n parse_pos val_lt not_isDigit_of)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem D)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (NumOrHit NumOrHit.resolve lf_not_mem_take8 take8_of_parse digits8_length)
open ConLecheX86.Hand.Prove.F1.PsLinesPred627 (Pred Pred.none Pred.init Pred.pos PredW PredW.hit PredW.next PredW.miss
  PredW.carryIn CarryIn CarryIn.miss CarryIn.carry)
open ConLecheX86.Hand.Prove.F1.PsLinesCarry (carryW)

open ConLecheX86.Hand.Prove.F1.PsLinesPred2 (Pred2 Pred2V P2Cells win8 none_no_hit hit_bytes Pred2V.next Pred2V.reset
  Pred2V.set set_len)
open ConLecheX86.Hand.Prove.F1.PsLinesP2Open (LoopMemV wpS_open_p2 sat_of_V addr_off)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN HitN HitN.no_lf)

variable {V : Tables2} {W : RestView} [XHost]

/-- `xdrop_s h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_s " ident : tactic
macro_rules
  | `(tactic| xdrop_s $h) => `(tactic| first | exact $h | (have h' := ConLecheX86.Prove.F1.Apply.any_absorb $h; xdrop_s h'))

/-- The function's join: `r9` takes it, then the first four bytes of `},"ie":` (which end the number) and the
function's separator cut. -/
theorem r_fj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (n1 v1 : Nat) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.fj n1 v1) := by
  xenter hk
  obtain ⟨hB2, hres⟩ := hpre
  have hL0 := hB2.1.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB2.1.1
  have hj : j < x.ls.length := hB2.1.2.1
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  have hJ0 := hB2.len
  rcases hres with ⟨n, v, hdx, hax, hv, hn, hno, hnh⟩ | ⟨hdx, hax, -⟩
  ·
    have hn' : n ≤ (x.L.drop (off x.ls j + (14 + n1 + 6))).length := by
      have := hn; simp only [a2, List.length_drop] at this ⊢; omega
    have hno' : 0x0A#8 ∉ (x.L.drop (off x.ls j + (14 + n1 + 6))).take n := by
      rw [show off x.ls j + (14 + n1 + 6) = off x.ls j + 14 + n1 + 6 by omega]; exact hno
    have hJ := nat_in_line hLA hj (J := 14 + n1 + 6) hJ0 hn' hno'
    have hb := in_bytes hLA hj hJ (show 15 ≤ 64 by omega)
    have hdx' : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n) := by
      rw [hdx]; show x.base + _ + _ = _; simp only [BitVec.ofNat_add]; try ac_rfl
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + 14 + n1 + 6 + n) .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx'
    have hrd1 : X86WP.RdOK s.regs.rdx.toBitVec 4 :=
      rd_at_off hrL (o := off x.ls j + 14 + n1 + 6 + n) (by omega) hLlt hdx'
    xstep 4
    · exact exit_end fun m hm =>
        hgen _ (ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm
    rename_i hc1
    have wI1 : Win (bytesU x.L) (off x.ls j + 14 + n1 + 6 + n) (kIe.take 4) :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hc1 (by decide)
    have hlA2 : (a2 x j n1).L.length = x.L.length - (off x.ls j + 14 + n1 + 6) := List.length_drop ..
    have hnA : n < (a2 x j n1).L.length := by omega
    have wIa : Win (bytesU (a2 x j n1).L) n (kIe.take 4) := win_fld wI1
    have hpN := NumOrHit.resolve hnh hnA (not_isDigit_of (nd_win hnA wIa (by decide) (by decide)))
      (nlf_win hnA wIa (by decide) (by decide))
    xrun hk
    xcut (.fs n1 v1 n v)
    · exact ⟨Base2.same hB2 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hdx, hax, ⟨hv, hn, hno, hpN⟩,
        wI1⟩
    · exact hm
  ·
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (a := nilAddr) (L := nilBytes) 0 .W32 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx]; simp)
    have hrd1 : X86WP.RdOK s.regs.rdx.toBitVec 4 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx]; simp)
    have hne : wordOfBytes Width.W32 (List.take 4 (List.drop 0 nilBytes)) ≠ 1763847293#32 := by decide
    xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
    exact exit_end fun m hm =>
        hgen _ (ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm

/-- The function's separator: the function `v2` read (`n2` bytes, in `r9`) and the first four bytes of `},"ie":`
after it; then the rest of `},"ie":`, and the index's eight bytes against the prediction `r13`: a hit (`r12` not
negative) gives `r12` and the prediction one up (none after a last digit `9`), a miss goes to the call of
`pf_nat`. -/
theorem r_fs {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (haj : AjH room dc x R ra t j p q T)
    (n1 v1 n2 v2 : Nat) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.fs n1 v1 n2 v2) := by
  xenter hk
  obtain ⟨hB2, hdx, h9, hN, wI1⟩ := hpre
  have hL0 := hB2.1.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB2.1.1
  have hj : j < x.ls.length := hB2.1.2.1
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  have hJ0 := hB2.len
  obtain ⟨hv, hn, hno, hpN⟩ := hN
  have hn' : n2 ≤ (x.L.drop (off x.ls j + (14 + n1 + 6))).length := by
    have := hn; simp only [a2, List.length_drop] at this ⊢; omega
  have hno' : 0x0A#8 ∉ (x.L.drop (off x.ls j + (14 + n1 + 6))).take n2 := by
    rw [show off x.ls j + (14 + n1 + 6) = off x.ls j + 14 + n1 + 6 by omega]; exact hno
  have hJ := nat_in_line hLA hj (J := 14 + n1 + 6) hJ0 hn' hno'
  have hb := in_bytes hLA hj hJ (show 15 ≤ 64 by omega)
  have hdx' : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2) := by
    rw [hdx]; show x.base + _ + _ = _; simp only [BitVec.ofNat_add]; try ac_rfl
  have hd3 : s.regs.rdx.toBitVec + 3#64 = x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 3) := by
    rw [hdx']; simp only [BitVec.ofNat_add]; ac_rfl
  have r2 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 3#64)
    (off x.ls j + 14 + n1 + 6 + n2 + 3) .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hd3
  have hrd2 : X86WP.RdOK (s.regs.rdx.toBitVec + 3#64) 4 :=
    rd_at_off hrL (o := off x.ls j + 14 + n1 + 6 + n2 + 3) (by omega) hLlt hd3
  xstep 3
  · exact exit_end fun m hm =>
      hgen _ (ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm
  rename_i hc2
  have wI2 : Win (bytesU x.L) (off x.ls j + 14 + n1 + 6 + n2 + 3) (kIe.drop 3) :=
    win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hc2 (by decide)
  have wI : Win (bytesU x.L) (off x.ls j + 14 + n1 + 6 + n2) kIe :=
    win_join kIe 3 (by decide) (by have := win_sub wI1 0 (kIe.take 3) (by decide) (by decide); simpa using this) wI2
  have hB3 : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.df = false → s'.regs.rbp = s.regs.rbp → s'.regs.rbx = s.regs.rbx →
      Pred s'.regs.r12.toBitVec s'.regs.r13.toBitVec → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      Base3 room dc x t j p q n1 v1 n2 v2 s' :=
    fun s' h1 h2 h3 h4 h5 h6 hP' h8 h9' => ⟨⟨Base.setP hB2.1 h1 h2 h3 h4 ⟨rfl, rfl, rfl, rfl⟩ h5 h6 hP',
      by rw [h8]; exact hB2.2.1, hB2.2.2⟩, by rw [h9']; exact h9, ⟨hv, hn, hno, hpN⟩, wI⟩
  have hJ3 := (hB3 s rfl rfl rfl hdf rfl rfl hP rfl rfl).len
  have hO3 : off x.ls j + 14 + n1 + 6 + n2 + 7 ≤ x.L.length := by omega
  have hinv3 : LineInv (a3 x j n1 n2).L := by
    have := lineInv_in hLA hj hJ3
    rwa [show off x.ls j + (14 + n1 + 6 + n2 + 7) = off x.ls j + 14 + n1 + 6 + n2 + 7 by omega] at this
  have hrA3 : X86WP.RdOK (a3 x j n1 n2).p (a3 x j n1 n2).L.length := rd_sub hrL hO3 hLlt
  have hdi3 : s.regs.rdx.toBitVec + 7#64 = (a3 x j n1 n2).p := by
    rw [hdx']; show x.base + _ + _ = x.base + _; simp only [BitVec.ofNat_add]; ac_rfl
  have hinv3' := hinv3
  obtain ⟨⟨e3, he3, hlen3⟩, hL643⟩ := hinv3'
  have h83 : 8 ≤ (a3 x j n1 n2).L.length := by omega
  have r3 := rd_fld (A := a3 x j n1 n2) (O := off x.ls j + 14 + n1 + 6 + n2 + 7) rfl rfl 0 .W64
    (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (by simp only [LoopMem]; xent)
    (by simp only [Width.bytes]; omega) (addr := s.regs.rdx.toBitVec + 7#64) (by rw [hdi3]; simp)
  have hrd3 : X86WP.RdOK (s.regs.rdx.toBitVec + 7#64) 8 := X86WP.RdOK.within hrA3 (by rw [hdi3]; simp; omega)
  xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
  ·
    xcut (.am n1 v1 n2 v2)
    · exact ⟨hB3 _ rfl rfl rfl hdf rfl rfl hP rfl rfl, hdi3, hinv3, hrA3⟩
    · exact hm
  ·
    xcut (.am n1 v1 n2 v2)
    · exact ⟨hB3 _ rfl rfl rfl hdf rfl rfl hP rfl rfl, hdi3, hinv3, hrA3⟩
    · exact hm
  ·
    have heq : bswap64 (wordOfBytes Width.W64 (List.take 8 (a3 x j n1 n2).L)) = s.regs.r13.toBitVec := by assumption
    have hmsb : s.regs.r12.toBitVec.msb = false := by assumption
    have h9n : (BitVec.setWidth 8 s.regs.r13.toBitVec == 57#8) = false := by assumption
    have hPW : PredW s.regs.r12.toBitVec s.regs.r13.toBitVec := Pred.pos hP hmsb
    obtain ⟨w, hw1, hw2, hw12, hwb⟩ := PredW.hit hPW (bs := List.take 8 (a3 x j n1 n2).L)
      (by simp only [List.length_take]; omega) heq
    have h9' : BitVec.setWidth 8 s.regs.r13.toBitVec ≠ 57#8 := by
      intro e; rw [e] at h9n; exact absurd h9n (by decide)
    have hdx8 : s.regs.rdx.toBitVec + 15#64 = (a3 x j n1 n2).p + BitVec.ofNat 64 8 := by
      rw [← hdi3, BitVec.add_assoc]; rfl
    exact exit_end fun m hm' => haj n1 v1 n2 v2 _
      ⟨hB3 _ rfl rfl rfl hdf rfl rfl (Or.inr (PredW.next hPW h9')) rfl rfl,
        Or.inl ⟨8, w, hdx8, hw12, by omega, h83, lf_not_mem_take8 hwb, Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hwb (by omega) hw2)⟩⟩ hm'
  ·
    have heq : bswap64 (wordOfBytes Width.W64 (List.take 8 (a3 x j n1 n2).L)) = s.regs.r13.toBitVec := by assumption
    have hmsb : s.regs.r12.toBitVec.msb = false := by assumption
    have ht : (s.regs.r13.toBitVec == 4123389851770370361#64) = false := by assumption
    have hPW : PredW s.regs.r12.toBitVec s.regs.r13.toBitVec := Pred.pos hP hmsb
    obtain ⟨w, hw1, hw2, hw12, hwb⟩ := PredW.hit hPW (bs := List.take 8 (a3 x j n1 n2).L)
      (by simp only [List.length_take]; omega) heq
    have hdx8 : s.regs.rdx.toBitVec + 15#64 = (a3 x j n1 n2).p + BitVec.ofNat 64 8 := by
      rw [← hdi3, BitVec.add_assoc]; rfl
    exact exit_end fun m hm' => haj n1 v1 n2 v2 _
      ⟨hB3 _ rfl rfl rfl hdf rfl rfl (ConLecheX86.Hand.Prove.F1.PsLinesCarryStep.Pred.carryHit hP hmsb ht) rfl rfl,
        Or.inl ⟨8, w, hdx8, hw12, by omega, h83, lf_not_mem_take8 hwb, Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hwb (by omega) hw2)⟩⟩ hm'
  ·
    have heq : bswap64 (wordOfBytes Width.W64 (List.take 8 (a3 x j n1 n2).L)) = s.regs.r13.toBitVec := by assumption
    have hmsb : s.regs.r12.toBitVec.msb = false := by assumption
    have hPW : PredW s.regs.r12.toBitVec s.regs.r13.toBitVec := Pred.pos hP hmsb
    obtain ⟨w, hw1, hw2, hw12, hwb⟩ := PredW.hit hPW (bs := List.take 8 (a3 x j n1 n2).L)
      (by simp only [List.length_take]; omega) heq
    have hdx8 : s.regs.rdx.toBitVec + 15#64 = (a3 x j n1 n2).p + BitVec.ofNat 64 8 := by
      rw [← hdi3, BitVec.add_assoc]; rfl
    exact exit_end fun m hm' => haj n1 v1 n2 v2 _
      ⟨hB3 _ rfl rfl rfl hdf rfl rfl Pred.init rfl rfl,
        Or.inl ⟨8, w, hdx8, hw12, by omega, h83, lf_not_mem_take8 hwb, Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hwb (by omega) hw2)⟩⟩ hm'

theorem r_am {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (haj : AjH room dc x R ra t j p q T) (n1 v1 n2 v2 : Nat) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.am n1 v1 n2 v2) := by
  xenter hk
  obtain ⟨hB3, hdi, hinv, hrA⟩ := hpre
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB3.1.1.1
  have hj : j < x.ls.length := hB3.1.1.2.1
  have hJ' := hB3.len
  have hLlt := hLA.2.2.2
  have hoA : off x.ls j + 14 + n1 + 6 + n2 + 7 + 64 ≤ x.L.length := by
    have := in_bytes hLA hj hJ' (show 64 ≤ 64 by omega); omega
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hdi' : s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 7) := hdi
  have hrd1 : X86WP.RdOK s.regs.rdi.toBitVec 1 := rd_at_off hrL (by omega) hLlt hdi'
  refine wpS_open_p2 (fun img val fb ofs hP2 => ?_)
  refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 14 + n1 + 6 + n2 + 7) .W8 (addr := s.regs.rdi.toBitVec)
    (by simp only [LoopMemV]; xent) (by simp only [Width.bytes]; omega) hdi' (fun r1 => ?_)
  have hOL : off x.ls j + 14 + n1 + 6 + n2 + 7 < x.L.length := by omega
  have hb0 : ∀ {c : BitVec 8}, wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L)) = c →
      x.L[off x.ls j + 14 + n1 + 6 + n2 + 7]'hOL = c := by
    intro c hc
    rw [take1_of_lt hOL] at hc
    exact BitVec.eq_of_toNat_eq (by rw [← wob8_toNat, hc])
  have hP2' := hP2
  rcases hP2' with ⟨rfl, rfl, hfb⟩ | hV
  ·
    have hrd8 : X86WP.RdOK s.regs.rdi.toBitVec 8 := rd_at_off hrL (by omega) hLlt hdi'
    refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 14 + n1 + 6 + n2 + 7) .W64
      (addr := s.regs.rdi.toBitVec) (by simp only [LoopMemV]; xent) (by simp only [Width.bytes]; omega) hdi'
      (fun r0 => ?_)
    simp only [LoopMemV]
    xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
    ·
      xcut (.ap n1 v1 n2 v2)
      · exact ⟨Base3.setP hB3 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hP rfl rfl, hdi, hinv, hrA⟩
      · exact sat_of_V hP2 hm
    ·
      xcut (.ap n1 v1 n2 v2)
      · exact ⟨Base3.setP hB3 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hP rfl rfl, hdi, hinv, hrA⟩
      · exact sat_of_V hP2 hm
    ·
      exfalso
      have h0 : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L))) = 0#64 := by assumption
      have h1 : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L)) = fb := by
        assumption
      exact none_no_hit (by simp only [List.length_take, List.length_drop]; omega) hfb h0
        (by simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]; exact hb0 h1)
  ·
    have hV' := hV
    obtain ⟨v, n, pre, hn1, hn2, hn8, hv1, hv2, hpre, hval, hofs, hfbv, himg⟩ := hV'
    have hO8 : 8 ≤ off x.ls j + 14 + n1 + 6 + n2 + 7 + n := by omega
    have hA : s.regs.rdi.toBitVec + ofs =
        x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8) := by
      rw [hofs, hdi']; exact addr_off hO8 (by omega)
    have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + ofs) 8 := rd_at_off hrL (by omega) hLlt hA
    refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8) .W64
      (addr := s.regs.rdi.toBitVec + ofs) (by simp only [LoopMemV]; xent)
      (by simp only [Width.bytes]; omega) hA (fun r0 => ?_)
    have h10 : 10 ^ n ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) hn2
    have hnr : ∀ (_ : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8) x.L))) = img)
        (_ : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L)) = fb)
        (s' : MachineData), s'.regs.rdx.toBitVec = s.regs.rdi.toBitVec + ofs + 8#64 →
        s'.regs.rax.toBitVec = BitVec.setWidth 64 val → NumR (a3 x j n1 n2) s' := by
      intro hw hb s' hdx hax
      have hby : bytesU ((x.L.drop (off x.ls j + 14 + n1 + 6 + n2 + 7)).take n) = digitsN n v :=
        hit_bytes hn1 hn2 hn8 hpre hO8 (by omega) (hw.trans himg) ((hb0 hb).trans hfbv)
      have hH : HitN (a3 x j n1 n2).L n v := ⟨hn1, hn2, hby, hv1, hv2⟩
      refine Or.inl ⟨n, v, ?_, ?_, by omega, ?_, HitN.no_lf hH, Or.inr hH⟩
      · rw [hdx, hofs, hdi, BitVec.add_assoc, BitVec.sub_add_cancel]
      · rw [hax, hval]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · simp only [a3, List.length_drop]; omega
    simp only [LoopMemV]
    xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
    ·
      xcut (.ap n1 v1 n2 v2)
      · exact ⟨Base3.setP hB3 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hP rfl rfl, hdi, hinv, hrA⟩
      · exact sat_of_V hP2 hm
    ·
      xcut (.ap n1 v1 n2 v2)
      · exact ⟨Base3.setP hB3 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hP rfl rfl, hdi, hinv, hrA⟩
      · exact sat_of_V hP2 hm
    ·
      have hw : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8) x.L))) = img := by assumption
      have hb : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L)) = fb := by
        assumption
      have h9 : BitVec.setWidth 8 img ≠ 57#8 := by
        have h := (by assumption : (BitVec.setWidth 8 img == 57#8) = false)
        intro e; rw [e] at h; exact absurd h (by decide)
      exact exit_end fun m hm' => haj n1 v1 n2 v2 _
        ⟨Base3.setP hB3 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hP rfl rfl, hnr hw hb _ rfl rfl⟩
        (sat_of_V (Or.inr (Pred2V.next hV h9)) (by simp only [LoopMemV]; xsep hm'))
    ·
      have hw : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8) x.L))) = img := by assumption
      have hb : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L)) = fb := by
        assumption
      exact exit_end fun m hm' => haj n1 v1 n2 v2 _
        ⟨Base3.setP hB3 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hP rfl rfl, hnr hw hb _ rfl rfl⟩
        (sat_of_V (Pred2V.reset hV) (by simp only [LoopMemV]; xsep hm'))

set_option maxHeartbeats 4000000 in
/-- The call of `pf_nat` at the index's field, then the next predictions from its number: the first (`r12`,
`r13`) from the eight bytes there, one up, when `v` has eight digits and its last one is not `9`, else none; the
second from the bytes that end at the number's last digit, one up, when `100 ≤ v < 10^9` is not of eight digits
and its last digit is not `9`, else the cells as they were. -/
theorem r_ap {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hend : EndH R t T) (haj : AjH room dc x R ra t j p q T) (n1 v1 n2 v2 : Nat) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.ap n1 v1 n2 v2) := by
  xenter hk
  obtain ⟨hB3, hdi, hinv, hrA⟩ := hpre
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB3.1.1.1
  have hj : j < x.ls.length := hB3.1.1.2.1
  have hJ' := hB3.len
  have hLlt := hLA.2.2.2
  have hoA : off x.ls j + 14 + n1 + 6 + n2 + 7 + 64 ≤ x.L.length := by
    have := in_bytes hLA hj hJ' (show 64 ≤ 64 by omega); omega
  have hoA' : off x.ls j + 14 + n1 + 6 + n2 + 7 ≤ x.L.length := by omega
  have hinv' := hinv
  obtain ⟨⟨e3, he3, hlen3⟩, hL643⟩ := hinv'
  have h83 : 8 ≤ (a3 x j n1 n2).L.length := by omega
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  refine wpS_open_p2 (fun img val fb ofs hP2 => ?_)
  xrun hk
  simp only [LoopMemV]
  rw [lend_split x.base x.L hoA', ← h14, ← h15]
  xcallHe hpf with (⟨x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 7),
    x.L.drop (off x.ls j + 14 + n1 + 6 + n2 + 7)⟩ : LineArgs) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [PfNat.pfNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdi, hinv⟩
  case hacc => exact hrA
  case hstk => exact stk_call hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' ⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
      Kept.trans' hkept hends.2.2.2.2⟩ (by xdrop_s hm')))
  case hret =>
    intro s1 hres1
    obtain ⟨hres1, -, hdi1, h8', h9', -, -⟩ := hres1
    simp only [PfNat.pfNatC]
    have hdi1' : s1.regs.rdi.toBitVec = (a3 x j n1 n2).p := by rw [← hdi]; exact congrArg _ hdi1
    have hdi1a : s1.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 7) := hdi1'
    refine X86WP.wpS_conseq (M' := Satisfies (LoopMemV dc x R ra t q s.regs.rsp.toBitVec img val fb ofs))
      (fun m hm => by xnorm_at hm; simp only [LoopMemV]; rw [lend_split x.base x.L hoA', ← h14, ← h15]; xsep hm) ?_
    simp only [LoopMemV]
    refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 14 + n1 + 6 + n2 + 7) .W64 (addr := s1.regs.rdi.toBitVec)
      (by xent) (by simp only [Width.bytes]; omega) hdi1a (fun r1 => ?_)
    have hrd1 : X86WP.RdOK s1.regs.rdi.toBitVec 8 := rd_at_off hrL (by omega) hLlt hdi1a
    have hnr : NumR (a3 x j n1 n2) (afterCall s s1) := by
      rcases hres1 with ⟨n, v, hdx, hax, hv, hn, hno, hp⟩ | hnil
      · exact Or.inl ⟨n, v, hdx, hax, hv, hn, hno, Or.inl hp⟩
      · exact Or.inr hnil
    xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
    ·
      have hult : (s1.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = true := by assumption
      have hd9 : (BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L)))) == 57#8) = false := by assumption
      have hn9 : BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L)))) ≠ 57#8 := by
        intro e; rw [e] at hd9; exact absurd hd9 (by decide)
      rcases hres1 with ⟨n, v, hdx, hax, hv, hn, hno, hp⟩ | ⟨hdx, hax, -⟩
      · have hax' : s1.regs.rax.toBitVec = BitVec.ofNat 64 v := hax
        have hr : 10 ^ 7 ≤ v ∧ v < 10 ^ 8 := by
          rw [hax'] at hult
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at hult
          omega
        obtain ⟨-, hb⟩ := take8_of_parse (L := (a3 x j n1 n2).L) hn hno hp hr.1 hr.2
        have hPW : PredW (s1.regs.rax.toBitVec + 1#64) (bswap64 (wordOfBytes Width.W64
            (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L))) + 1#64) := by
          rw [hax']; exact PredW.miss hr.1 hr.2 hb hn9
        exact exit_end fun m hm' => haj n1 v1 n2 v2 _
          ⟨Base3.setP hB3 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (Or.inr hPW) h8' h9', hnr⟩
          (sat_of_V hP2 (by simp only [LoopMemV]; xsep hm'))
      ·
        have hax' : s1.regs.rax.toBitVec = 0#64 := hax
        rw [hax'] at hult
        exact absurd hult (by decide)
    ·
      exact exit_end fun m hm' => haj n1 v1 n2 v2 _
        ⟨Base3.setP hB3 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
          hP h8' h9', hnr⟩
        (sat_of_V hP2 (by simp only [LoopMemV]; xsep hm'))
    ·
      have hr1 : (s1.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = false := by assumption
      have hr2 : (s1.regs.rax.toBitVec - 100#64).ult 999999900#64 = true := by assumption
      rcases hres1 with ⟨n, v, hdx, hax, hv, hn, hno, hp⟩ | ⟨hdx, hax, -⟩
      · have hax' : s1.regs.rax.toBitVec = BitVec.ofNat 64 v := hax
        have hvr : 100 ≤ v ∧ v < 10 ^ 9 ∧ ¬ (10 ^ 7 ≤ v ∧ v < 10 ^ 8) := by
          rw [hax'] at hr1 hr2
          simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_sub,
            BitVec.toNat_ofNat] at hr1 hr2
          omega
        obtain ⟨hn3, hn9⟩ := set_len hp hn hno hvr.1 hvr.2.1
        have hdx' : s1.regs.rdx.toBitVec = s1.regs.rdi.toBitVec + BitVec.ofNat 64 n := by
          rw [show s1.regs.rdx.toBitVec = (a3 x j n1 n2).p + BitVec.ofNat 64 n from hdx, hdi1']
        rw [hdx', X86WP.bv_add_sub_cancel_left]
        generalize hc : BitVec.ofNat 64 n - 8#64 = c
        have hA : s1.regs.rdi.toBitVec + c =
            x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8) := by
          rw [← hc, hdi1a]; exact addr_off (by omega) (by omega)
        refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8) .W64
          (addr := s1.regs.rdi.toBitVec + c) (by xent) (by simp only [Width.bytes]; omega) hA (fun r2 => ?_)
        have hrd2 : X86WP.RdOK (s1.regs.rdi.toBitVec + c) 8 := rd_at_off hrL (by omega) hLlt hA
        have hrdb : X86WP.RdOK s1.regs.rdi.toBitVec 1 := rd_at_off hrL (by omega) hLlt hdi1a
        have hOL : off x.ls j + 14 + n1 + 6 + n2 + 7 < x.L.length := by omega
        xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
        ·
          exact exit_end fun m hm' => haj n1 v1 n2 v2 _
            ⟨Base3.setP hB3 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
              hP h8' h9', hnr⟩
            (sat_of_V hP2 (by simp only [LoopMemV]; xsep hm'))
        ·
          have hd9 := (by assumption : (BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
            (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8) x.L)))) == 57#8) = false)
          have h9 : BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
              ((x.L.drop (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8)).take 8))) ≠ 57#8 := by
            intro e; rw [e] at hd9; exact absurd hd9 (by decide)
          have hset := Pred2V.set (L := x.L) (o := off x.ls j + 14 + n1 + 6 + n2 + 7) hp hn hno hvr.1 hvr.2.1
            hvr.2.2 (by omega) (by omega) h9
          have hval : BitVec.setWidth 32 (s1.regs.rax.toBitVec + 1#64) = BitVec.ofNat 32 (v + 1) := by
            rw [hax']; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hbyte : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L)) =
              x.L[off x.ls j + 14 + n1 + 6 + n2 + 7]'hOL := by
            rw [take1_of_lt hOL]
            exact BitVec.eq_of_toNat_eq (by rw [wob8_toNat])
          refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 14 + n1 + 6 + n2 + 7) .W8
            (addr := s1.regs.rdi.toBitVec) (by xent) (by simp only [Width.bytes]; omega) hdi1a (fun r3 => ?_)
          xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
          have hP2n : Pred2 (bswap64 (wordOfBytes Width.W64
                (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7 + n - 8) x.L))) + 1#64)
              (BitVec.setWidth 32 (s1.regs.rax.toBitVec + 1#64))
              (wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L))) c := by
            rw [hval, hbyte, ← hc]; exact Or.inr hset
          exact exit_end fun m hm' => haj n1 v1 n2 v2 _
            ⟨Base3.setP hB3 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
              hP h8' h9', hnr⟩
            (sat_of_V hP2n (by simp only [LoopMemV]; xsep hm'))
      ·
        exfalso
        have hax' : s1.regs.rax.toBitVec = 0#64 := hax
        rw [hax'] at hr2
        exact absurd hr2 (by decide)
    ·
      have hult : (s1.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = true := by assumption
      have ht : (bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L))) == 4123389851770370361#64) = false := by
        assumption
      rcases hres1 with ⟨n, v, hdx, hax, hv, hn, hno, hp⟩ | ⟨hdx, hax, -⟩
      · have hax' : s1.regs.rax.toBitVec = BitVec.ofNat 64 v := hax
        have hr : 10 ^ 7 ≤ v ∧ v < 10 ^ 8 := by
          rw [hax'] at hult
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at hult
          omega
        obtain ⟨-, hb⟩ := take8_of_parse (L := (a3 x j n1 n2).L) hn hno hp hr.1 hr.2
        have hPc : Pred (s1.regs.rax.toBitVec + 1#64) (ConLecheX86.Hand.Prove.F1.PsLinesCarryStep.stepW (bswap64 (wordOfBytes Width.W64
            (List.take 8 (List.drop (off x.ls j + 14 + n1 + 6 + n2 + 7) x.L))))) := by
          rw [hax']; exact ConLecheX86.Hand.Prove.F1.PsLinesCarryStep.Pred.carryMiss hr.1 hr.2 hb ht
        exact exit_end fun m hm' => haj n1 v1 n2 v2 _
          ⟨Base3.setP hB3 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hPc h8' h9', hnr⟩
          (sat_of_V hP2 (by simp only [LoopMemV]; xsep hm'))
      ·
        have hax' : s1.regs.rax.toBitVec = 0#64 := hax
        rw [hax'] at hult
        exact absurd hult (by decide)
    ·
      exact exit_end fun m hm' => haj n1 v1 n2 v2 _
        ⟨Base3.setP hB3 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl Pred.init h8' h9', hnr⟩
        (sat_of_V hP2 (by simp only [LoopMemV]; xsep hm'))

end ConLecheX86.Hand.Prove.F1.PsLinesInlineIx
