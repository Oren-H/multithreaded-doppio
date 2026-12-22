import ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
import ConLecheX86.Hand.Prove.F1.PsLinesCopy

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesInlineFn
open ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt Win appHead win_app win_app' win_lend win_line win_prefix
  win_cmp win_cmp' win_join win_head win_sub nat_text nlf_bytesU bytesU_take_length rd_at_off rd_sub in_bytes nat_in_line
  lineInv_in wpS_rd ofNat_add3 lend_split stk_call)
open ConLecheX86.Prove.F1.PsNat (NatRes dist entry_n parse_pos val_lt)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem D)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (NumOrHit lf_not_mem_take8 digits8_length)
open ConLecheX86.Hand.Prove.F1.PsLinesPred627 (Pred Pred.hitPrev)
open ConLecheX86.Hand.Prove.F1.PsLinesCopy (CLabs outT tailL9 CopyH Fr copy_runs r_long_L9 head_wpS xinfix_mid)

variable {V : Tables2} {W : RestView} [XHost]

/-- `xdrop_s h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_s " ident : tactic
macro_rules
  | `(tactic| xdrop_s $h) => `(tactic| first | exact $h | (have h' := ConLecheX86.Prove.F1.Apply.any_absorb $h; xdrop_s h'))

/-- The last two bytes of `,"fn":`, and the function's eight bytes against the prediction `r13 - 1`: a hit
(`r13`'s low byte not `0`) gives `r12 - 1` at the join, a miss goes to the call of `pf_nat`. -/
theorem r_s1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (n1 v1 : Nat) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.s1 n1 v1) := by
  xenter hk
  obtain ⟨hB, hdx, h12, hN, wF1⟩ := hpre
  have hL0 := hB.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hB.1
  have hj : j < x.ls.length := hB.2.1
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  have hJ0 := hB.len
  obtain ⟨hv, hn, hno, hp⟩ := hN
  have hn' : n1 ≤ (x.L.drop (off x.ls j + (14))).length := by
    have := hn; simp only [a1, List.length_drop] at this ⊢; omega
  have hno' : 0x0A#8 ∉ (x.L.drop (off x.ls j + (14))).take n1 := by
    rw [show off x.ls j + (14) = off x.ls j + 14 by omega]; exact hno
  have hJ := nat_in_line hLA hj (J := 14) hJ0 hn' hno'
  have hb := in_bytes hLA hj hJ (show 7 ≤ 64 by omega)
  have hd2 : s.regs.rdx.toBitVec + 4#64 = x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 4) := by
    rw [hdx]; show x.base + _ + _ + _ = _; simp only [BitVec.ofNat_add]; try ac_rfl
  have r2 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 4#64)
    (off x.ls j + 14 + n1 + 4) .W16 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hd2
  have hrd2 : X86WP.RdOK (s.regs.rdx.toBitVec + 4#64) 2 :=
    rd_at_off hrL (o := off x.ls j + 14 + n1 + 4) (by omega) hLlt hd2
  xstep 3
  · exact exit_end fun m hm =>
      hgen _ (ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm
  rename_i hc2
  have w2 : Win (bytesU x.L) (off x.ls j + 14 + n1 + 4) (kApp1.drop 4) :=
    win_cmp (w := .W16) (o := off x.ls j + 14 + n1 + 4) (n := 2) (by omega) rfl rfl hc2 (by decide)
  have wS : Win (bytesU x.L) (off x.ls j + 14 + n1) kApp1 := win_join kApp1 4 (by decide) wF1 w2
  have hB' : Base2 room dc x t j p q n1 v1 s := ⟨hB, h12, ⟨hv, hn, hno, hp⟩, wS⟩
  have hJ' := hB'.len
  have hinv : LineInv (a2 x j n1).L := by
    have := lineInv_in hLA hj hJ'
    rwa [show off x.ls j + (14 + n1 + 6) = off x.ls j + 14 + n1 + 6 by omega] at this
  have hoA : off x.ls j + 14 + n1 + 6 ≤ x.L.length := by have := in_bytes hLA hj hJ' (show 0 ≤ 64 by omega); omega
  have hrA : X86WP.RdOK (a2 x j n1).p (a2 x j n1).L.length := rd_sub hrL hoA hLlt
  have hdi : s.regs.rdx.toBitVec + 6#64 = (a2 x j n1).p := by
    rw [hdx]; show x.base + _ + _ + _ = x.base + _; simp only [BitVec.ofNat_add]; try ac_rfl
  have hinv' := hinv
  obtain ⟨⟨e, he, hlenA⟩, hL64⟩ := hinv'
  have h8 : 8 ≤ (a2 x j n1).L.length := by omega
  have r1 := rd_fld (A := a2 x j n1) (O := off x.ls j + 14 + n1 + 6) rfl rfl 0 .W64
    (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (by simp only [LoopMem]; xent)
    (by simp only [Width.bytes]; omega) (addr := s.regs.rdx.toBitVec + 6#64) (by rw [hdi]; simp)
  have hrd1 : X86WP.RdOK (s.regs.rdx.toBitVec + 6#64) 8 := X86WP.RdOK.within hrA (by rw [hdi]; simp; omega)
  xrun hk stops ["ps_lines__gen", "ps_lines__t6j_app"]
  ·
    xcut (.fm n1 v1)
    · exact ⟨Base2.same hB' rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hdi, hinv, hrA⟩
    · exact hm
  ·
    xcut (.fm n1 v1)
    · exact ⟨Base2.same hB' rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hdi, hinv, hrA⟩
    · exact hm
  ·
    rename_i heq h48
    have h0 : BitVec.setWidth 8 s.regs.r13.toBitVec ≠ 48#8 := by
      intro e; rw [e] at h48; exact absurd h48 (by decide)
    obtain ⟨w, hw1, hw2, hw12, hwb⟩ := Pred.hitPrev hP h0 (bs := List.take 8 (a2 x j n1).L)
      (by simp only [List.length_take]; omega) heq
    xcut (.fj n1 v1)
    · refine ⟨Base2.same hB' rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl,
        Or.inl ⟨8, w, ?_, hw12, by omega, h8, lf_not_mem_take8 hwb, Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hwb hw1 hw2)⟩⟩
      show s.regs.rdx.toBitVec + 14#64 = (a2 x j n1).p + 8#64
      rw [← hdi, BitVec.add_assoc]
      rfl
    · exact hm

/-! ## The function's copy of `pf_nat`'s instructions -/

/-- The labels of the function's copy. -/
def ℓ1 : CLabs := ⟨"ps_lines__m1_zero", "ps_lines__m1_nodigit", "ps_lines__m1_long", "ps_lines__m1_l8",
  "ps_lines__m1_body", "ps_lines__m1_test", "ps_lines__m1_none", "ps_lines__m1_ret", "ps_lines__m1_sep"⟩

/-- The blocks of `ps_lines` before the function's copy's out-of-line blocks. -/
def preM1 : Program :=
  ConLecheX86.F2.Prove.F1.PsLines.c_entry ++ ConLecheX86.Prove.F1.PsLines.b1 ++ ConLecheX86.Prove.F1.PsLines.b2 ++
  ConLecheX86.Prove.F1.PsLines.b3 ++ ConLecheX86.F2.Prove.F1.PsLines.c_app ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6j_fn ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6j_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_ie ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6j_lam ++
  ConLecheX86.F2.Prove.F1.PsLines.c_lbi1 ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbi2 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_lbi3 ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbody ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbm ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_lam_mk ++
  ConLecheX86.F2.Prove.F1.PsLines.c_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbi1 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_pbi2 ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbi3 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_pbody ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbm ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6j_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_pi_mk ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6m_fn ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6m_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6i_app ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6m_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6i_lam ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6m_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6i_pi ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6c_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_lam ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6c_pi

/-- The blocks of `ps_lines` after the function's copy's out-of-line blocks. -/
def sufM1 : Program :=
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_none

omit [XHost] in
/-- The out-of-line blocks of the function's copy are the copy's second part, with the separator `},"i` and the save
to `r9`. -/
theorem m1_out :
    ConLecheX86.F2.Prove.F1.PsLines.c_m1_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_nodigit ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m1_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_l8 ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m1_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_test ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m1_none =
      outT ℓ1 (tailL9 ℓ1) := rfl

omit [XHost] in
/-- The code around the function's copy. -/
theorem m1_split : ConLecheX86.F2.Prove.F1.PsLines.code = preM1 ++ (
    ConLecheX86.F2.Prove.F1.PsLines.c_m1_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_nodigit ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m1_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_l8 ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m1_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_test ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m1_none) ++ sufM1 := by
  simp only [ConLecheX86.F2.Prove.F1.PsLines.code, preM1, sufM1, List.append_assoc]

/-- The place of the function's copy's second part. -/
theorem m1_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) :
    XInfixAt (outT ℓ1 (tailL9 ℓ1)) (k + preM1.length) := by
  rw [← m1_out]
  rw [m1_split] at hk
  exact xinfix_mid hk

/-- A run that is at a cut of a table, with the cut's facts and a smaller measure, is in the table's target. -/
theorem runs_cut {ι : Type} {C : Cuts ι} {post : MachineState → Prop} {n : Nat} (i : ι) {l : String}
    (hl : C.lab i = l) {s : MachineData} (hpre : C.pre i s) (hmem : C.mem i s s.dmem) (hμ : C.meas i s < n) :
    Runs (Kraken.Labels.label! l) s (C.Tgt post n) :=
  Runs.done (Or.inr ⟨i, by simp only [Cuts.addr, hl], ⟨hpre, hmem⟩, hμ⟩)

theorem r_fm {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hend : EndH R t T) (n1 v1 : Nat) :
    (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.fm n1 v1) := by
  have hko := m1_at hk
  xenter hk
  obtain ⟨hB2, hdi, hinv, hrA⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlenA⟩, hL64⟩ := hinv'
  have h8 : 8 ≤ (a2 x j n1).L.length := by omega
  have r1 := rd_fld (A := a2 x j n1) (O := off x.ls j + 14 + n1 + 6) rfl rfl 0 .W64
    (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (by simp only [LoopMem]; xent)
    (by simp only [Width.bytes]; omega) (addr := s.regs.rdi.toBitVec) (by rw [hdi]; simp)
  have H : CopyH ℓ1 (a2 x j n1) (Base2 room dc x t j p q n1 v1) (LoopMem dc x R ra t q)
      ((acuts room dc x R ra t j p q).Tgt (fun st => Runs st.pc st.data T) (33 * 2 ^ 64)) := {
    fr := fun s0 s' h hfr => by
      obtain ⟨hbx', hsp', hbp', -, -, h8', -, -, -, h12', h13', h14', h15', hdf', -⟩ := hfr
      exact Base2.same h hsp' h14' h15' (hdf'.trans h.1.1.2.2.2.2.1) ⟨rfl, rfl, rfl, rfl⟩ hbp' hbx' h12' h13' h8'
    rd := fun r i w addr hoff haddr => rd_fld (Q := LoopMem dc x R ra t q r) (a := x.base) (L := x.L)
      (A := a2 x j n1) (O := off x.ls j + 14 + n1 + 6) rfl rfl i w (by simp only [LoopMem]; xent) hoff haddr
    ret := fun s' hB hR hm' => by
      have h : ExitS (fun a s'' => Runs a s''
          ((acuts room dc x R ra t j p q).Tgt (fun st => Runs st.pc st.data T) (33 * 2 ^ 64)))
          (Kraken.Labels.label! "ps_lines__m1_ret") s' (SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec)) := by
        xrun hk
        xcut (.fj n1 v1)
        · refine ⟨hB, ?_⟩
          rcases hR with ⟨n, v, hdx, hax, hv, hn, hno, hp⟩ | hnil
          · exact Or.inl ⟨n, v, hdx, hax, hv, hn, hno, Or.inl hp⟩
          · exact Or.inr hnil
        · exact hm
      exact h _ hm'
    fin := fun a s0 s' ha hB hfr hm' => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h14', h15', hdf', -⟩ := hfr
      exact Runs.done (Or.inl (hend a s' (giveUpAt_of hB.1.1 ha h14' h15' (hdf'.trans hB.1.1.2.2.2.2.1)
        ⟨rfl, rfl, rfl, rfl⟩) (loopMem_any hm'))) }
  have hlong := r_long_L9 ℓ1 hko (a2 x j n1) _ _ H (fun s' r0 v hB hdx h9 hN hw hm' => by
    have hB' : Base2 room dc x t j p q n1 v1 s' :=
      Base2.same hB rfl rfl rfl hB.1.1.2.2.2.2.1 ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
    have wF : Win (bytesU x.L) (off x.ls j + 14 + n1 + 6 + 8) (kIe.take 4) := by
      have e1 : Win (bytesU (a2 x j n1).L) 8 (kIe.take 4) := hw
      unfold Win at e1 ⊢
      rw [show (a2 x j n1).L = x.L.drop (off x.ls j + 14 + n1 + 6) from rfl, ConLecheX86.Prove.F1.PsLines.bytesU_drop,
        List.drop_drop] at e1
      exact e1
    exact runs_cut (C := acuts room dc x R ra t j p q) (ACut.fs n1 v1 8 v) rfl ⟨hB', hdx, h9, hN, wF⟩ hm' (by show 31 * 2 ^ 64 + 1 < 33 * 2 ^ 64; omega))
  have hC := copy_runs ℓ1 (tailL9 ℓ1) hko (a2 x j n1) _ _ H hlong
  xstep 1
  refine head_wpS (rest := []) ℓ1 (a2 x j n1) hdi hinv hrA r1 ?_ ?_ ?_ ?_
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.2.2 _ (H.fr s s' hB2 hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.2.1 _ (H.fr s s' hB2 hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.1 _ (H.fr s s' hB2 hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  ·
    intro s' hfr hres
    xrun hk
    xcut (.fj n1 v1)
    · obtain ⟨n, v, hdx, hax, hv, hn, hno, hp⟩ := hres
      exact ⟨H.fr s s' hB2 hfr, Or.inl ⟨n, v, hdx, hax, hv, hn, hno, Or.inl hp⟩⟩
    · show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm

end ConLecheX86.Hand.Prove.F1.PsLinesInlineFn
