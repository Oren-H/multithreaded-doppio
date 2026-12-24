import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmCuts

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.PsStr (FastOk)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (NameRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
/-- An offset behind a window that ends at the last of `n` digits. -/
theorem adr_win {b a : BitVec 64} {o n : Nat} (hb : b = a + BitVec.ofNat 64 o) (h8 : 8 ≤ o + n) (hn : n ≤ 8) (ho : o + n < 2 ^ 64) :
    b + (BitVec.ofNat 64 n - 8#64) = a + BitVec.ofNat 64 (o + n - 8) := by
  subst hb
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The first six bytes `{"in":` of line `j`. -/
theorem pre_in {x : LsArgs V (withTab W)} {j : Nat} (hhead : (D x j).take 4 = nmHead)
    (hc0 : wordOfBytes Width.W16 (List.take 2 (List.drop (off x.ls j + 4) x.L)) = 14882#16)
    (ho : off x.ls j + 14 ≤ x.L.length) : Pre x j 6 kIn := by
  have w0 : Win (bytesU x.L) (off x.ls j) (kIn.take 4) := win_head hhead
  have w4 : Win (bytesU x.L) (off x.ls j + 4) (kIn.drop 4) :=
    win_cmp (w := .W16) (n := 2) (by omega) rfl rfl hc0 (by decide)
  exact ⟨win_join kIn 4 (by decide) w0 w4, rfl, by decide⟩

set_option maxHeartbeats 4000000 in
theorem nr_nm {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) (hcn : LoopCnt x j q g) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T) :
    (ncuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .nm := by
  xenter hk
  obtain ⟨hL, hj, hhead⟩ := hpre
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  have hN := NmCtx.of_state (L := x.L) (m := q.ids) hst.name hst.pnam
  obtain ⟨n, hn2, hn8, ho, hsound⟩ := hst.name.sound
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have ho64 : off x.ls j + 64 ≤ x.L.length := by
    have := in_bytes hLA hj (Nat.zero_le _) (show 64 ≤ 64 by omega); omega
  have r4 := rd_cur2 (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) hLA hj 4 .W16
    (by decide) (adr hbx 4)
  have k4 := rdok_cur2 hLA hj hrL 4 2 (by decide) (adr hbx 4)
  have hA : s.regs.rbx.toBitVec + g.noff.signExtend 64 + 6#64 = x.base + BitVec.ofNat 64 (off x.ls j + (6 + n - 8)) := by
    rw [ho, sext_name hn2 hn8]
    have := adr_win (n := n) (adr hbx 6) (by omega) hn8 (by omega)
    rw [BitVec.add_assoc, BitVec.add_comm _ (6#64), ← BitVec.add_assoc, this]
    congr 2; omega
  have rw' := rd_cur2 (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) hLA hj (6 + n - 8) .W64
    (by simp only [Width.bytes]; omega) hA
  have kw := rdok_cur2 hLA hj hrL (6 + n - 8) 8 (by omega) hA
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have t1 : RdOK (s.regs.r14.toBitVec + 2424848#64) 4 := rdTab_rd hwT 2424848 4 (by decide) (by decide)
  have t2 : RdOK (s.regs.r14.toBitVec + 2424832#64) 8 := rdTab_rd hwT 2424832 8 (by decide) (by decide)
  clear hwT
  simp only [LoopMem, RdCells] at r4 rw' ⊢
  rw [← h14] at r4 rw' ⊢
  xrun hk stops ["ps_plain__gen"]
  ·
    exact exit_end fun m hm => hgen g _ (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).norm hj
      (by simp only [LoopMem, RdCells]; rw [← h14]; exact hm)
  ·
    rename_i hc0 _
    xcut .rd
    · exact ⟨LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, pre_in hhead hc0 (by omega)⟩
    · simp only [LoopMem, RdCells]; rw [← h14]; exact hm
  ·
    rename_i hc0 hw
    have wK := pre_in hhead hc0 (by omega)
    have hcol : x.L[off x.ls j + 6 - 1]'(by omega) = 0x3A#8 := win_byte (i := 5) wK.win (by decide) (by omega)
    have hz : x.L[off x.ls j + 6 - 6]'(by omega) ≠ 0#8 := by
      have := win_byte (i := 0) wK.win (by decide) (by omega)
      rw [show x.L[off x.ls j + 6 - 6]'(by omega) = x.L[off x.ls j + 0]'(by omega) by congr 1, this]; decide
    have hhit := (hsound x.L (off x.ls j + 6) (by omega) (by omega) hcol hz).1 (by
      rw [show off x.ls j + 6 + n - 8 = off x.ls j + (6 + n - 8) by omega]; exact hw)
    obtain ⟨sI, g1, g2, g3⟩ := wK.num hhit.numAtPlain (by omega)
    xcut (.known g (g.noff.signExtend 64) (6 + n) sI)
    · refine ⟨⟨(LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).norm, hj, g3, hN, rfl, hcn⟩, g1, ?_⟩
      show s.regs.rbx.toBitVec + g.noff.signExtend 64 + 14#64 = _
      rw [show (14#64) = 6#64 + 8#64 from rfl, ← BitVec.add_assoc, hA, BitVec.add_assoc,
        show (8#64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]
      congr 2; omega
    · simp only [LoopMem, RdCells]; rw [← h14]; exact hm

set_option maxHeartbeats 4000000 in
theorem nr_rd {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T) :
    (ncuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .rd := by
  obtain ⟨k', hk'⟩ := nm_rd_at hk
  xenter hk
  obtain ⟨hL, hj, wK⟩ := hpre
  have hLA := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbx := hL.2.1
  have hLlt := hLA.2.2.2
  have h6 := wK.le hLA hj
  have hb := in_bytes hLA hj h6 (show 8 ≤ 64 by omega)
  have hinv : LineInv (fldA x j 6).L := lineInv_in hLA hj h6
  have hrA : X86WP.RdOK (fldA x j 6).p (fldA x j 6).L.length := rd_sub hrL (by omega) hLlt
  have hdi : s.regs.rbx.toBitVec + 6#64 = (fldA x j 6).p := adr hbx 6
  have H : ReadH (.of "nm_rd") (fldA x j 6) (fun s => LoopRegs LG room dc x t j p q g s ∧ s.regs.rdi.toBitVec = (fldA x j 6).p)
      (LoopMem dc x R ra t q g)
      ((ncuts LG room dc x R ra t j p q g).Tgt (fun st => Runs st.pc st.data T) (2 ^ 64 + 9)) :=
    { fr := fun s s' h hf => ⟨h.1.fr hf, by rw [hf.2.2.2.2.1]; exact h.2⟩
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := ncuts LG room dc x R ra t j p q g) NCut.rdv rfl ⟨h.1, hj, wK, hN, h.2⟩ hm (by show 2 ^ 64 + 8 < 2 ^ 64 + 9; decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g s h.1.norm hj hm)) }
  have hC := read_runs (.of "nm_rd") [] hk' _ _ _ H (rr_eight _ hk' _ _ _ H)
  xstep 2
  refine read_head (rest := []) (.of "nm_rd") (fldA x j 6) H hC
    ⟨LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hdi⟩ hdi hinv hrA ?_
  intro s' hf hB hN
  xrun hk stops ["ps_plain__gen"]
  xcut .rdv
  · exact ⟨hB.1, hj, wK, hN, hB.2⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
