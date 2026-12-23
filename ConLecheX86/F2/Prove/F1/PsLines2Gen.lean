import ConLecheX86.F2.Prove.F1.PsLines2GenB
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
import ConLecheX86.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F10.PartTwinC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

set_option maxHeartbeats 4000000 in
/-- **`ps_lines__gen`**: `pg_line(line, 0)` with the reader's tables in the frame, then the next line, or the next image first when the line
made an expression. -/
theorem r_gen {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (hLG : LGKeep LG)
    (hpg : (ConLecheX86.F2.Prove.Twin.pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.gen j p q g) := by
  xenter hk
  obtain ⟨⟨hC, hbx, h11, hP⟩, hj⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  have hoL : off x.ls j ≤ x.L.length := by have := off_lt hj; have := hLA.2.2.1; omega
  have hsz := hok.1.ex.size
  have hle := hok.1.ex.le
  have hcap := hok.1.cap
  have hnle := hok.1.nm.le
  have hS := hacc.1.state
  rw [← h14] at hS
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have w1 : WrOK (s.regs.r14.toBitVec + 2424864#64) 8 := rdTab_wr hwT 2424864 8 (by decide) (by decide)
  have w2 : WrOK (s.regs.r14.toBitVec + 2424832#64) 8 := rdTab_wr hwT 2424832 8 (by decide) (by decide)
  have w3 : WrOK (s.regs.r14.toBitVec + 2424840#64) 8 := rdTab_wr hwT 2424840 8 (by decide) (by decide)
  have w4 : WrOK (s.regs.r14.toBitVec + 2424848#64) 4 := rdTab_wr hwT 2424848 4 (by decide) (by decide)
  clear hwT
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  rw [loopMem_rd, rdCells_gen, ← h14]
  unfold LoopF
  generalize hT : RdT s.regs.r14.toBitVec g = T
  simp only [PCells, IdCells, toW]
  rw [lend_split x.base x.L hoL, ← h14, ← h15]
  xrun hk
  xcallHe hpg with (⟨p, toW q, x.base + BitVec.ofNat 64 (off x.ls j), x.L.drop (off x.ls j), false⟩ : PgArgs V W)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Twin.pgLineCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PCells, IdCells, toW]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hbx, rfl, lineAt_off hLA hj, hok⟩
  case hacc =>
    refine ⟨hrL.within ?_, ?_⟩
    · rw [List.length_drop, off_toNat (by have := hLA.2.2.2; omega)]; omega
    · show PAcc V W s.regs.r15.toBitVec s.regs.r14.toBitVec (toW q)
      rw [h14, h15]; exact ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
  case hstk => exact stk_call2 hsp hstk0 hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ps_end2 h14 h15 hkept hends (by
      have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm'; xdrop_s h0)))
  case hret =>
    intro s' hres
    simp only [ConLecheX86.F2.Prove.Twin.pgLineCT]
    refine wpS_open2 (fun p' q1 hφ => ?_)
    obtain ⟨hst', hok', hacc', hgr', hkp', hidk'⟩ := hφ
    have hG : GenOK room x t j p q p' (ofW q1) :=
      ⟨hj, by rw [← line_off hLA hj]; exact hst', hok', ⟨by rw [← h14, ← h15]; exact hacc'.1, by rw [← h14]; exact hacc'.2.1, hacc'.2.2.1,
        by rw [← h14]; exact hacc'.2.2.2, hacc.2.2.2.2⟩, hgr', hkp', hidk'⟩
    have hsz' := hok'.1.ex.size
    have hle' := hok'.1.ex.le
    have hcap' := hok'.1.cap
    have hnle' := hok'.1.nm.le
    have hS' := hacc'.1.state
    have hEx' := hacc'.2.2.1.2.2
    simp only [PCells, IdCells]
    have hsub := (lineStep_ext hG.step).2.size
    have hbx' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) := by
      have hres' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j) +
          BitVec.ofNat 64 ((line (x.L.drop (off x.ls j))).length + 1) := hres
      rw [hres', line_off hLA hj, off_succ hj, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have hgn : (gNorm g).off = g.off ∧ (gNorm g).ie = g.ie ∧ (gNorm g).fn = g.fn := by unfold gNorm; split <;> exact ⟨rfl, rfl, rfl⟩
    rw [hgn.1, hgn.2.1, hgn.2.2] at hP
    have hw : BitVec.setWidth 32 (BitVec.ofNat 64 q.ids.ne) = BitVec.ofNat 32 p.exprs.size := by
      rw [hsz]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    xrun hk stops ["ps_lines__gen_n"]
    ·
      rename_i e1 e2
      have e1' : q1.ids.nn = q.ids.nn := by
        have := congrArg BitVec.toNat e1
        simp only [BitVec.toNat_ofNat] at this; have := hok.1.nm.le; omega
      xcut (.genn (j + 1) p' (ofW q1) { g with w20 := BitVec.ofNat 32 p.exprs.size, cnt := 0#64, nimg := g.nimg, pimg := g.pimg, noff := g.noff } p.exprs.size)
      · exact ⟨hG.core hLG hC0 _ _ _ _ (Or.inr ⟨e1', by simpa using e2, rfl, rfl, rfl⟩) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, CntOK.zero .., hbx', hsub, fun h => (h11 h).1, hP, rfl⟩
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ g.nimg) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ g.pimg) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ g.noff) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hT]
        unfold LoopF
        simp only [PCells, IdCells, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        rw [hw] at hm
        xsep hm
      · show 10 * (x.ls.length - (j + 1)) + 1012 < 10 * (x.ls.length - j) + 1006
        omega
    ·
      xcut (.genn (j + 1) p' (ofW q1) { g with w20 := BitVec.ofNat 32 p.exprs.size, cnt := 0#64, nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6) } p.exprs.size)
      · exact ⟨hG.core hLG hC0 _ _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, CntOK.zero .., hbx', hsub, fun h => (h11 h).1, hP, rfl⟩
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ 0#64) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ 0#64) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ 4294967290#32) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hT]
        unfold LoopF
        simp only [PCells, IdCells, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        rw [hw] at hm
        xsep hm
      · show 10 * (x.ls.length - (j + 1)) + 1012 < 10 * (x.ls.length - j) + 1006
        omega
    ·
      xcut (.genn (j + 1) p' (ofW q1) { g with w20 := BitVec.ofNat 32 p.exprs.size, cnt := 0#64, nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6) } p.exprs.size)
      · exact ⟨hG.core hLG hC0 _ _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, CntOK.zero .., hbx', hsub, fun h => (h11 h).1, hP, rfl⟩
      · rw [loopMem_rd, rdCells_gen, ← h14]
        show m ⊨ (((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ 0#64) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ 0#64) ∗
          ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ 4294967290#32) ∗ memRegion (s.regs.r14.toBitVec + 2424864#64) 8 ∗ RdT s.regs.r14.toBitVec g) ∗ _
        rw [hT]
        unfold LoopF
        simp only [PCells, IdCells, toW, ofW]
        rw [lend_split x.base x.L hoL, ← h14, ← h15]
        rw [hw] at hm
        xsep hm
      · show 10 * (x.ls.length - (j + 1)) + 1012 < 10 * (x.ls.length - j) + 1006
        omega

end ConLecheX86.F2.Prove.F1.PsLines2
