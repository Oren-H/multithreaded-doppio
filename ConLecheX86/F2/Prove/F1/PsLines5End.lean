import ConLecheX86.F2.Prove.F1.PsLines3Line
import ConLecheX86.F2.Prove.F1.PsLines3ExitZ
import ConLecheX86.F2.Prove.F1.PsLines3Mask

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_head win_join lineInv_in win_prefix win_ovl_ie win_lend win_app'
  bytesU_take_length nlf_bytesU nat_in_line rd_at_off)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length lf_not_mem_digitsN intText_digitsN)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
/-- **Another line behind this one, or a last id that is not the younger child**: the line's end, then the first form's maker. -/
theorem z_finold {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
    (hmk : AppMkH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.finold j p q g c0 t0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcov, hwD⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, -, -, -⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hS := hacc.1.state
  have hX := acc_xm hacc
  rw [← h14] at hS
  have h9 := h0.r9
  have htw := top_w h0.top
  have h10 := h0.r10n (by omega) (by omega)
  have hln := h0.ln (by omega) (by omega) hwP hFn.nlf
  obtain ⟨d1, d2, -, -, -, -, -, hdue, -⟩ := h0.due
  have hlow : 10 ^ (9 - 1) ≤ p.exprs.size ∧ p.exprs.size < 10 ^ 9 := by
    cases hdue with
    | img _ _ h1 h2 _ => exact ⟨h1, h2⟩
    | dead h => omega
  have hI := digitsN_tx (n := 9) (v := p.exprs.size) (by omega) (by omega) hlow.1 hlow.2
  have hl := digitsN_length 9 p.exprs.size
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have hA : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 29#64 = lpAt x j (P.length + (9 + 29 - 22)) := ie_adr (c := 29) hdx h10 (by omega) (by omega)
  have hB : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + (9 + 31 - 22)) := ie_adr (c := 31) hdx h10 (by omega) (by omega)
  have rA := rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
    (off x.ls j + (P.length + (9 + 29 - 22))) .W16 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hA
  have kA := rd_at_off (n := 2) hrL (o := off x.ls j + (P.length + (9 + 29 - 22))) (by omega) hLA.2.2.2 hA
  xstep 2
  clear rA kA
  xstep 1
  ·
    xcut (.out j p q g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcov.1, hcov.2⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i h3
  have hwI : Win (bytesU x.L) (off x.ls j) (P ++ kIe ++ digitsN 9 p.exprs.size) := by
    rw [List.append_assoc]; exact win_app' hwP hwD rfl
  have hPl : (P ++ kIe ++ digitsN 9 p.exprs.size).length = P.length + (9 + 29 - 22) := by
    rw [List.length_append, List.length_append, hl, show kIe.length = 7 from rfl]
  have hw2 : Win (bytesU x.L) (off x.ls j + (P ++ kIe ++ digitsN 9 p.exprs.size).length) (kEnd1 ++ [10]) := by
    rw [hPl]; exact win_cmp (w := .W16) (n := 2) (by omega) rfl rfl h3 (by decide)
  have hwE : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ digitsN 9 p.exprs.size ++ kEnd1) ++ [10]) := by
    rw [List.append_assoc (P ++ kIe ++ digitsN 9 p.exprs.size)]; exact win_app' hwI hw2 rfl
  obtain ⟨hst, hoffn, hl12, hl192, -⟩ := appStep (room := room) hLA h0.lt hFn hFn.nlf (by omega) (by omega) hI hwE
  have m0 := lp_exm (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) h0.r8 h0.xlen h9 h0.bigx
  have k0 := RdOK.of_wr (lp_exmok hX h0.r8 h0.xlen h9 h0.bigx)
  xstep 1
  clear m0 k0
  rw [← hsz] at h9
  simp only [LoopMem, RdCells, MkCells, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__app_mk"]
  refine exit_end fun m hm => hmk { g with macc := lpM p q } a f _ ((h0.setAcc (lpM p q)).core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) h0.lt hst ⟨hl12, hl192⟩ hav hfv hsi hdi hcov ?_ hln.regs.2.2.2.mid
    h0.cnt0 (lp_memw hwv (by simp only [LoopMem, RdCells, MkCells, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))
  show s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = _
  rw [hB, lpAt, hoffn, hl]
  congr 2

end ConLecheX86.F2.Prove.F1.PsLines2
