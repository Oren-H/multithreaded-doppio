import ConLecheX86.F2.Prove.F1.PsLines3Read
import ConLecheX86.F2.Prove.F1.PsLines3Exit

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
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
/-- The function, when it is another id than the last. -/
theorem x_fnum2 {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (P : List UInt8) (a : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.fnum2 j p q g c0 t0 P a) := by
  xenter hk
  obtain ⟨h0, ⟨hArg, hwP, hav, hsi, hB⟩, k0, hrcx, hca⟩ := hpre
  have hXm := acc_xm h0.core.2.2.2.2.2.2.2.2.2.2.1
  have m0 := lp_exm_wr (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    h0.r8 h0.xlen h0.r9 h0.bigx (BitVec.setWidth 32 s.regs.rcx.toBitVec)
  have w0 := lp_exmok hXm h0.r8 h0.xlen h0.r9 h0.bigx
  xstep 2
  clear m0 w0 hXm
  rw [show BitVec.setWidth 32 s.regs.rcx.toBitVec = k0 by rw [hrcx]; exact BitVec.setWidth_setWidth_of_le k0 (by decide)]
  replace hca : LpCov p (q.ahead p.exprs.size k0) (lpM p (q.ahead p.exprs.size k0)) a := by rw [lpM_ahead h0.xlen h0.bigx]; exact hca
  replace h0 := h0.ahead k0
  replace hsi : s.regs.rsi.toBitVec = (exAt (q.ahead p.exprs.size k0).ids a).setWidth 64 := hsi
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = q.ahead p.exprs.size k0 := ⟨_, rfl⟩
  rw [show (qSt q c0 t0).ahead p.exprs.size k0 = qSt q1 c0 t0 by rw [hq1]; rfl]
  rw [← hq1] at h0 hca hsi
  clear hq1 hrcx
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have hEx := acc_ex hacc
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hArg.nlf hwP) (show 64 ≤ 64 by omega)
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q1 c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) w
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by omega) hLA.2.2.2 ha
  have rB := rd 0 .W64 _ hB (by simp only [Width.bytes]; omega)
  have kB := rk 0 8 _ hB (by omega)
  rw [Nat.add_zero] at rB
  have hC : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 6#64 = lpAt x j (P.length + (6 + n - 8)) :=
    (lpAt_r10 (c := 6) hB h10 (by omega)).trans (lpAt_eq (by omega))
  have rC := rd (6 + n - 8) .W64 _ hC (by simp only [Width.bytes]; omega)
  have kC := rk (6 + n - 8) 8 _ hC (by omega)
  have hD : s.regs.rdx.toBitVec + 6#64 = lpAt x j (P.length + 6) := lpAt_add hB
  have rD := rd 6 .W8 _ hD (by simp only [Width.bytes]; omega)
  have kD := rk 6 1 _ hD (by omega)
  obtain ⟨d1, d2, hoffg, hie, hfn, hd255, hlow, hdue, -⟩ := h0.due
  have hiff := kApp1_of (L := x.L) (o := off x.ls j + P.length) (by omega) (d1 := d1) (d2 := d2)
  rw [← hfn] at hiff
  have hw := lp_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q1 c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have mF := hw.fn
  xstep 4
  ·
    rename_i hz
    xcut (.ffar2 j p q1 g c0 t0 P a)
    · exact ⟨h0.same, ⟨hArg, hwP, hav, hsi, hB⟩, hca⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hz
  have hK := hiff.1 hz
  have hX := tail_win (L := x.L) (o := off x.ls j + P.length + 6) (n := n) (by omega) h8 (by omega) (by omega) (pre_fn (by omega) h8 (by omega) hK)
  have hXe : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (P.length + (6 + n - 8))) x.L)) =
      win x.L (off x.ls j + P.length + 6 + n - 8) := by
    rw [show off x.ls j + (P.length + (6 + n - 8)) = off x.ls j + P.length + 6 + n - 8 by omega]
  clear hz hiff
  have hDl : n ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by rw [List.length_drop]; omega
  clear mF rB kB
  xstep 1
  clear rC kC
  have mT := hw.tail
  have w1 := lp_rd hLP 2425120 8 (by decide) (by decide)
  xstep 1
  rw [hXe, hX]
  clear w1 mT
  xstep 2
  ·
    xcut (.slow j p q1 g c0 t0)
    · exact h0.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i h48
  clear rD kD
  have m76 := hw.w76
  have w2 := lp_rd hLP 2425128 8 (by decide) (by decide)
  xstep 1
  clear w2 m76
  xstep 2
  have m80 := hw.w80
  have w3 := lp_rd hLP 2425136 8 (by decide) (by decide)
  xstep 1
  clear w3 m80
  rw [← mk.eq_1]
  have h48' := byte_ne (o := off x.ls j + P.length + 6) (i := 0) (by omega) (by omega) h48
  xstep 1
  ·
    xcut (.fshort2 j p q1 g c0 t0 P a)
    · rename_i hz0
      refine ⟨h0.same, ⟨hArg, hwP, hav, hsi, hB⟩, hca, hK, fun (h : n = 9) => absurd h (by omega), ?_, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [List.getElem_drop] at h48'
        exact h48'
      · exact fun e => by have e' : mk (padB n (x.L.drop (off x.ls j + P.length + 6))) = 0#64 := e; rw [e'] at hz0; cases hz0
      · show ConLecheX86.Prove.F1.Swar.mk _ = ConLecheX86.Prove.F1.Swar.mk _
        rw [show min n 8 = n by omega, show off x.ls j + P.length + 6 + n - n = off x.ls j + P.length + 6 by omega]
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hz0
  obtain ⟨hNF, hfold⟩ := tail_full (by omega) h8 hDl hz0 h48'
  xstep 2
  have m1 := hw.m1
  have w4 := lp_rd hLP 2425144 8 (by decide) (by decide)
  xstep 1
  clear w4 m1
  xstep 2
  have m2 := hw.m2
  have w5 := lp_rd hLP 2425152 8 (by decide) (by decide)
  xstep 1
  clear w5 m2
  have m3 := hw.m3
  have w6 := lp_rd hLP 2425160 8 (by decide) (by decide)
  xstep 1
  clear w6 m3
  xstep 1
  rw [← ConLecheX86.Prove.F1.Swar.fold.eq_1, hfold]
  generalize hv : val (x.L.drop (off x.ls j + P.length + 6)) n = v at hNF hfold ⊢
  have hv32 : v < 2 ^ 32 := Nat.lt_of_lt_of_le hNF.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show n ≤ 9 by omega)) (by decide))
  xstep 2
  ·
    xcut (.gen j p q1 g c0 t0)
    · exact h0.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hlt
  rw [h0.r9] at hlt
  have hvs : v < p.exprs.size := by
    have := (ult_nat (by omega)).1 hlt
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have mM := lp_map (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q1 c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (v := v) h0.r8 (show v < q1.ids.ex.cells.length by omega) hv32
  have wM := lp_mapok hEx h0.r8 (show v < q1.ids.cap by omega) hv32
  have h28 := h0.lt28
  have mK := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q1 c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (S := s.regs.r8.toBitVec) (idx := BitVec.ofNat 64 v) (v := v) h0.r8 h0.xlen rfl (show v < q1.ids.xl by have := h0.bigx; omega)
  have wK := RdOK.of_wr (lp_exmok (S := s.regs.r8.toBitVec) (idx := BitVec.ofNat 64 v) (v := v) (acc_xm hacc) h0.r8 h0.xlen rfl (by have := h0.bigx; omega))
  xstep 1
  clear mK wK
  xstep 1
  xrun hk stops ["ps_lines__x_ie2"]
  obtain ⟨P', hF, hwF, hlF⟩ := lp_fnok hArg hwP (hK) hNF hDl (by omega)
  xcut (.ie2 j p q1 g c0 t0 P' a v)
  · refine ⟨h0.same, ⟨hF, hwF, hav, hvs, hsi, rfl, ?_⟩, hca, _, rfl, h0.cov_at hvs⟩
    rw [hlF]
    exact (lpAt_add hB).trans (lpAt_eq (by omega))
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2
