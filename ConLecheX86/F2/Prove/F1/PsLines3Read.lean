import ConLecheX86.F2.Prove.F1.PsLines2AppIe
import ConLecheX86.F2.Prove.F1.PsLines3Cuts
import ConLecheX86.F2.Prove.F1.PsLines3Code
import ConLecheX86.F2.Prove.F1.PsLines3Mask
import ConLecheX86.F2.Prove.F1.PsLines3Lem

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
theorem x_on {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.on j p q g c0 t0) := by
  xenter hk
  have h0 := hpre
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
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h14l : kApp0.length = 14 := rfl
  have hA : s.regs.rbx.toBitVec + s.regs.r10.toBitVec + 14#64 = lpAt x j (14 + n - 8) :=
    (lpAt_r10 (c := 14) h0.rbx h10 (by omega)).trans (lpAt_eq (by omega))
  have hB : s.regs.rbx.toBitVec + s.regs.r10.toBitVec + 22#64 = lpAt x j (14 + n) :=
    (lpAt_r10 (c := 22) h0.rbx h10 (by omega)).trans (lpAt_eq (by omega))
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + a) w
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have rA := rd (14 + n - 8) .W64 _ hA (by simp only [Width.bytes]; omega)
  have kA := rk (14 + n - 8) 8 _ hA (by omega)
  xstep 2
  generalize s.regs.rbx.toBitVec + s.regs.r10.toBitVec + 22#64 = rdx at hB ⊢
  have rB := rd (14 + n) .W64 _ hB (by simp only [Width.bytes]; omega)
  have kB := rk (14 + n) 8 _ hB (by omega)
  have hC : rdx + s.regs.r10.toBitVec + 6#64 = lpAt x j (14 + n + 6 + n - 8) :=
    (lpAt_r10 (c := 6) hB h10 (by omega)).trans (lpAt_eq (by omega))
  have rC := rd (14 + n + 6 + n - 8) .W64 _ hC (by simp only [Width.bytes]; omega)
  have kC := rk (14 + n + 6 + n - 8) 8 _ hC (by omega)
  have hD : rdx + 6#64 = lpAt x j (14 + n + 6) := lpAt_add hB
  have rD := rd (14 + n + 6) .W8 _ hD (by simp only [Width.bytes]; omega)
  have kD := rk (14 + n + 6) 1 _ hD (by omega)
  xstep 2
  ·
    xcut (.arg j p q g c0 t0)
    · exact ⟨h0.same, hB⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hwA
  have hcolA : x.L[off x.ls j + 14 - 1]'(by omega) = 0x3A#8 := win_byte (i := 13) h0.win (by decide) (by omega)
  have hNA := h0.last_hit (by omega) h8 (o := off x.ls j + 14) (by omega) (by omega) hcolA (by
    rw [show off x.ls j + 14 + n - 8 = off x.ls j + (14 + n - 8) by omega]; exact hwA)
  have hsA := hNA.text hNA.le (by omega)
  have hlA := bytesU_take_length hNA.le
  have hwP : Win (bytesU x.L) (off x.ls j) (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take n)) := win_app' h0.win (win_lend hNA.le) rfl
  have hPl : (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take n)).length = 14 + n := by rw [List.length_append, hlA, h14l]
  have hpos := h0.r11.1
  have hArg : ArgOK (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take n)) (p.exprs.size - 1) := ⟨_, rfl, hsA⟩
  have hsi : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) = (exAt q.ids (p.exprs.size - 1)).setWidth 64 := by
    rw [h0.r11.2]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  obtain ⟨d1, d2, hoffg, hie, hfn, hd255, hlow, hdue, -⟩ := h0.due
  have hiff := kApp1_of (L := x.L) (o := off x.ls j + (14 + n)) (by omega) (d1 := d1) (d2 := d2)
  rw [← hfn] at hiff
  have hw := lp_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have mF := hw.fn
  xstep 5
  ·
    rename_i hz
    xcut (.ffar j p q g c0 t0 (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take n)) (p.exprs.size - 1))
    · exact ⟨h0.same, ⟨hArg, hwP, by omega, hsi, by rw [hPl]; exact hB⟩, rfl⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hz
  have hK := hiff.1 hz
  have hX := tail_win (L := x.L) (o := off x.ls j + (14 + n) + 6) (n := n) (by omega) h8 (by omega) (by omega) (pre_fn (by omega) h8 (by omega) hK)
  have hXe : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (14 + n + 6 + n - 8)) x.L)) =
      win x.L (off x.ls j + (14 + n) + 6 + n - 8) := by
    rw [show off x.ls j + (14 + n + 6 + n - 8) = off x.ls j + (14 + n) + 6 + n - 8 by omega]
  clear hz hiff
  have hDl : n ≤ (x.L.drop (off x.ls j + (14 + n) + 6)).length := by rw [List.length_drop]; omega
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
    xcut (.slow j p q g c0 t0)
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
  have h48' := byte_ne (o := off x.ls j + (14 + n) + 6) (i := 0) (by omega) (by omega) h48
  xstep 1
  ·
    xcut (.fshort1 j p q g c0 t0 (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take n)) (p.exprs.size - 1))
    · rename_i hz0
      refine ⟨rfl, h0.same, ⟨hArg, hwP, by omega, hsi, by rw [hPl]; exact hB⟩, by rw [hPl]; exact hK, fun (h : n = 9) => absurd h (by omega), ?_, ?_, ?_⟩
      · rw [hPl, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [List.getElem_drop] at h48'
        exact h48'
      · exact fun e => by have e' : mk (padB n (x.L.drop (off x.ls j + (14 + n) + 6))) = 0#64 := e; rw [e'] at hz0; cases hz0
      · show ConLecheX86.Prove.F1.Swar.mk _ = ConLecheX86.Prove.F1.Swar.mk _
        rw [hPl, show min n 8 = n by omega, show off x.ls j + (14 + n) + 6 + n - n = off x.ls j + (14 + n) + 6 by omega]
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
  generalize hv : val (x.L.drop (off x.ls j + (14 + n) + 6)) n = v at hNF hfold ⊢
  have hv32 : v < 2 ^ 32 := Nat.lt_of_lt_of_le hNF.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show n ≤ 9 by omega)) (by decide))
  xstep 2
  ·
    xcut (.gen j p q g c0 t0)
    · exact h0.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hlt
  rw [h0.r9] at hlt
  have hvs : v < p.exprs.size := by
    have := (ult_nat (by omega)).1 hlt
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have mM := lp_map (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (v := v) h0.r8 (show v < q.ids.ex.cells.length by omega) hv32
  have h28 := h0.lt28
  have mK := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (S := s.regs.r8.toBitVec) (idx := BitVec.ofNat 64 v) (v := v) h0.r8 h0.xlen rfl (show v < q.ids.xl by have := h0.bigx; omega)
  have wK := RdOK.of_wr (lp_exmok (S := s.regs.r8.toBitVec) (idx := BitVec.ofNat 64 v) (v := v) (acc_xm hacc) h0.r8 h0.xlen rfl (by have := h0.bigx; omega))
  have wM := lp_mapok hEx h0.r8 (show v < q.ids.cap by omega) hv32
  xstep 1
  clear mK wK
  xstep 1
  xrun hk stops ["ps_lines__x_ie1"]
  obtain ⟨P', hF, hwF, hlF⟩ := lp_fnok hArg hwP (by rw [hPl]; exact hK) (by rw [hPl]; exact hNF) (by rw [hPl]; exact hDl) (by omega)
  xcut (.ie1 j p q g c0 t0 P' (p.exprs.size - 1) v)
  · refine ⟨h0.same, ⟨hF, hwF, by omega, hvs, hsi, rfl, ?_⟩, Or.inl ⟨rfl, _, rfl, h0.cov_at hvs⟩⟩
    rw [hlF, hPl]
    exact (lpAt_add hB).trans (lpAt_eq (by omega))
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2
