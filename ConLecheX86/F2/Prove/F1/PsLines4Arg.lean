import ConLecheX86.F2.Prove.F1.PsLines3Mask
import ConLecheX86.F2.Prove.F1.PsLines4Num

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

/-- The function is the last id by its image and the kept text, nine digits. -/
theorem LpSt.fn_last9 {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpSt LG room dc x t 9 j p q g s)
    {P : List UInt8} {a : Nat} (hA : ArgOK P a) (hW : Win (bytesU x.L) (off x.ls j) P)
    (hrm : off x.ls j + P.length + 64 ≤ x.L.length)
    (hf : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (off x.ls j + P.length) = g.fn)
    (hw : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (off x.ls j + P.length + 6 + 9 - 8) = s.regs.r12.toBitVec) :
    (∃ P', FnOK P' a (p.exprs.size - 1) ∧ Win (bytesU x.L) (off x.ls j) P' ∧ P'.length = P.length + 6 + 9) ∧ p.exprs.size - 1 < p.exprs.size ∧
      BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) = (exAt q.ids (p.exprs.size - 1)).setWidth 64 := by
  obtain ⟨d1, d2, -, hie, hfn, -, -, -, -⟩ := h.due
  obtain ⟨e1, hie1, hfb⟩ := h.last.2 rfl
  have hK : Win (bytesU x.L) (off x.ls j + P.length) kApp1 := (kApp1_of (d1 := d1) (d2 := d2) (by omega)).1 (by
    rw [hf, hfn, BitVec.xor_self]; rfl)
  have hc : x.L[off x.ls j + P.length + 6 - 1]'(by omega) = 0x3A#8 := win_byte (i := 5) hK (by decide) (by omega)
  have hd1 : x.L[off x.ls j + P.length + 6]'(by omega) = first9 (p.exprs.size - 1) := by
    have h1 := byteAt_win (L := x.L) (i := off x.ls j + P.length) (k := 6) (by decide) (by omega)
    have h2 : byteAt (fnW d1 d2) 6 = d1.toNat := byteAt_wob rfl (by decide)
    rw [hf, hfn, h2] at h1
    rw [← hfb, ← ieW_inj (hie.symm.trans hie1)]
    exact (BitVec.eq_of_toNat_eq h1).symm
  have hN := (h.last.1.hit (by omega) (Nat.le_refl 9) (o := off x.ls j + P.length + 6) (by omega) (by omega) hc hw (fun _ => hd1)).numAt
  refine ⟨lp_fnok hA hW hK hN hN.le (by omega), Nat.sub_lt h.r11.1 (by decide), ?_⟩
  rw [h.r11.2]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

set_option maxHeartbeats 4000000 in
/-- An argument that is not the last id: of as many digits as the ids it is read here. -/
theorem z_arg {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.arg j p q g c0 t0) := by
  xenter hk
  obtain ⟨h0, hB⟩ := hpre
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
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + a) wd
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have hA : s.regs.rbx.toBitVec + s.regs.r10.toBitVec + 14#64 = lpAt x j (14 + 9 - 8) :=
    (lpAt_r10 (c := 14) h0.rbx h10 (by omega)).trans (lpAt_eq (by omega))
  have rB := rd (14 + 9) .W8 _ hB (by simp only [Width.bytes]; omega)
  have kB := rk (14 + 9) 1 _ hB (by omega)
  have hw := lpv_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v)
    (S := s.regs.r14.toBitVec) (congrArg _ h14)
  xstep 2
  clear rB kB
  xstep 1
  ·
    xcut (.tab j p q g c0 t0)
    · exact h0.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i h44
  clear h44
  have rC := rd (14 + 9 - 8) .W64 _ hA (by simp only [Width.bytes]; omega)
  have kC := rk (14 + 9 - 8) 8 _ hA (by omega)
  have hD : s.regs.rbx.toBitVec + 14#64 = lpAt x j 14 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have rD := rd 14 .W8 _ hD (by simp only [Width.bytes]; omega)
  have kD := rk 14 1 _ hD (by omega)
  have hX := tail_win (L := x.L) (o := off x.ls j + 14 + 1) (n := 8) (by omega) (Nat.le_refl 8) (by omega) (by omega) (by rw [Nat.sub_self, List.take_zero]; rfl)
  have hXe : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (14 + 9 - 8)) x.L)) = win x.L (off x.ls j + 14 + 1 + 8 - 8) :=
    congrArg (win x.L) (by omega)
  xstep 1
  clear rC kC
  have mT := hw.tail
  have w1 := lp_rd hLP 2425232 8 (by decide) (by decide)
  xstep 1
  rw [hXe, hX]
  clear w1 mT
  obtain ⟨X, hXd⟩ : ∃ X, X = xw (padB 8 (x.L.drop (off x.ls j + 14 + 1))) := ⟨_, rfl⟩
  rw [← hXd]
  xstep 2
  obtain ⟨C, hcd0⟩ : ∃ C, C = BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 14) x.L))) - 49#32 := ⟨_, rfl⟩
  rw [← hcd0]
  have hcd : C = BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 14) x.L))) - 49#32 := by
    exact hcd0
  clear hcd0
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
  obtain ⟨y, hy⟩ : ∃ y, y = (X + 8536140394893047414#64 ||| X) := ⟨_, rfl⟩
  rw [← hy]
  have m80 := hw.w80
  have w3 := lp_rd hLP 2425136 8 (by decide) (by decide)
  xstep 1
  clear w3 m80
  obtain ⟨M, hM⟩ : ∃ M, M = y &&& 9259542123273814144#64 := ⟨_, rfl⟩
  rw [← hM]
  have hMm : M = ConLecheX86.Prove.F1.Swar.mk (padB 8 (x.L.drop (off x.ls j + 14 + 1))) := by rw [hM, hy, hXd]; rfl
  clear hM hy
  xstep 1
  ·
    xcut (.tab j p q g c0 t0)
    · exact h0.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hz0
  rw [hMm] at hz0
  clear hMm
  xstep 2
  obtain ⟨y1, hy1⟩ : ∃ y, y = (X * 2561#64) >>> 8 := ⟨_, rfl⟩
  rw [← hy1]
  have m1 := hw.m1
  have w4 := lp_rd hLP 2425144 8 (by decide) (by decide)
  xstep 1
  clear w4 m1
  xstep 2
  obtain ⟨y2, hy2⟩ : ∃ y, y = ((y1 &&& 71777214294589695#64) * 6553601#64) >>> 16 := ⟨_, rfl⟩
  rw [← hy2]
  have m2 := hw.m2
  have w5 := lp_rd hLP 2425152 8 (by decide) (by decide)
  xstep 1
  clear w5 m2
  have m3 := hw.m3
  have w6 := lp_rd hLP 2425160 8 (by decide) (by decide)
  xstep 1
  clear w6 m3
  xstep 1
  obtain ⟨F, hFd⟩ : ∃ F, F = ((y2 &&& 281470681808895#64) * 42949672960001#64) >>> 32 := ⟨_, rfl⟩
  rw [← hFd]
  obtain ⟨u, hNF, hsum⟩ := nine_num (L := x.L) (o := off x.ls j + 14) (by omega) hcd h48 hz0
  obtain ⟨hF8, hu⟩ := hsum F (by rw [hFd, hy2, hy1, hXd]; rfl)
  clear hFd hy2 hy1 hXd hX hXe hz0
  xstep 1
  obtain ⟨A, hAd⟩ : ∃ A, A = C * 100000000#32 := ⟨_, rfl⟩
  rw [← hAd]
  xstep 1
  have hs9 := nine_sum h48 hF8 hu
  rw [← hAd] at hs9
  rw [hs9]
  clear hs9 hAd
  clear hu hF8 hsum
  have hDl : 9 ≤ (x.L.drop (off x.ls j + 14)).length := by rw [List.length_drop]; omega
  have hv32 : u < 2 ^ 32 := Nat.lt_of_lt_of_le hNF.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_refl 9)) (by decide))
  xstep 2
  ·
    xcut (.gen j p q g c0 t0)
    · exact h0.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hlt
  rw [h0.r9] at hlt
  have hvs : u < p.exprs.size := by
    have := (ult_nat (by omega)).1 hlt
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have h28 := h0.lt28
  have hNA := acc_xm hacc
  have mE := lp_exm (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (S := s.regs.r8.toBitVec) (v := u) h0.r8 h0.xlen rfl (show u < q.ids.xl by have := h0.bigx; omega)
  have wE := X86WP.RdOK.of_wr (lp_exmok (S := s.regs.r8.toBitVec) (v := u) hNA h0.r8 h0.xlen rfl (by have := h0.bigx; omega))
  xstep 1
  clear mE wE hNA
  have mM := lp_map (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (v := u) h0.r8 (show u < q.ids.ex.cells.length by omega) hv32
  have wM := lp_mapok hEx h0.r8 (show u < q.ids.cap by omega) hv32
  clear hw
  xstep 1
  clear mM wM
  have hsA := hNF.text hDl (by omega)
  have hlA := bytesU_take_length hDl
  have hwP : Win (bytesU x.L) (off x.ls j) (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take 9)) := win_app' h0.win (win_lend hDl) rfl
  have hPl : (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take 9)).length = 14 + 9 := by rw [List.length_append, hlA, h14l]
  have hArg : ArgOK (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take 9)) u := ⟨_, rfl, hsA⟩
  have hC2 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 6#64 = lpAt x j (14 + 9 + 6 + 9 - 8) :=
    (lpAt_r10 (c := 6) hB h10 (by omega)).trans (lpAt_eq (by omega))
  have r2 := rd (14 + 9 + 6 + 9 - 8) .W64 _ hC2 (by simp only [Width.bytes]; omega)
  have k2 := rk (14 + 9 + 6 + 9 - 8) 8 _ hC2 (by omega)
  xstep 2
  ·
    xcut (.fnum2 j p q g c0 t0 (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take 9)) u)
    · exact ⟨h0.same, ⟨hArg, hwP, hvs, rfl, by rw [hPl]; exact hB⟩, _, rfl, h0.cov_at hvs⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc2
  clear r2 k2
  have r3 := rd (14 + 9) .W64 _ hB (by simp only [Width.bytes]; omega)
  have k3 := rk (14 + 9) 8 _ hB (by omega)
  have mF := (lpv_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v)
    (S := s.regs.r14.toBitVec) (congrArg _ h14)).fn
  xstep 3
  · xcut (.fnum2 j p q g c0 t0 (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take 9)) u)
    · exact ⟨h0.same, ⟨hArg, hwP, hvs, rfl, by rw [hPl]; exact hB⟩, _, rfl, h0.cov_at hvs⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc3
  obtain ⟨⟨P', hF, hwF, hlF⟩, hl1, hl2⟩ := h0.fn_last9 hArg hwP (in_bytes hLA h0.lt (win_prefix hLA h0.lt hArg.nlf hwP) (show 64 ≤ 64 by omega)) (by rw [hPl]; exact hc3) (by
    rw [hPl, show off x.ls j + (14 + 9) + 6 + 9 - 8 = off x.ls j + (14 + 9 + 6 + 9 - 8) by omega]; exact hc2)
  xrun hk
  xcut (.ie1 j p q g c0 t0 P' u (p.exprs.size - 1))
  · refine ⟨h0.same, ⟨hF, hwF, hvs, hl1, rfl, hl2, ?_⟩, Or.inr ⟨rfl, _, rfl, h0.cov_at hvs⟩⟩
    rw [hlF, hPl]
    exact (lpAt_add hB).trans (lpAt_eq (by omega))
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2
