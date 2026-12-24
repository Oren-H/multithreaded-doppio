import ConLecheX86.Plain.F2.Prove.F1.PsLines4Num

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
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
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The kept first digit at `15(%rsp)`. -/
theorem lp_first {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {d1 : BitVec 8} (h : g.ie = ieW d1) : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (r + 15#64) .W8 d1 := by
  exact MemRd.of_pts8 (by simp only [LoopMem, h, ie_cells8]; xent)

set_option maxHeartbeats 4000000 in
theorem z_on {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.on j p q g c0 t0) := by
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
  have hEx := hacc.2.2.1.2.2.1
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h14l : kApp0.length = 14 := rfl
  have hA : s.regs.rbx.toBitVec + s.regs.r10.toBitVec + 14#64 = lpAt x j (14 + 9 - 8) :=
    (lpAt_r10 (c := 14) h0.rbx h10 (by omega)).trans (lpAt_eq (by omega))
  have hB : s.regs.rbx.toBitVec + s.regs.r10.toBitVec + 22#64 = lpAt x j (14 + 9) :=
    (lpAt_r10 (c := 22) h0.rbx h10 (by omega)).trans (lpAt_eq (by omega))
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + a) wd
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have rA := rd (14 + 9 - 8) .W64 _ hA (by simp only [Width.bytes]; omega)
  have kA := rk (14 + 9 - 8) 8 _ hA (by omega)
  xstep 2
  generalize s.regs.rbx.toBitVec + s.regs.r10.toBitVec + 22#64 = rdx at hB ⊢
  have rB := rd (14 + 9) .W64 _ hB (by simp only [Width.bytes]; omega)
  have kB := rk (14 + 9) 8 _ hB (by omega)
  have hC : rdx + s.regs.r10.toBitVec + 6#64 = lpAt x j (14 + 9 + 7) :=
    (lpAt_r10 (c := 6) hB h10 (by omega)).trans (lpAt_eq (by omega))
  have rC := rd (14 + 9 + 7) .W64 _ hC (by simp only [Width.bytes]; omega)
  have kC := rk (14 + 9 + 7) 8 _ hC (by omega)
  have hD : rdx + 6#64 = lpAt x j (14 + 9 + 6) := lpAt_add hB
  have rD := rd (14 + 9 + 6) .W8 _ hD (by simp only [Width.bytes]; omega)
  have kD := rk (14 + 9 + 6) 1 _ hD (by omega)
  have hE : s.regs.rbx.toBitVec + 14#64 = lpAt x j 14 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  xstep 2
  ·
    xcut (.arg j p q g c0 t0)
    · exact ⟨h0.same, hB⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hwA
  clear rA kA rC kC rD kD rB kB
  have rE := rd 14 .W8 _ hE (by simp only [Width.bytes]; omega)
  have kE := rk 14 1 _ hE (by omega)
  obtain ⟨e1, hie1, hfb⟩ := h0.last.2 rfl
  xstep 1
  clear rE kE
  have m15 := lp_first (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) hie1
  xstep 1
  clear m15
  xstep 1
  ·
    xcut (.arg j p q g c0 t0)
    · exact ⟨h0.same, hB⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hwB
  have hcolA : x.L[off x.ls j + 14 - 1]'(by omega) = 0x3A#8 := win_byte (i := 13) h0.win (by decide) (by omega)
  have hNA := (h0.last.1.hit (by omega) (Nat.le_refl 9) (o := off x.ls j + 14) (by omega) (by omega) hcolA (by
    rw [show off x.ls j + 14 + 9 - 8 = off x.ls j + (14 + 9 - 8) by omega]; exact hwA) (fun _ => by
    rw [byte_of_w8 (by omega) hwB]; exact hfb)).numAtPlain
  clear hwA hwB hcolA
  have hsA := hNA.text hNA.le (by omega)
  have hlA := bytesU_take_length hNA.le
  have hwP : Win (bytesU x.L) (off x.ls j) (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take 9)) := win_app' h0.win (win_lend hNA.le) rfl
  have hPl : (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take 9)).length = 14 + 9 := by rw [List.length_append, hlA, h14l]
  have hav : p.exprs.size - 1 < p.exprs.size := Nat.sub_lt h0.r11.1 (by decide)
  have hArg : ArgOK (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take 9)) (p.exprs.size - 1) := ⟨_, rfl, hsA⟩
  have hsi : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) = (exAt q.ids (p.exprs.size - 1)).setWidth 64 := by
    rw [h0.r11.2]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  xstep 1
  generalize BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) = si at hsi ⊢
  generalize kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take 9) = P at hwP hPl hArg
  rw [← hPl] at hB
  clear hsA hlA hNA hPl hC hD hA hE hrm rd rk h14l hie1 hfb
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hArg.nlf hwP) (show 64 ≤ 64 by omega)
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) wd
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by omega) hLA.2.2.2 ha
  have rB := rd 0 .W64 _ hB (by simp only [Width.bytes]; omega)
  have kB := rk 0 8 _ hB (by omega)
  rw [Nat.add_zero] at rB
  have hC : rdx + s.regs.r10.toBitVec + 6#64 = lpAt x j (P.length + 7) :=
    (lpAt_r10 (c := 6) hB h10 (by omega)).trans (lpAt_eq (by omega))
  have rC := rd 7 .W64 _ hC (by simp only [Width.bytes]; omega)
  have kC := rk 7 8 _ hC (by omega)
  have hD : rdx + 6#64 = lpAt x j (P.length + 6) := lpAt_add hB
  have rD := rd 6 .W8 _ hD (by simp only [Width.bytes]; omega)
  have kD := rk 6 1 _ hD (by omega)
  obtain ⟨d1, d2, hoffg, hie, hfn, hd255, hlow, hdue, -⟩ := h0.due
  have hiff := kApp1_of (L := x.L) (o := off x.ls j + P.length) (by omega) (d1 := d1) (d2 := d2)
  rw [← hfn] at hiff
  have hw := lpv_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v)
    (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have mF := hw.fn
  xstep 4
  ·
    rename_i hz
    xcut (.ffar j p q g c0 t0 P (p.exprs.size - 1))
    · exact ⟨h0.same, hArg, hwP, hav, hsi, hB⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hz
  have hK := hiff.1 hz
  have hX := tail_win (L := x.L) (o := off x.ls j + P.length + 6 + 1) (n := 8) (by omega) (Nat.le_refl 8) (by omega) (by omega) (by rw [Nat.sub_self, List.take_zero]; rfl)
  have hXe : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (P.length + 7)) x.L)) = win x.L (off x.ls j + P.length + 6 + 1 + 8 - 8) := by
    rw [show off x.ls j + (P.length + 7) = off x.ls j + P.length + 6 + 1 + 8 - 8 by omega]
  clear hz hiff mF rB kB
  xstep 1
  clear rC kC
  have mT := hw.tail
  have w1 := lp_rd hLP 2425232 8 (by decide) (by decide)
  xstep 1
  rw [hXe, hX]
  clear w1 mT
  obtain ⟨X, hXd⟩ : ∃ X, X = xw (padB 8 (x.L.drop (off x.ls j + P.length + 6 + 1))) := ⟨_, rfl⟩
  rw [← hXd]
  xstep 2
  obtain ⟨C, hcd0⟩ : ∃ C, C = BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + (P.length + 6)) x.L))) - 49#32 := ⟨_, rfl⟩
  rw [← hcd0]
  have hcd : C = BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + P.length + 6) x.L))) - 49#32 := by
    rw [hcd0, show off x.ls j + (P.length + 6) = off x.ls j + P.length + 6 by omega]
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
  have hMm : M = ConLecheX86.Prove.F1.Swar.mk (padB 8 (x.L.drop (off x.ls j + P.length + 6 + 1))) := by rw [hM, hy, hXd]; rfl
  clear hM hy
  xstep 1
  ·
    xcut (.fshort1 j p q g c0 t0 P (p.exprs.size - 1))
    · rename_i hz0
      obtain ⟨b1, b2, -⟩ := nine_first (by omega) hcd h48
      refine ⟨rfl, h0.same, ⟨hArg, hwP, hav, hsi, hB⟩, hK, ?_, ?_, ?_, ?_⟩
      · intro _
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact ⟨show 48 ≤ _ by omega, show _ ≤ 57 by omega⟩
      · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        intro e; rw [e] at b1; exact absurd b1 (by decide)
      · exact fun e => by have e' : M = 0#64 := e; rw [e'] at hz0; cases hz0
      · exact hMm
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
  obtain ⟨u, hNF, hsum⟩ := nine_num (L := x.L) (o := off x.ls j + P.length + 6) (by omega) hcd h48 hz0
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
  have hDl : 9 ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by rw [List.length_drop]; omega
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
  have mM := lp_map (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (v := u) h0.r8 (show u < q.ids.ex.cells.length by omega) hv32
  have wM := lp_mapok hEx h0.r8 (show u < q.ids.cap by omega) hv32
  xstep 1
  xrun hk stops ["ps_plain__z_ie1"]
  obtain ⟨P', hF, hwF, hlF⟩ := lp_fnok hArg hwP (hK) hNF hDl (by omega)
  xcut (.ie1 j p q g c0 t0 P' (p.exprs.size - 1) u)
  · refine ⟨h0.same, ⟨hF, hwF, hav, hvs, hsi, rfl, ?_⟩, Or.inl rfl⟩
    rw [hlF]
    exact (lpAt_add hB).trans (lpAt_eq (by omega))
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
