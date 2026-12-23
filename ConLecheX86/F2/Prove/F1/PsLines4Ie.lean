import ConLecheX86.F2.Prove.F1.PsLines3Ie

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

/-- `}\n{"app"` among the loop's words. -/
theorem lpv_app {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r S v : BitVec 64} {w : BitVec 32} (hS : S = t.regs.r14.toBitVec) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) (S + 2425168#64) .W64 2481606957173770877#64 := by
  subst hS
  exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)

/-- `:{"arg":` among them. -/
theorem lpv_arg {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r S v : BitVec 64} {w : BitVec 32} (hS : S = t.regs.r14.toBitVec) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) (S + 2425176#64) .W64 4189024344361564986#64 := by
  subst hS
  exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)

set_option maxHeartbeats 4000000 in
/-- The due id behind the function, the next line's head: the line is whole. -/
theorem z_ie2 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
    (P : List UInt8) (a f : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.ie2 j p q g c0 P a f) := by
  xenter hk
  obtain ⟨h0, hFn, hwP, hav, hfv, hsi, hdi, hdx⟩ := hpre
  obtain ⟨hsp, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have hEx := hacc.2.2.1.2.2
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) wd
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by omega) hLA.2.2.2 ha
  have hA0 := ie_adr0 hdx h10
  have hA1 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 21#64 = lpAt x j (P.length + (9 - 1)) :=
    (ie_adr (c := 21) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA2 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 29#64 = lpAt x j (P.length + (7 + 9)) :=
    (ie_adr (c := 29) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA3 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 37#64 = lpAt x j (P.length + (7 + 9 + 8)) :=
    (ie_adr (c := 37) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA4 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + 9 + 9) :=
    (ie_adr (c := 31) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have r0 := rd 0 .W64 _ hA0 (by simp only [Width.bytes]; omega)
  have k0 := rk 0 8 _ hA0 (by omega)
  rw [Nat.add_zero] at r0
  xstep 2
  clear r0 k0
  xstep 1
  ·
    xcut (.out j p q g c0 P a f)
    · exact ⟨h0.same, hFn, hwP, hav, hfv, hsi, hdi, hdx⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc1
  have r1 := rd (9 - 1) .W64 _ hA1 (by simp only [Width.bytes]; omega)
  have k1 := rk (9 - 1) 8 _ hA1 (by omega)
  xstep 1
  clear r1 k1
  xstep 1
  ·
    xcut (.out j p q g c0 P a f)
    · exact ⟨h0.same, hFn, hwP, hav, hfv, hsi, hdi, hdx⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc2
  have hie : g.ie = s.regs.rbp.toBitVec := hbp.symm
  obtain ⟨hw7, hN⟩ := h0.due_hit (o := off x.ls j + P.length) (by omega) (by omega) (by omega) (hc1.trans hbp) (by
    rw [show off x.ls j + P.length + (9 - 1) = off x.ls j + (P.length + (9 - 1)) by omega]; exact hc2)
  clear hc1 hc2
  have hDl : 9 ≤ (x.L.drop (off x.ls j + P.length + 7)).length := by rw [List.length_drop]; omega
  have r2 := rd (7 + 9) .W64 _ hA2 (by simp only [Width.bytes]; omega)
  have k2 := rk (7 + 9) 8 _ hA2 (by omega)
  xstep 1
  clear r2 k2
  have m1 := lpv_app (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qNe q c0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v) (congrArg _ h14)
  have w1 := lp_rd hLP 2425168 8 (by decide) (by decide)
  xstep 1
  clear m1 w1
  have hEnd : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN 9 p.exprs.size) := by
    rw [← hN.bytes]; exact win_app' hw7 (win_lend hDl) rfl
  xstep 1
  ·
    xcut (.fin j p q g c0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hEnd⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc3
  have r3 := rd (7 + 9 + 8) .W64 _ hA3 (by simp only [Width.bytes]; omega)
  have k3 := rk (7 + 9 + 8) 8 _ hA3 (by omega)
  xstep 1
  clear r3 k3
  have m2 := lpv_arg (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qNe q c0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v) (congrArg _ h14)
  have w2 := lp_rd hLP 2425176 8 (by decide) (by decide)
  xstep 1
  clear m2 w2
  xstep 1
  · xcut (.fin j p q g c0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hEnd⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc4
  obtain ⟨hstep, hlen, hnext, hoff⟩ := h0.line (by omega) hFn hwP hav hfv (by omega) hw7 hN (by
    rw [show off x.ls j + P.length + 7 + 9 = off x.ls j + (P.length + (7 + 9)) by omega]; exact hc3) (by
    rw [show off x.ls j + P.length + 7 + 9 + 8 = off x.ls j + (P.length + (7 + 9 + 8)) by omega]; exact hc4)
  have hbx : lpAt x j (P.length + 9 + 9) = lpAt x (j + 1) 0 := by
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2 <;> omega
  xrun hk stops ["ps_lines__z_any"]
  xcut (.any j p q g c0 a f)
  · exact ⟨⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hsi, hdi, hA4.trans hbx, h0.r10, h0.due, h0.low, h0.cnt⟩, h0.r9, h0.r8⟩
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

set_option maxHeartbeats 4000000 in
/-- The same when one of the two children is the last id: if its node is the arena's last, the new node is made at the top. -/
theorem z_ie1 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
    (P : List UInt8) (a f : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.ie1 j p q g c0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hone⟩ := hpre
  obtain ⟨hsp, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have hEx := hacc.2.2.1.2.2
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) wd
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by omega) hLA.2.2.2 ha
  have hA0 := ie_adr0 hdx h10
  have hA1 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 21#64 = lpAt x j (P.length + (9 - 1)) :=
    (ie_adr (c := 21) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA2 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 29#64 = lpAt x j (P.length + (7 + 9)) :=
    (ie_adr (c := 29) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA3 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 37#64 = lpAt x j (P.length + (7 + 9 + 8)) :=
    (ie_adr (c := 37) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA4 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + 9 + 9) :=
    (ie_adr (c := 31) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have r0 := rd 0 .W64 _ hA0 (by simp only [Width.bytes]; omega)
  have k0 := rk 0 8 _ hA0 (by omega)
  rw [Nat.add_zero] at r0
  xstep 2
  clear r0 k0
  xstep 1
  ·
    xcut (.out j p q g c0 P a f)
    · exact ⟨h0.same, hFn, hwP, hav, hfv, hsi, hdi, hdx⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc1
  have r1 := rd (9 - 1) .W64 _ hA1 (by simp only [Width.bytes]; omega)
  have k1 := rk (9 - 1) 8 _ hA1 (by omega)
  xstep 1
  clear r1 k1
  xstep 1
  ·
    xcut (.out j p q g c0 P a f)
    · exact ⟨h0.same, hFn, hwP, hav, hfv, hsi, hdi, hdx⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc2
  have hie : g.ie = s.regs.rbp.toBitVec := hbp.symm
  obtain ⟨hw7, hN⟩ := h0.due_hit (o := off x.ls j + P.length) (by omega) (by omega) (by omega) (hc1.trans hbp) (by
    rw [show off x.ls j + P.length + (9 - 1) = off x.ls j + (P.length + (9 - 1)) by omega]; exact hc2)
  clear hc1 hc2
  have hDl : 9 ≤ (x.L.drop (off x.ls j + P.length + 7)).length := by rw [List.length_drop]; omega
  have r2 := rd (7 + 9) .W64 _ hA2 (by simp only [Width.bytes]; omega)
  have k2 := rk (7 + 9) 8 _ hA2 (by omega)
  xstep 1
  clear r2 k2
  have m1 := lpv_app (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qNe q c0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v) (congrArg _ h14)
  have w1 := lp_rd hLP 2425168 8 (by decide) (by decide)
  xstep 1
  clear m1 w1
  have hEnd : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN 9 p.exprs.size) := by
    rw [← hN.bytes]; exact win_app' hw7 (win_lend hDl) rfl
  xstep 1
  ·
    xcut (.fin j p q g c0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hEnd⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc3
  have r3 := rd (7 + 9 + 8) .W64 _ hA3 (by simp only [Width.bytes]; omega)
  have k3 := rk (7 + 9 + 8) 8 _ hA3 (by omega)
  xstep 1
  clear r3 k3
  have m2 := lpv_arg (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qNe q c0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v) (congrArg _ h14)
  have w2 := lp_rd hLP 2425176 8 (by decide) (by decide)
  xstep 1
  clear m2 w2
  xstep 1
  · xcut (.fin j p q g c0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hEnd⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc4
  obtain ⟨hstep, hlen, hnext, hoff⟩ := h0.line (by omega) hFn hwP hav hfv (by omega) hw7 hN (by
    rw [show off x.ls j + P.length + 7 + 9 = off x.ls j + (P.length + (7 + 9)) by omega]; exact hc3) (by
    rw [show off x.ls j + P.length + 7 + 9 + 8 = off x.ls j + (P.length + (7 + 9 + 8)) by omega]; exact hc4)
  have hbx : lpAt x j (P.length + 9 + 9) = lpAt x (j + 1) 0 := by
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2 <;> omega
  have hF := (show LpLine LG room dc x t 9 j p q g a f { s with regs := { s.regs with rbx := ⟨lpAt x (j + 1) 0⟩ } } from
    ⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hsi, hdi, rfl, h0.r10, h0.due, h0.low, h0.cnt⟩).lnF
  have h9 := h0.r9
  have h8' := h0.r8
  have hr11 := h0.r11.2
  have hfd := hF.fd
  have had := hF.ad
  have hrdx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x (j + 1) 0 := hA4.trans hbx
  have htop64 : q.img.top < 2 ^ 64 := by
    have h1 := hio.st.limit
    have h2 := hio.st.wf2.cap_le
    have h3 := hF.arena
    omega
  have hWp := PLift.up hLP
  clear hLP hA0 hA1 hA2 hA3 rd rk hEnd
  have hrT : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + 72#64) .W64 (BitVec.ofNat 64 q.img.top) := by
    refine MemRd.of_pts64 (F := LoopFr dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q c0).vi (qNe q c0).ids (qNe q c0).wi g s.regs.rsp.toBitVec ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec q.img.us) ∗ ((s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 q.img.limit) ∗
        ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (q.img.limit - 3)) ∗ HotCellsApp2 s.regs.r14.toBitVec q.img.tapp ∗
        HotCellsLam2 s.regs.r14.toBitVec q.img.tlam ∗ HotCellsPi2 s.regs.r14.toBitVec q.img.tpi) ?_
    rw [loopMem_store, ← h14, ← h15]; simp only [StoreCells2]; xent
  xstep 1
  rw [hrdx]
  xstep 3
  ·
    xcut (.any j p q g c0 a f)
    · exact ⟨⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hsi, hdi, rfl, h0.r10, h0.due, h0.low, h0.cnt⟩, h9, h8'⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i heq
  have w1 : X86WP.RdOK (s.regs.r14.toBitVec + 2425096#64) 8 := lp_rd hWp.down 2425096 8 (by decide) (by decide)
  have w2 : X86WP.RdOK (s.regs.r14.toBitVec + 2425104#64) 8 := lp_rd hWp.down 2425104 8 (by decide) (by decide)
  have hax : (s.regs.r11.toBitVec + 3#64).toNat = q.img.top := by
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop64]
  have hl3 : (exAt q.ids (p.exprs.size - 1)).toNat + 3 = q.img.top := by
    rw [hr11, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hax
    have := (exAt q.ids (p.exprs.size - 1)).isLt; omega
  have hkf := kid_top hio.st hfd
  have hka := kid_top hio.st had
  have hmx : max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 = q.img.top := by
    rcases hone with h | h
    · rw [← h] at hl3; omega
    · rw [← h] at hl3; omega
  refine lnode_wpS (nd := 9) hLG hV (hF.same) (by omega) h8' h9 hax hmx w1 ?_
  clear w1 hrT
  intro s' p' q' hrsp hr14 hon hwr
  rw [← hr14] at w2
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q' c0) g s.regs.rsp.toBitVec))
      (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hr14, h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q' c0) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q' c0) g r) m := by
    intro r m e hm; subst e; exact hm
  have hjn := hnext.1
  xrun hk stops ["ps_lines__z_on", "ps_lines__z_wrap"]
  · rename_i hu
    have hon := hon hu
    xcut (.on (j + 1) p' q' g c0)
    · exact ⟨hon.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hon.lt, hon.win, hon.rbx, hon.r8, hon.r9, hon.r10, hon.r11, hon.due, hon.last, hon.low, hon.cnt⟩
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 20 < (2 ^ 33 + 40) * (x.ls.length - j) + 15
      omega
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
    xcut (.wrap (j + 1) p' q' g c0)
    · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) + 15
      omega

end ConLecheX86.F2.Prove.F1.PsLines2
