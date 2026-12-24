import ConLecheX86.F2.Prove.F1.PsLines3Line
import ConLecheX86.F2.Prove.F1.PsLines3ExitZ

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
theorem z_ie2 {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (P : List UInt8) (a f : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.ie2 j p q g c0 t0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hca, k0, hrcx, hcf⟩ := hpre
  have hXm := acc_xm h0.core.2.2.2.2.2.2.2.2.2.2.1
  have w0 := lp_exmok hXm h0.r8 h0.xlen h0.r9 h0.bigx
  have m0 := lp_exm (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    h0.r8 h0.xlen h0.r9 h0.bigx
  have m1 := lp_exm_wr (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    h0.r8 h0.xlen h0.r9 h0.bigx (lpM p q ||| BitVec.setWidth 32 s.regs.rcx.toBitVec)
  have r0 := RdOK.of_wr w0
  xstep 2
  clear m0 r0 hXm
  have hcv : LpCov p q (lpM p q ||| BitVec.setWidth 32 s.regs.rcx.toBitVec) a ∧ LpCov p q (lpM p q ||| BitVec.setWidth 32 s.regs.rcx.toBitVec) f := by
    rw [hrcx, BitVec.setWidth_setWidth_of_le k0 (by decide)]; exact ⟨hca.left _, hcf.right _⟩
  generalize lpM p q ||| BitVec.setWidth 32 s.regs.rcx.toBitVec = m at hcv m1 ⊢
  clear w0 m1
  replace hcv : LpCov p (q.ahead p.exprs.size m) (lpM p (q.ahead p.exprs.size m)) a ∧ LpCov p (q.ahead p.exprs.size m) (lpM p (q.ahead p.exprs.size m)) f := by
    rw [lpM_ahead h0.xlen h0.bigx]; exact hcv
  replace h0 := h0.ahead m
  replace hsi : s.regs.rsi.toBitVec = (exAt (q.ahead p.exprs.size m).ids a).setWidth 64 := hsi
  replace hdi : s.regs.rdi.toBitVec = (exAt (q.ahead p.exprs.size m).ids f).setWidth 64 := hdi
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = q.ahead p.exprs.size m := ⟨_, rfl⟩
  rw [show (qSt q c0 t0).ahead p.exprs.size m = qSt q1 c0 t0 by rw [hq1]; rfl]
  rw [← hq1] at h0 hcv hsi hdi
  clear hq1
  obtain ⟨hsp, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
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
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q1 c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) wd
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
  xstep 1
  clear r0 k0
  xstep 1
  ·
    xcut (.out j p q1 g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcv⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc1
  have r1 := rd (9 - 1) .W64 _ hA1 (by simp only [Width.bytes]; omega)
  have k1 := rk (9 - 1) 8 _ hA1 (by omega)
  xstep 1
  clear r1 k1
  xstep 1
  ·
    xcut (.out j p q1 g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcv⟩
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
  have m1 := lpv_app (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q1 c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v) (congrArg _ h14)
  have w1 := lp_rd hLP 2425168 8 (by decide) (by decide)
  xstep 1
  clear m1 w1
  have hEnd : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN 9 p.exprs.size) := by
    rw [← hN.bytes]; exact win_app' hw7 (win_lend hDl) rfl
  xstep 1
  ·
    xcut (.fin j p q1 g c0 t0 P a f)
    · refine ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcv, hEnd, ?_⟩
      show ConLecheX86.F2.Prove.F1.PsLines2.win x.L (off x.ls j + (P.length + (7 + 9))) = _
      rw [show off x.ls j + (P.length + (7 + 9)) = off x.ls j + P.length + 7 + 9 by omega]
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc3
  have r3 := rd (7 + 9 + 8) .W64 _ hA3 (by simp only [Width.bytes]; omega)
  have k3 := rk (7 + 9 + 8) 8 _ hA3 (by omega)
  xstep 1
  clear r3 k3
  have m2 := lpv_arg (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q1 c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v) (congrArg _ h14)
  have w2 := lp_rd hLP 2425176 8 (by decide) (by decide)
  xstep 1
  clear m2 w2
  xstep 1
  · xcut (.finold j p q1 g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcv, hEnd⟩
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
  xcut (.any j p q1 g c0 t0 a f)
  · exact ⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hcv, hsi, hdi, hA4.trans hbx, h0.r8, h0.r9, h0.r10, h0.r11, h0.top, h0.due, h0.low, h0.cnt⟩
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

set_option maxHeartbeats 4000000 in
/-- The same when one of the two children is the line before: its node is the arena's last, so it is the younger one. -/
theorem z_ie1 {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (P : List UInt8) (a f : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.ie1 j p q g c0 t0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hone⟩ := hpre
  have hXm := acc_xm h0.core.2.2.2.2.2.2.2.2.2.2.1
  have w0 := lp_exmok hXm h0.r8 h0.xlen h0.r9 h0.bigx
  have m0 := lp_exmp (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    h0.r8 h0.xlen h0.r9 h0.r11.1 (Nat.le_of_lt h0.bigx)
  have r0 := RdOK.of_wr (lp_exmokp hXm h0.r8 h0.xlen h0.r9 h0.r11.1 (Nat.le_of_lt h0.bigx))
  have m1 := lp_exm_wr (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    h0.r8 h0.xlen h0.r9 h0.bigx (BitVec.setWidth 32 s.regs.rcx.toBitVec ||| q.ids.exm.getD (p.exprs.size - 1) 0#32)
  xstep 3
  clear m0 r0 hXm
  have h1 := h0.cov_at (a := p.exprs.size - 1) (Nat.sub_lt h0.r11.1 (by decide))
  obtain ⟨hcv, hone⟩ : (LpCov p q (BitVec.setWidth 32 s.regs.rcx.toBitVec ||| q.ids.exm.getD (p.exprs.size - 1) 0#32) a ∧
      LpCov p q (BitVec.setWidth 32 s.regs.rcx.toBitVec ||| q.ids.exm.getD (p.exprs.size - 1) 0#32) f) ∧ (a = p.exprs.size - 1 ∨ f = p.exprs.size - 1) := by
    rcases hone with ⟨e, k0, h2, h3⟩ | ⟨e, k0, h2, h3⟩ <;> rw [h2, BitVec.setWidth_setWidth_of_le k0 (by decide)]
    · exact ⟨⟨by rw [e]; exact h1.right _, h3.left _⟩, Or.inl e⟩
    · exact ⟨⟨h3.left _, by rw [e]; exact h1.right _⟩, Or.inr e⟩
  generalize BitVec.setWidth 32 s.regs.rcx.toBitVec ||| q.ids.exm.getD (p.exprs.size - 1) 0#32 = m at hcv m1 ⊢
  clear w0 m1
  replace hcv : LpCov p (q.ahead p.exprs.size m) (lpM p (q.ahead p.exprs.size m)) a ∧ LpCov p (q.ahead p.exprs.size m) (lpM p (q.ahead p.exprs.size m)) f := by
    rw [lpM_ahead h0.xlen h0.bigx]; exact hcv
  replace h0 := h0.ahead m
  replace hsi : s.regs.rsi.toBitVec = (exAt (q.ahead p.exprs.size m).ids a).setWidth 64 := hsi
  replace hdi : s.regs.rdi.toBitVec = (exAt (q.ahead p.exprs.size m).ids f).setWidth 64 := hdi
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = q.ahead p.exprs.size m := ⟨_, rfl⟩
  rw [show (qSt q c0 t0).ahead p.exprs.size m = qSt q1 c0 t0 by rw [hq1]; rfl]
  rw [← hq1] at h0 hcv hsi hdi
  clear hq1
  obtain ⟨hsp, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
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
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q1 c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) wd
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
  xstep 1
  clear r0 k0
  xstep 1
  ·
    xcut (.out j p q1 g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcv⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc1
  have r1 := rd (9 - 1) .W64 _ hA1 (by simp only [Width.bytes]; omega)
  have k1 := rk (9 - 1) 8 _ hA1 (by omega)
  xstep 1
  clear r1 k1
  xstep 1
  ·
    xcut (.out j p q1 g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcv⟩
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
  have m1 := lpv_app (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q1 c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v) (congrArg _ h14)
  have w1 := lp_rd hLP 2425168 8 (by decide) (by decide)
  xstep 1
  clear m1 w1
  have hEnd : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN 9 p.exprs.size) := by
    rw [← hN.bytes]; exact win_app' hw7 (win_lend hDl) rfl
  xstep 1
  ·
    xcut (.fin j p q1 g c0 t0 P a f)
    · refine ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcv, hEnd, ?_⟩
      show ConLecheX86.F2.Prove.F1.PsLines2.win x.L (off x.ls j + (P.length + (7 + 9))) = _
      rw [show off x.ls j + (P.length + (7 + 9)) = off x.ls j + P.length + 7 + 9 by omega]
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc3
  have r3 := rd (7 + 9 + 8) .W64 _ hA3 (by simp only [Width.bytes]; omega)
  have k3 := rk (7 + 9 + 8) 8 _ hA3 (by omega)
  xstep 1
  clear r3 k3
  have m2 := lpv_arg (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q1 c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v) (congrArg _ h14)
  have w2 := lp_rd hLP 2425176 8 (by decide) (by decide)
  xstep 1
  clear m2 w2
  xstep 1
  · xcut (.finold j p q1 g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hcv, hEnd⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc4
  obtain ⟨hstep, hlen, hnext, hoff⟩ := h0.line (by omega) hFn hwP hav hfv (by omega) hw7 hN (by
    rw [show off x.ls j + P.length + 7 + 9 = off x.ls j + (P.length + (7 + 9)) by omega]; exact hc3) (by
    rw [show off x.ls j + P.length + 7 + 9 + 8 = off x.ls j + (P.length + (7 + 9 + 8)) by omega]; exact hc4)
  have hbx : lpAt x j (P.length + 9 + 9) = lpAt x (j + 1) 0 := by
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2 <;> omega
  xrun hk stops ["ps_lines__z_mk"]
  xcut (.mk j p q1 g c0 t0 a f)
  · refine ⟨⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hcv, hsi, hdi, hA4.trans hbx, h0.r8, h0.r9, h0.r10, h0.r11, h0.top, h0.due, h0.low, h0.cnt⟩, ?_⟩
    refine last_max hio.st (l := (exAt q1.ids (p.exprs.size - 1)).toNat) (id_dec hio hfv) (id_dec hio hav) ?_ h0.top (hone.imp (fun h => by rw [h]) (fun h => by rw [h]))
    show _ = s.regs.r11.toBitVec.toNat
    rw [h0.r11.2, BitVec.toNat_setWidth_of_le (by omega)]
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2
