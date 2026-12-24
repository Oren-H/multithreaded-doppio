import ConLecheX86.F2.Prove.F1.PsLines6MidTy

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win win_prefix in_bytes rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.Swar
open ConLeche.Frontend (BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
/-- The mask of the body is or'ed to the word that holds the type's; the number's length goes to `rcx`. -/
theorem kl_tput {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v3 : Nat) (u : BitVec 32) :
    (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.tput g bi P d v3 u) := by
  xenter hk
  obtain ⟨h0, hN, hA, h1, h9, hNA, hv, hdi, hsi, hcT⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hS : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg _ h14
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab h0.core.2.2.2.2.2.2.2.2.2.2.1
  have hXA := acc_xm h0.core.2.2.2.2.2.2.2.2.2.2.1
  have hr9 := h0.r9
  have hpos := h0.r11.1
  have hbig := h0.big
  have hbx : p.exprs.size < q.ids.xl := h0.bigx
  have hl : (q.ahead p.exprs.size u).ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28 := h0.xlen
  have hl0 : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28 := by rw [ahead_exm, List.length_set] at hl; exact hl
  have eB : (q.ahead p.exprs.size u).ids.exm.getD (p.exprs.size - 1) 0#32 = q.ids.exm.getD (p.exprs.size - 1) 0#32 := ahead_ne q u (by omega)
  have eM : (q.ahead p.exprs.size u).ids.exm.getD p.exprs.size 0#32 = u := ahead_get q u (by omega)
  have hcB : LpCov p q (q.ids.exm.getD (p.exprs.size - 1) 0#32) (p.exprs.size - 1) := by rw [← eB]; exact h0.cov_at (a := p.exprs.size - 1) (by omega)
  dsimp only [KlCut.g, KlCut.q]
  have m1 := lp_exmp (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt (q.ahead p.exprs.size u) c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) h0.r8 hl hr9 hpos (Nat.le_of_lt hbx)
  rw [show (qSt (q.ahead p.exprs.size u) c0 t0).ids.exm.getD (p.exprs.size - 1) 0#32 = q.ids.exm.getD (p.exprs.size - 1) 0#32 from eB] at m1
  have a1 := RdOK.of_wr (lp_exmokp hXA h0.r8 hl hr9 hpos (Nat.le_of_lt hbx))
  xstep 2
  clear m1 a1
  generalize q.ids.exm.getD (p.exprs.size - 1) 0#32 = B at hcB ⊢
  have m2 := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt (q.ahead p.exprs.size u) c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) h0.r8 hl hr9 hbx
  rw [show (qSt (q.ahead p.exprs.size u) c0 t0).ids.exm.getD p.exprs.size 0#32 = u from eM] at m2
  have m3 := lp_exm_wr (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt (q.ahead p.exprs.size u) c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) h0.r8 hl hr9 hbx (u ||| B)
  rw [show (qSt (q.ahead p.exprs.size u) c0 t0).ahead p.exprs.size (u ||| B) = qSt (q.ahead p.exprs.size (u ||| B)) c0 t0 from
    (ahead_qSt _ c0 t0 _ _).trans (congrArg (fun y => qSt y c0 t0) (ahead_ahead q _ u _))] at m3
  have a2 := lp_exmok hXA h0.r8 hl hr9 hbx
  xstep 1
  clear m2 m3 a2
  xrun hk
  have h0' : LpStW kLamW LG room dc x t n j p (q.ahead p.exprs.size (u ||| B)) g s := by
    have h := h0.ahead (u ||| B)
    rwa [ahead_ahead] at h
  xcut (.type g bi P d v3 (u ||| B))
  · refine ⟨h0'.same, hN, hA, h1, h9, hNA, hv, hdi, ?_, hcT.left B, hcB.right u⟩
    show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = _
    rw [hsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · exact hm

set_option maxHeartbeats 8000000 in
/-- The number is read and put into the table. -/
theorem kl_tmiss {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd)
    (bi : BinderInfoRec) (P : List UInt8) :
    (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.tmiss g bi P) := by
  xenter hk
  obtain ⟨h0, hN, ⟨hwP, hnl, hB⟩, hax, hcx⟩ := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, hst⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have hEx := acc_ex hacc
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have hXA := acc_xm hacc
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  obtain ⟨hP8, hpre⟩ := pre_ty hN hwP h6 h8 (by omega)
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + w.bytes ≤ P.length + 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + a) w
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ P.length + 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have hC : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 24#64 = lpAt x j (P.length + n - 8) := lpAt_ty hB h10 hP8
  have rC := rd (P.length + n - 8) .W64 _ hC (by simp only [Width.bytes]; omega)
  have kC := rk (P.length + n - 8) 8 _ hC (by omega)
  have rD := rd P.length .W8 _ hB (by simp only [Width.bytes]; omega)
  have kD := rk P.length 1 _ hB (by omega)
  have hw := lp_reads (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hX := tail_win (L := x.L) (o := off x.ls j + P.length) (n := n) (by omega) h8 (by omega) (by omega) hpre
  have hXe : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (P.length + n - 8)) x.L)) = win x.L (off x.ls j + P.length + n - 8) := by
    rw [show off x.ls j + (P.length + n - 8) = off x.ls j + P.length + n - 8 by omega]
  have hDl : n ≤ (x.L.drop (off x.ls j + P.length)).length := by rw [List.length_drop]; omega
  dsimp only [KlCut.g, KlCut.q]
  xstep 2
  clear rC kC
  have mT := hw.tail
  have w1 := lp_rd hLP 2425120 8 (by decide) (by decide)
  xstep 1
  rw [hXe, hX]
  clear w1 mT
  xstep 2
  ·
    xcut (.slow g (lpM p q))
    · exact h0.same.self
    · exact lm_self hm
  rename_i h48
  clear rD kD
  have m76 := hw.w76
  have w2 := lp_rd hLP 2425128 8 (by decide) (by decide)
  xstep 1
  clear w2 m76
  xstep 2
  obtain ⟨y, hy⟩ : ∃ y, y = (xw (padB n (List.drop (off x.ls j + P.length) x.L)) + 8536140394893047414#64 ||| xw (padB n (List.drop (off x.ls j + P.length) x.L))) := ⟨_, rfl⟩
  rw [← hy]
  have m80 := hw.w80
  have w3 := lp_rd hLP 2425136 8 (by decide) (by decide)
  xstep 1
  clear w3 m80
  rw [hy, ← mk.eq_1]
  obtain ⟨M, hM⟩ : ∃ M, M = mk (padB n (List.drop (off x.ls j + P.length) x.L)) := ⟨_, rfl⟩
  rw [← hM]
  have h48' := byte_ne (o := off x.ls j + P.length) (i := 0) (by omega) (by omega) h48
  xstep 1
  ·
    xcut (.slow g (lpM p q))
    · exact h0.same.self
    · exact lm_self hm
  rename_i hz0
  rw [hM] at hz0
  obtain ⟨hNF, hfold⟩ := tail_full (by omega) h8 hDl hz0 h48'
  xstep 2
  obtain ⟨y1, hy1⟩ : ∃ y, y = (xw (padB n (List.drop (off x.ls j + P.length) x.L)) * 2561#64) >>> 8 := ⟨_, rfl⟩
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
  clear w6 m3 hw
  xstep 1
  rw [hy2, hy1, ← ConLecheX86.Prove.F1.Swar.fold.eq_1, hfold]
  clear hy hy1 hy2 hM
  generalize hv : val (x.L.drop (off x.ls j + P.length)) n = v at hNF hfold ⊢
  have hv32 : v < 2 ^ 32 := Nat.lt_of_lt_of_le hNF.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show n ≤ 9 by omega)) (by decide))
  xstep 2
  ·
    xcut (.slow g (lpM p q))
    · exact h0.same.self
    · exact lm_self hm
  rename_i hlt
  rw [h0.r9] at hlt
  have hvs : v < p.exprs.size := by
    have := (ult_nat (by omega)).1 hlt
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have mM := lp_map (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (v := v) h0.r8 (show v < q.ids.ex.cells.length by omega) hv32
  have wM := lp_mapok hEx h0.r8 (show v < q.ids.cap by omega) hv32
  xstep 1
  clear mM wM
  have hSS : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg _ h14
  have hbig := h0.big
  have hbx : p.exprs.size < q.ids.xl := h0.bigx
  have hxl := h0.xlen
  have m4 := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (idx := BitVec.ofNat 64 v) h0.r8 hxl rfl (show v < q.ids.xl by omega)
  have a4 := RdOK.of_wr (lp_exmok (idx := BitVec.ofNat 64 v) hXA h0.r8 hxl rfl (show v < q.ids.xl by omega))
  xstep 1
  clear m4 a4
  have hcM := h0.cov_at hvs
  obtain ⟨m, hmE⟩ : ∃ m, m = q.ids.exm.getD v 0#32 := ⟨_, rfl⟩
  rw [show (qSt q c0 t0).ids.exm.getD v 0#32 = m from hmE.symm]
  rw [← hmE] at hcM
  clear hmE
  have m5 := lp_exm_wr (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) h0.r8 hxl h0.r9 hbx m
  rw [show (qSt q c0 t0).ahead p.exprs.size m = qSt (q.ahead p.exprs.size m) c0 t0 from ahead_qSt q c0 t0 _ _] at m5
  have a5 := lp_exmok hXA h0.r8 hxl h0.r9 hbx
  xstep 1
  clear m5 a5
  have h0' := h0.ahead m
  xstep 1
  have hlim := rdTab_rd hTA 2424888 8 (by decide) (by decide)
  have mL := lp_lim (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt (q.ahead p.exprs.size m) c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hrs : BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r10.toBitVec + 8#64)) = BitVec.ofNat 64 n := by
    rw [h10]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hA' : KAt x j P 24 s := ⟨hwP, hnl, hB⟩
  xstep 2
  ·
    xcut (.tput g bi P n v m)
    · exact ⟨h0'.same, hN, hA', by omega, by omega, hNF, hvs, rfl, hrs, hcM⟩
    · exact hm
  rename_i hlm
  clear mL hlim
  rw [hrs] at hlm
  have hl8 : g.lim = 8#64 := by
    rcases hst.lim with h | h
    · rw [h] at hlm
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hlm
      omega
    · exact h
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + P.length))
  have hcn : s.regs.rcx.toBitVec.toNat = slot 12 (win x.L (off x.ls j + P.length)) := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hgood := NumAt.good (c := p.exprs.size) (m := exAt q.ids) (L := x.L) (o := off x.ls j + P.length) (by omega) h8 hNF hvs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hst2⟩ := h0'.core
  have hst' := hst2.putNum (k := m) hgood.2 ⟨hgood.1, hcM⟩ (by rw [hl8]; decide)
  refine wpS_num3 (rest := ⸨prog|
      movl -536868800(%r8,%r9,4), %eax
      movl %eax, 3112960(%r14,%rcx,4)⸩) (i := slot 12 (win x.L (off x.ls j + P.length))) (w := win x.L (off x.ls j + P.length)) (v := exAt q.ids v) (l := BitVec.ofNat 32 n)
    (congrArg _ h14) hTA hcn hslt hax ?_ ?_ hst.num.lk hst.num.lv ?_
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (exAt q.ids v)) = exAt q.ids v
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r10.toBitVec + 8#64))) = BitVec.ofNat 32 n
    rw [hrs]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hl' : (q.ahead p.exprs.size m).ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28 := h0'.xlen
  have m6 := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt (q.ahead p.exprs.size m) c0 t0)
    (g := { g with kn := g.kn.set (slot 12 (win x.L (off x.ls j + P.length))) (win x.L (off x.ls j + P.length)),
                   vn := (g.vn.set (2 * slot 12 (win x.L (off x.ls j + P.length))) (exAt q.ids v)).set (2 * slot 12 (win x.L (off x.ls j + P.length)) + 1) (BitVec.ofNat 32 n) })
    (r := s.regs.rsp.toBitVec) h0.r8 hl' h0.r9 hbx
  rw [show (qSt (q.ahead p.exprs.size m) c0 t0).ids.exm.getD p.exprs.size 0#32 = m from ahead_get q m (by omega)] at m6
  have a6 := RdOK.of_wr (lp_exmok hXA h0.r8 hxl h0.r9 hbx)
  xstep 1
  clear m6 a6
  have m7 := lm_num_wr (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt (q.ahead p.exprs.size m) c0 t0)
    (g := { g with kn := g.kn.set (slot 12 (win x.L (off x.ls j + P.length))) (win x.L (off x.ls j + P.length)),
                   vn := (g.vn.set (2 * slot 12 (win x.L (off x.ls j + P.length))) (exAt q.ids v)).set (2 * slot 12 (win x.L (off x.ls j + P.length)) + 1) (BitVec.ofNat 32 n) })
    (r := s.regs.rsp.toBitVec) (idx := s.regs.rcx.toBitVec) hSS hst.num.lm (by omega) m
  rw [hcn] at m7
  have a7 : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 4#64 + 3112960#64) 4 := hTA.1.2.within (by rw [mk_num_at _ (by omega)]; omega)
  xrun hk
  clear m7 a7
  xcut (.tput { g with kn := g.kn.set (slot 12 (win x.L (off x.ls j + P.length))) (win x.L (off x.ls j + P.length)),
                       vn := (g.vn.set (2 * slot 12 (win x.L (off x.ls j + P.length))) (exAt q.ids v)).set (2 * slot 12 (win x.L (off x.ls j + P.length)) + 1) (BitVec.ofNat 32 n),
                       mn := g.mn.set (slot 12 (win x.L (off x.ls j + P.length))) m } bi P n v m)
  · exact ⟨(h0'.setNum hst').same, hN, hA', by omega, by omega, hNF, hvs, rfl, hrs, hcM⟩
  · exact hm

end ConLecheX86.F2.Prove.F1.PsLines2
