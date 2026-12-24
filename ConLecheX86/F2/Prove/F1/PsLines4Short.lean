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

set_option maxHeartbeats 4000000 in
/-- The function of fewer digits than the ids. -/
theorem z_fshort1 {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (P : List UInt8) (a : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.fshort1 j p q g c0 t0 P a) := by
  xenter hk
  obtain ⟨hlast, h0, ⟨hArg, hwP, hav, hsi, hB⟩, hK, h1st, h48, hne, hcx⟩ := hpre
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
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) wd
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by omega) hLA.2.2.2 ha
  rw [show off x.ls j + P.length + 6 + 9 - min 9 8 = off x.ls j + P.length + 6 + 1 by omega, show min 9 8 = 8 by omega] at hcx
  have hDl : 9 ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by rw [List.length_drop]; omega
  rw [hcx] at hne
  have hDl1 : 8 ≤ (x.L.drop (off x.ls j + P.length + 6 + 1)).length := by rw [List.length_drop]; omega
  obtain ⟨l1, hl1, hd1, hnd, hclz⟩ := tail_short (by omega) (Nat.le_refl 8) hDl1 hne
  obtain ⟨l, hle1⟩ : ∃ l, l = l1 + 1 := ⟨_, rfl⟩
  have hl : l < 9 := by omega
  have hd : ∀ i (hi : i < l), IsD ((x.L.drop (off x.ls j + P.length + 6))[i]'(by omega)) := by
    intro i hi
    rw [List.getElem_drop]
    by_cases h0i : i = 0
    · subst h0i
      have h := h1st rfl
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
      exact h
    · have h := hd1 (i - 1) (by omega)
      rw [List.getElem_drop] at h
      have e : off x.ls j + P.length + 6 + 1 + (i - 1) = off x.ls j + P.length + 6 + i := by omega
      simpa only [e] using h
  have h48' : (x.L.drop (off x.ls j + P.length + 6))[0]'(by omega) ≠ 0x30#8 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h48
    rw [List.getElem_drop]; exact h48
  have hw := lpv_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v)
    (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hneg : ∀ y : BitVec 64, -y = 0#64 - y := fun y => (BitVec.zero_sub y).symm
  have hbit : s.regs.rcx.toBitVec &&& -s.regs.rcx.toBitVec ≠ 0#64 := by
    intro e
    rw [hcx, hneg] at e
    rw [e] at hclz
    have h1 := congrArg BitVec.toNat hclz
    rw [BitVec.toNat_ofNat, show (63#64 - BitVec.clz (0#64 : BitVec 64)).toNat = 18446744073709551615 by decide] at h1
    omega
  have hE : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec +
      BitVec.setWidth 32 (63#64 - BitVec.clz (s.regs.rcx.toBitVec &&& -s.regs.rcx.toBitVec)) >>> 3) = BitVec.ofNat 64 l := by
    rw [hcx, hneg, hclz, h10, BitVec.add_comm, short_ecx (n := 9) (m := 8) (Nat.le_refl 8) (by omega) (by omega) (by omega) hl1, hle1]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  xstep 7
  rw [hE]
  xstep 2
  ·
    xcut (.ffar j p q g c0 t0 P a)
    · exact ⟨h0.same, ⟨hArg, hwP, hav, hsi, hB⟩, hlast⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hsle
  have h2 : 2 ≤ l := by
    have : ∀ l : Fin 9, (BitVec.setWidth 32 (BitVec.ofNat 64 l.1)).sle 1#32 = false → 2 ≤ l.1 := by decide
    exact this ⟨l, by omega⟩ hsle
  clear hsle hE hbit hneg hclz hcx hne hw
  have hlD : l ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by omega
  have hX := tail_win (L := x.L) (o := off x.ls j + P.length + 6) (n := l) h2 (by omega) (by omega) (by omega) (pre_fn h2 (by omega) (by omega) hK)
  have hXe : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (P.length + (6 + l - 8))) x.L)) =
      win x.L (off x.ls j + P.length + 6 + l - 8) := by
    rw [show off x.ls j + (P.length + (6 + l - 8)) = off x.ls j + P.length + 6 + l - 8 by omega]
  have hC : s.regs.rdx.toBitVec + BitVec.ofNat 64 l - 2#64 = lpAt x j (P.length + (6 + l - 8)) := by
    rw [hB, show P.length + (6 + l - 8) = P.length + (l - 2) by omega]
    have e : BitVec.ofNat 64 l - 2#64 = BitVec.ofNat 64 (l - 2) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have e2 : ∀ a b : BitVec 64, a + b - 2#64 = a + (b - 2#64) := by intro a b; bv_omega
    rw [e2, e]; simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]
  have rC := rd (6 + l - 8) .W64 _ hC (by simp only [Width.bytes]; omega)
  have kC := rk (6 + l - 8) 8 _ hC (by omega)
  xstep 1
  clear rC kC
  have mT := lp_tails (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (congrArg _ h14) h2 (show l ≤ 8 by omega)
  have w1 := lp_tailok hLP (show l ≤ 8 by omega)
  xstep 1
  clear mT w1
  rw [hXe, hX]
  obtain ⟨X, hXd⟩ : ∃ X, X = xw (padB l (x.L.drop (off x.ls j + P.length + 6))) := ⟨_, rfl⟩
  rw [← hXd]
  have hw := lpv_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v)
    (S := s.regs.r14.toBitVec) (congrArg _ h14)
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
  obtain ⟨hNF, hfold⟩ := tail_full h2 (by omega) hlD (tail_dig (by omega) hlD hd) h48'
  rw [hy2, hy1, hXd, ← ConLecheX86.Prove.F1.Swar.fold.eq_1, hfold]
  clear hy1 hy2 hXd hX hXe hnd
  generalize hv : val (x.L.drop (off x.ls j + P.length + 6)) l = u at hNF hfold ⊢
  have hv32 : u < 2 ^ 32 := Nat.lt_of_lt_of_le hNF.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show l ≤ 9 by omega)) (by decide))
  xstep 4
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
  clear hw hlt
  xstep 1
  xrun hk
  obtain ⟨P', hF, hwF, hlF⟩ := lp_fnok hArg hwP hK hNF hlD (by omega)
  xcut (.ie1 j p q g c0 t0 P' a u)
  · refine ⟨h0.same, ⟨hF, hwF, hav, hvs, hsi, rfl, ?_⟩, Or.inl ⟨hlast, _, rfl, h0.cov_at hvs⟩⟩
    rw [hlF]
    show s.regs.rdx.toBitVec + BitVec.ofNat 64 l - 8#64 - s.regs.r10.toBitVec + BitVec.ofNat 64 (9 + 6) = _
    exact short_end hB h10
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

set_option maxHeartbeats 4000000 in
/-- The same behind an argument that is not the last id. -/
theorem z_fshort2 {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (P : List UInt8) (a : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.fshort2 j p q g c0 t0 P a) := by
  xenter hk
  obtain ⟨h0, ⟨hArg, hwP, hav, hsi, hB⟩, hcov, hK, h1st, h48, hne, hcx⟩ := hpre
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
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) wd
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by omega) hLA.2.2.2 ha
  rw [show off x.ls j + P.length + 6 + 9 - min 9 8 = off x.ls j + P.length + 6 + 1 by omega, show min 9 8 = 8 by omega] at hcx
  have hDl : 9 ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by rw [List.length_drop]; omega
  rw [hcx] at hne
  have hDl1 : 8 ≤ (x.L.drop (off x.ls j + P.length + 6 + 1)).length := by rw [List.length_drop]; omega
  obtain ⟨l1, hl1, hd1, hnd, hclz⟩ := tail_short (by omega) (Nat.le_refl 8) hDl1 hne
  obtain ⟨l, hle1⟩ : ∃ l, l = l1 + 1 := ⟨_, rfl⟩
  have hl : l < 9 := by omega
  have hd : ∀ i (hi : i < l), IsD ((x.L.drop (off x.ls j + P.length + 6))[i]'(by omega)) := by
    intro i hi
    rw [List.getElem_drop]
    by_cases h0i : i = 0
    · subst h0i
      have h := h1st rfl
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
      exact h
    · have h := hd1 (i - 1) (by omega)
      rw [List.getElem_drop] at h
      have e : off x.ls j + P.length + 6 + 1 + (i - 1) = off x.ls j + P.length + 6 + i := by omega
      simpa only [e] using h
  have h48' : (x.L.drop (off x.ls j + P.length + 6))[0]'(by omega) ≠ 0x30#8 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h48
    rw [List.getElem_drop]; exact h48
  have hw := lpv_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v)
    (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hneg : ∀ y : BitVec 64, -y = 0#64 - y := fun y => (BitVec.zero_sub y).symm
  have hbit : s.regs.rcx.toBitVec &&& -s.regs.rcx.toBitVec ≠ 0#64 := by
    intro e
    rw [hcx, hneg] at e
    rw [e] at hclz
    have h1 := congrArg BitVec.toNat hclz
    rw [BitVec.toNat_ofNat, show (63#64 - BitVec.clz (0#64 : BitVec 64)).toNat = 18446744073709551615 by decide] at h1
    omega
  have hE : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec +
      BitVec.setWidth 32 (63#64 - BitVec.clz (s.regs.rcx.toBitVec &&& -s.regs.rcx.toBitVec)) >>> 3) = BitVec.ofNat 64 l := by
    rw [hcx, hneg, hclz, h10, BitVec.add_comm, short_ecx (n := 9) (m := 8) (Nat.le_refl 8) (by omega) (by omega) (by omega) hl1, hle1]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  xstep 7
  rw [hE]
  xstep 2
  ·
    xcut (.ffar2 j p q g c0 t0 P a)
    · exact ⟨h0.same, ⟨hArg, hwP, hav, hsi, hB⟩, hcov⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hsle
  have h2 : 2 ≤ l := by
    have : ∀ l : Fin 9, (BitVec.setWidth 32 (BitVec.ofNat 64 l.1)).sle 1#32 = false → 2 ≤ l.1 := by decide
    exact this ⟨l, by omega⟩ hsle
  clear hsle hE hbit hneg hclz hcx hne hw
  have hlD : l ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by omega
  have hX := tail_win (L := x.L) (o := off x.ls j + P.length + 6) (n := l) h2 (by omega) (by omega) (by omega) (pre_fn h2 (by omega) (by omega) hK)
  have hXe : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (P.length + (6 + l - 8))) x.L)) =
      win x.L (off x.ls j + P.length + 6 + l - 8) := by
    rw [show off x.ls j + (P.length + (6 + l - 8)) = off x.ls j + P.length + 6 + l - 8 by omega]
  have hC : s.regs.rdx.toBitVec + BitVec.ofNat 64 l - 2#64 = lpAt x j (P.length + (6 + l - 8)) := by
    rw [hB, show P.length + (6 + l - 8) = P.length + (l - 2) by omega]
    have e : BitVec.ofNat 64 l - 2#64 = BitVec.ofNat 64 (l - 2) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have e2 : ∀ a b : BitVec 64, a + b - 2#64 = a + (b - 2#64) := by intro a b; bv_omega
    rw [e2, e]; simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]
  have rC := rd (6 + l - 8) .W64 _ hC (by simp only [Width.bytes]; omega)
  have kC := rk (6 + l - 8) 8 _ hC (by omega)
  xstep 1
  clear rC kC
  have mT := lp_tails (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (congrArg _ h14) h2 (show l ≤ 8 by omega)
  have w1 := lp_tailok hLP (show l ≤ 8 by omega)
  xstep 1
  clear mT w1
  rw [hXe, hX]
  obtain ⟨X, hXd⟩ : ∃ X, X = xw (padB l (x.L.drop (off x.ls j + P.length + 6))) := ⟨_, rfl⟩
  rw [← hXd]
  have hw := lpv_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := w) (v := v)
    (S := s.regs.r14.toBitVec) (congrArg _ h14)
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
  obtain ⟨hNF, hfold⟩ := tail_full h2 (by omega) hlD (tail_dig (by omega) hlD hd) h48'
  rw [hy2, hy1, hXd, ← ConLecheX86.Prove.F1.Swar.fold.eq_1, hfold]
  clear hy1 hy2 hXd hX hXe hnd
  generalize hv : val (x.L.drop (off x.ls j + P.length + 6)) l = u at hNF hfold ⊢
  have hv32 : u < 2 ^ 32 := Nat.lt_of_lt_of_le hNF.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show l ≤ 9 by omega)) (by decide))
  xstep 4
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
  clear hw hlt
  xstep 1
  xrun hk
  obtain ⟨P', hF, hwF, hlF⟩ := lp_fnok hArg hwP hK hNF hlD (by omega)
  xcut (.ie2 j p q g c0 t0 P' a u)
  · refine ⟨h0.same, ⟨hF, hwF, hav, hvs, hsi, rfl, ?_⟩, hcov, _, rfl, h0.cov_at hvs⟩
    rw [hlF]
    show s.regs.rdx.toBitVec + BitVec.ofNat 64 l - 8#64 - s.regs.r10.toBitVec + BitVec.ofNat 64 (9 + 6) = _
    exact short_end hB h10
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2
