import ConLecheX86.F2.Prove.F1.PsLines3Fn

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

omit [XHost] in
/-- The number of digits as the code makes it from the lowest mark. -/
theorem short_ecx {n m l : Nat} (hm : m ≤ 8) (h1 : m ≤ n) (hn : n ≤ 9) (h2 : n ≤ m + 1) (hl : l < m) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (8 * (8 - m + l) + 7)) >>> 3 + BitVec.setWidth 32 (BitVec.ofNat 64 n - 8#64) = BitVec.ofNat 32 (l + (n - m)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
  lia

/-- The place behind the function, as the code leaves it: `n + 6` less. -/
theorem short_end {x : LsArgs V (withTab W)} {j a n l : Nat} {r r10 : BitVec 64} (h : r = lpAt x j a) (h10 : r10 = BitVec.ofNat 64 n - 8#64) :
    r + BitVec.ofNat 64 l - 8#64 - r10 + BitVec.ofNat 64 (n + 6) = lpAt x j (a + 6 + l) := by
  have e : ∀ y L N : BitVec 64, y + L - 8#64 - (N - 8#64) + (N + 6#64) = y + (L + 6#64) := by intro y L N; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : BitVec.ofNat 64 (n + 6) = BitVec.ofNat 64 n + 6#64 := (BitVec.ofNat_add_ofNat n 6).symm
  rw [h10, e6, e, h, show (6#64) = BitVec.ofNat 64 6 from rfl, BitVec.ofNat_add_ofNat]
  simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; lia

omit [XHost] in
/-- Digits alone leave no mark. -/
theorem tail_dig {D : List (BitVec 8)} {n : Nat} (h8 : n ≤ 8) (hD : n ≤ D.length) (hd : ∀ i (hi : i < n), IsD (D[i]'(by lia))) :
    ConLecheX86.Prove.F1.Swar.mk (padB n D) = 0#64 := by
  have l3 := padB_length (D := D) h8 hD
  refine (mk_eq_zero_iff (by lia)).2 fun i hi => ?_
  rw [padB_get h8 hD hi]
  split
  · unfold IsD; decide
  · exact hd _ (by lia)

/-- The word to xor a number of `l` digits with, read in the list of the seven. -/
theorem lp_tails {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r S : BitVec 64} {w : BitVec 32} {v : BitVec 64} {l : Nat} (hS : S = t.regs.r14.toBitVec) (h2 : 2 ≤ l) (h8 : l ≤ 8) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) (S + BitVec.ofNat 64 l * 8#64 + 2425168#64) .W64 (tailW l) := by
  subst hS
  have h := ConLecheX86.Prove.Store.MemRd.of_words64_in (P := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r) (a := t.regs.r14.toBitVec + 2425184#64)
    (ea := t.regs.r14.toBitVec + BitVec.ofNat 64 l * 8#64 + 2425168#64)
    (ws := [tailW 2, tailW 3, tailW 4, tailW 5, tailW 6, tailW 7, tailW 8]) (off := 8 * (l - 2))
    (by simp only [LoopMem, LpWords]; xent) (by
      rw [show t.regs.r14.toBitVec + BitVec.ofNat 64 l * 8#64 + 2425168#64 - (t.regs.r14.toBitVec + 2425184#64) = BitVec.ofNat 64 l * 8#64 - 16#64 by
        generalize BitVec.ofNat 64 l * 8#64 = z; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia) (by lia) (by show 8 * (l - 2) / 8 < 7; lia)
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 := by lia
  all_goals exact h

/-- And its access. -/
theorem lp_tailok {S : BitVec 64} (h : WrOK (S + 2425088#64) 152) {l : Nat} (h8 : l ≤ 8) :
    RdOK (S + BitVec.ofNat 64 l * 8#64 + 2425168#64) 8 := by
  refine RdOK.of_wr (h.within ?_)
  rw [show S + BitVec.ofNat 64 l * 8#64 + 2425168#64 - (S + 2425088#64) = BitVec.ofNat 64 l * 8#64 + 80#64 by
    generalize BitVec.ofNat 64 l * 8#64 = z; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 4000000 in
/-- The function of fewer digits than the ids. -/
theorem x_fshort1 {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (P : List UInt8) (a : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.fshort1 j p q g c0 t0 P a) := by
  xenter hk
  obtain ⟨hlast, h0, ⟨hArg, hwP, hav, hsi, hB⟩, hK, -, h48, hne, hcx⟩ := hpre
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
  have h10 := h0.r10n (by lia) (by lia)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hArg.nlf hwP) (show 64 ≤ 64 by lia)
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) w
      (by simp only [LoopMem]; xent) (by lia) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by lia) hLA.2.2.2 ha
  have hm8 : min n 8 = n := by lia
  rw [hm8, show off x.ls j + P.length + 6 + n - n = off x.ls j + P.length + 6 by lia] at hcx
  have hDl : n ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by rw [List.length_drop]; lia
  rw [hcx] at hne
  obtain ⟨l, hl, hd, hnd, hclz⟩ := tail_short (by lia) h8 hDl hne
  have h48' : (x.L.drop (off x.ls j + P.length + 6))[0]'(by lia) ≠ 0x30#8 := by
    rw [List.getElem?_eq_getElem (by lia), Option.getD_some] at h48
    rw [List.getElem_drop]; exact h48
  have hw := lp_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hneg : ∀ y : BitVec 64, -y = 0#64 - y := fun y => (BitVec.zero_sub y).symm
  have hln8 : l < 8 := by lia
  have hbit : s.regs.rcx.toBitVec &&& -s.regs.rcx.toBitVec ≠ 0#64 := by
    intro e
    rw [hcx, hneg] at e
    rw [e] at hclz
    have h1 := congrArg BitVec.toNat hclz
    rw [BitVec.toNat_ofNat, show (63#64 - BitVec.clz (0#64 : BitVec 64)).toNat = 18446744073709551615 by decide] at h1
    lia
  have hE : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec +
      BitVec.setWidth 32 (63#64 - BitVec.clz (s.regs.rcx.toBitVec &&& -s.regs.rcx.toBitVec)) >>> 3) = BitVec.ofNat 64 l := by
    rw [hcx, hneg, hclz, h10, BitVec.add_comm, short_ecx (n := n) (m := n) h8 (Nat.le_refl _) (by lia) (by lia) hl, Nat.sub_self, Nat.add_zero]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  xstep 7
  rw [hE]
  xstep 2
  ·
    xcut (.ffar j p q g c0 t0 P a)
    · exact ⟨h0.same, ⟨hArg, hwP, hav, hsi, hB⟩, hlast⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hle1
  have h2 : 2 ≤ l := by
    have : ∀ l : Fin 9, (BitVec.setWidth 32 (BitVec.ofNat 64 l.1)).sle 1#32 = false → 2 ≤ l.1 := by decide
    exact this ⟨l, by lia⟩ hle1
  clear hle1 hE hbit hneg hclz hcx hne hw
  have hlD : l ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by lia
  have hX := tail_win (L := x.L) (o := off x.ls j + P.length + 6) (n := l) h2 (by lia) (by lia) (by lia) (pre_fn h2 (by lia) (by lia) hK)
  have hXe : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (P.length + (6 + l - 8))) x.L)) =
      win x.L (off x.ls j + P.length + 6 + l - 8) := by
    rw [show off x.ls j + (P.length + (6 + l - 8)) = off x.ls j + P.length + 6 + l - 8 by lia]
  have hC : s.regs.rdx.toBitVec + BitVec.ofNat 64 l - 2#64 = lpAt x j (P.length + (6 + l - 8)) := by
    rw [hB, show P.length + (6 + l - 8) = P.length + (l - 2) by lia]
    have e : BitVec.ofNat 64 l - 2#64 = BitVec.ofNat 64 (l - 2) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have e2 : ∀ a b : BitVec 64, a + b - 2#64 = a + (b - 2#64) := by intro a b; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e2, e]; simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]
  have rC := rd (6 + l - 8) .W64 _ hC (by simp only [Width.bytes]; lia)
  have kC := rk (6 + l - 8) 8 _ hC (by lia)
  xstep 1
  clear rC kC
  have mT := lp_tails (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (congrArg _ h14) h2 (show l ≤ 8 by lia)
  have w1 := lp_tailok hLP (show l ≤ 8 by lia)
  xstep 1
  clear mT w1
  rw [hXe, hX]
  obtain ⟨X, hXd⟩ : ∃ X, X = xw (padB l (x.L.drop (off x.ls j + P.length + 6))) := ⟨_, rfl⟩
  rw [← hXd]
  have hw := lp_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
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
  obtain ⟨hNF, hfold⟩ := tail_full h2 (by lia) hlD (tail_dig (by lia) hlD hd) h48'
  rw [hy2, hy1, hXd, ← ConLecheX86.Prove.F1.Swar.fold.eq_1, hfold]
  clear hy1 hy2 hXd hX hXe hnd
  generalize hv : val (x.L.drop (off x.ls j + P.length + 6)) l = v at hNF hfold ⊢
  have hv32 : v < 2 ^ 32 := Nat.lt_of_lt_of_le hNF.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show l ≤ 9 by lia)) (by decide))
  xstep 4
  ·
    xcut (.gen j p q g c0 t0)
    · exact h0.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hlt
  rw [h0.r9] at hlt
  have hvs : v < p.exprs.size := by
    have := (ult_nat (by lia)).1 hlt
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this
  have mM := lp_map (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (v := v) h0.r8 (show v < q.ids.ex.cells.length by lia) hv32
  have wM := lp_mapok hEx h0.r8 (show v < q.ids.cap by lia) hv32
  clear hw hlt
  have h28 := h0.lt28
  have mK := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (S := s.regs.r8.toBitVec) (idx := BitVec.ofNat 64 v) (v := v) h0.r8 h0.xlen rfl (show v < q.ids.xl by have := h0.bigx; lia)
  have wK := RdOK.of_wr (lp_exmok (S := s.regs.r8.toBitVec) (idx := BitVec.ofNat 64 v) (v := v) (acc_xm hacc) h0.r8 h0.xlen rfl (by have := h0.bigx; lia))
  xstep 1
  clear mK wK
  xstep 1
  xrun hk
  obtain ⟨P', hF, hwF, hlF⟩ := lp_fnok hArg hwP hK hNF hlD (by lia)
  xcut (.ie1 j p q g c0 t0 P' a v)
  · refine ⟨h0.same, ⟨hF, hwF, hav, hvs, hsi, rfl, ?_⟩, Or.inl ⟨hlast, _, rfl, h0.cov_at hvs⟩⟩
    rw [hlF]
    show s.regs.rdx.toBitVec + BitVec.ofNat 64 l - 8#64 - s.regs.r10.toBitVec + BitVec.ofNat 64 (n + 6) = _
    exact short_end hB h10
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

set_option maxHeartbeats 4000000 in
/-- The same behind an argument that is not the last id. -/
theorem x_fshort2 {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (P : List UInt8) (a : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.fshort2 j p q g c0 t0 P a) := by
  xenter hk
  obtain ⟨h0, ⟨hArg, hwP, hav, hsi, hB⟩, hca, hK, -, h48, hne, hcx⟩ := hpre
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
  have h10 := h0.r10n (by lia) (by lia)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hArg.nlf hwP) (show 64 ≤ 64 by lia)
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) w
      (by simp only [LoopMem]; xent) (by lia) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by lia) hLA.2.2.2 ha
  have hm8 : min n 8 = n := by lia
  rw [hm8, show off x.ls j + P.length + 6 + n - n = off x.ls j + P.length + 6 by lia] at hcx
  have hDl : n ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by rw [List.length_drop]; lia
  rw [hcx] at hne
  obtain ⟨l, hl, hd, hnd, hclz⟩ := tail_short (by lia) h8 hDl hne
  have h48' : (x.L.drop (off x.ls j + P.length + 6))[0]'(by lia) ≠ 0x30#8 := by
    rw [List.getElem?_eq_getElem (by lia), Option.getD_some] at h48
    rw [List.getElem_drop]; exact h48
  have hw := lp_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hneg : ∀ y : BitVec 64, -y = 0#64 - y := fun y => (BitVec.zero_sub y).symm
  have hln8 : l < 8 := by lia
  have hbit : s.regs.rcx.toBitVec &&& -s.regs.rcx.toBitVec ≠ 0#64 := by
    intro e
    rw [hcx, hneg] at e
    rw [e] at hclz
    have h1 := congrArg BitVec.toNat hclz
    rw [BitVec.toNat_ofNat, show (63#64 - BitVec.clz (0#64 : BitVec 64)).toNat = 18446744073709551615 by decide] at h1
    lia
  have hE : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec +
      BitVec.setWidth 32 (63#64 - BitVec.clz (s.regs.rcx.toBitVec &&& -s.regs.rcx.toBitVec)) >>> 3) = BitVec.ofNat 64 l := by
    rw [hcx, hneg, hclz, h10, BitVec.add_comm, short_ecx (n := n) (m := n) h8 (Nat.le_refl _) (by lia) (by lia) hl, Nat.sub_self, Nat.add_zero]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  xstep 7
  rw [hE]
  xstep 2
  ·
    xcut (.ffar2 j p q g c0 t0 P a)
    · exact ⟨h0.same, ⟨hArg, hwP, hav, hsi, hB⟩, hca⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hle1
  have h2 : 2 ≤ l := by
    have : ∀ l : Fin 9, (BitVec.setWidth 32 (BitVec.ofNat 64 l.1)).sle 1#32 = false → 2 ≤ l.1 := by decide
    exact this ⟨l, by lia⟩ hle1
  clear hle1 hE hbit hneg hclz hcx hne hw
  have hlD : l ≤ (x.L.drop (off x.ls j + P.length + 6)).length := by lia
  have hX := tail_win (L := x.L) (o := off x.ls j + P.length + 6) (n := l) h2 (by lia) (by lia) (by lia) (pre_fn h2 (by lia) (by lia) hK)
  have hXe : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (P.length + (6 + l - 8))) x.L)) =
      win x.L (off x.ls j + P.length + 6 + l - 8) := by
    rw [show off x.ls j + (P.length + (6 + l - 8)) = off x.ls j + P.length + 6 + l - 8 by lia]
  have hC : s.regs.rdx.toBitVec + BitVec.ofNat 64 l - 2#64 = lpAt x j (P.length + (6 + l - 8)) := by
    rw [hB, show P.length + (6 + l - 8) = P.length + (l - 2) by lia]
    have e : BitVec.ofNat 64 l - 2#64 = BitVec.ofNat 64 (l - 2) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have e2 : ∀ a b : BitVec 64, a + b - 2#64 = a + (b - 2#64) := by intro a b; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e2, e]; simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]
  have rC := rd (6 + l - 8) .W64 _ hC (by simp only [Width.bytes]; lia)
  have kC := rk (6 + l - 8) 8 _ hC (by lia)
  xstep 1
  clear rC kC
  have mT := lp_tails (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (congrArg _ h14) h2 (show l ≤ 8 by lia)
  have w1 := lp_tailok hLP (show l ≤ 8 by lia)
  xstep 1
  clear mT w1
  rw [hXe, hX]
  obtain ⟨X, hXd⟩ : ∃ X, X = xw (padB l (x.L.drop (off x.ls j + P.length + 6))) := ⟨_, rfl⟩
  rw [← hXd]
  have hw := lp_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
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
  obtain ⟨hNF, hfold⟩ := tail_full h2 (by lia) hlD (tail_dig (by lia) hlD hd) h48'
  rw [hy2, hy1, hXd, ← ConLecheX86.Prove.F1.Swar.fold.eq_1, hfold]
  clear hy1 hy2 hXd hX hXe hnd
  generalize hv : val (x.L.drop (off x.ls j + P.length + 6)) l = v at hNF hfold ⊢
  have hv32 : v < 2 ^ 32 := Nat.lt_of_lt_of_le hNF.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show l ≤ 9 by lia)) (by decide))
  xstep 4
  ·
    xcut (.gen j p q g c0 t0)
    · exact h0.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hlt
  rw [h0.r9] at hlt
  have hvs : v < p.exprs.size := by
    have := (ult_nat (by lia)).1 hlt
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this
  have mM := lp_map (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (v := v) h0.r8 (show v < q.ids.ex.cells.length by lia) hv32
  have wM := lp_mapok hEx h0.r8 (show v < q.ids.cap by lia) hv32
  clear hw hlt
  have h28 := h0.lt28
  have mK := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (S := s.regs.r8.toBitVec) (idx := BitVec.ofNat 64 v) (v := v) h0.r8 h0.xlen rfl (show v < q.ids.xl by have := h0.bigx; lia)
  have wK := RdOK.of_wr (lp_exmok (S := s.regs.r8.toBitVec) (idx := BitVec.ofNat 64 v) (v := v) (acc_xm hacc) h0.r8 h0.xlen rfl (by have := h0.bigx; lia))
  xstep 1
  clear mK wK
  xstep 1
  xrun hk
  obtain ⟨P', hF, hwF, hlF⟩ := lp_fnok hArg hwP hK hNF hlD (by lia)
  xcut (.ie2 j p q g c0 t0 P' a v)
  · refine ⟨h0.same, ⟨hF, hwF, hav, hvs, hsi, rfl, ?_⟩, hca, _, rfl, h0.cov_at hvs⟩
    rw [hlF]
    show s.regs.rdx.toBitVec + BitVec.ofNat 64 l - 8#64 - s.regs.r10.toBitVec + BitVec.ofNat 64 (n + 6) = _
    exact short_end hB h10
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2
