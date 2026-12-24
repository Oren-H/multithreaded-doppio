import ConLecheX86.F2.Prove.F1.PsLines3Read
import ConLecheX86.F2.Prove.F1.PsLines3Exit
import ConLecheX86.Prove.F1.SwarBsr
import ConLecheX86.Prove.F1.PsNatRun
import ConLecheX86.F2.Prove.F1.PsLines3MoreCode
import ConLecheX86.F2.Prove.F1.PsLines6MidTy
import ConLecheX86.F2.Prove.F1.PsLines2TabMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win win_prefix in_bytes rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {r : BitVec 64}

theorem wpS_num4 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {i : Nat} {w : BitVec 64} {v l k : BitVec 32}
    (hS : s.regs.r14.toBitVec = t.regs.r14.toBitVec) (hTA : RdTabAcc s.regs.r14.toBitVec) (hi : s.regs.rdi.toBitVec.toNat = i) (hi' : i < 4096)
    (hw : s.regs.rax.toBitVec = w) (hl : BitVec.setWidth 32 s.regs.rdx.toBitVec = l) (hv : BitVec.setWidth 32 s.regs.rsi.toBitVec = v)
    (hk : BitVec.setWidth 32 s.regs.rcx.toBitVec = k) (hkn : g.kn.length = 4096) (hvn : g.vn.length = 8192) (hmn : g.mn.length = 4096)
    (h : wpS rest Q E s (Satisfies (LoopMem dc x R ra t q { g with kn := g.kn.set i w, vn := (g.vn.set (2 * i) v).set (2 * i + 1) l, mn := g.mn.set i k } r))) :
    wpS (⸨prog|
      movq %rax, 2097152(%r14,%rdi,8)
      movl %edx, 2129924(%r14,%rdi,8)
      movl %esi, 2129920(%r14,%rdi,8)
      movl %ecx, 3112960(%r14,%rdi,4)⸩ ++ rest) Q E s (Satisfies (LoopMem dc x R ra t q g r)) := by
  subst hi hw hv hl hk
  rw [List.set_comm _ _ (by lia)] at h
  have w1 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.rdi.toBitVec * 8#64 + 2097152#64) 8 := tab_wrok hTA 2097152 8 (by lia) (by lia)
  have w2 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.rdi.toBitVec * 8#64 + 2129920#64) 4 := tab_wrok hTA 2129920 4 (by lia) (by lia)
  have w3 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.rdi.toBitVec * 8#64 + 2129924#64) 4 := tab_wrok hTA 2129924 4 (by lia) (by lia)
  have w4 : WrOK (s.regs.r14.toBitVec + s.regs.rdi.toBitVec * 4#64 + 3112960#64) 4 := hTA.1.2.within (by rw [mk_num_at _ (by lia)]; lia)
  have m1 := num_put_key (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := r) (idx := s.regs.rdi.toBitVec) (S := s.regs.r14.toBitVec) hS s.regs.rax.toBitVec (by lia)
  have m2 := num_put_len (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := { g with kn := g.kn.set s.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec }) (r := r)
    (idx := s.regs.rdi.toBitVec) (S := s.regs.r14.toBitVec) hS (BitVec.setWidth 32 s.regs.rdx.toBitVec) (by show 2 * _ + 1 < g.vn.length; lia)
  have m3 := num_put_val (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q)
    (g := { g with kn := g.kn.set s.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec, vn := g.vn.set (2 * s.regs.rdi.toBitVec.toNat + 1) (BitVec.setWidth 32 s.regs.rdx.toBitVec) }) (r := r)
    (idx := s.regs.rdi.toBitVec) (S := s.regs.r14.toBitVec) hS (BitVec.setWidth 32 s.regs.rsi.toBitVec) (by show _ < (g.vn.set _ _).length; rw [List.length_set]; lia)
  have m4 := lm_num_wr (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q)
    (g := { g with kn := g.kn.set s.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec, vn := (g.vn.set (2 * s.regs.rdi.toBitVec.toNat + 1) (BitVec.setWidth 32 s.regs.rdx.toBitVec)).set (2 * s.regs.rdi.toBitVec.toNat) (BitVec.setWidth 32 s.regs.rsi.toBitVec) }) (r := r)
    (idx := s.regs.rdi.toBitVec) (S := s.regs.r14.toBitVec) hS hmn (by lia) (BitVec.setWidth 32 s.regs.rcx.toBitVec)
  show wpS (_ :: _ :: _ :: _ :: rest) Q E s _
  xstep 4
  exact h
end

set_option maxHeartbeats 8000000 in
theorem x_digs [LinesMore] (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (_ : 6 ≤ n) (_ : n ≤ 8)
    (_ : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.digs j p q g c0 t0) := by
  obtain ⟨_, hk⟩ := LinesMore.here
  xenter hk
  obtain ⟨h0, hax, hcx⟩ := hpre
  have hslow : ∀ s' : MachineData, LpSt LG room dc x t n j p q g s' → s'.regs.rsp = s.regs.rsp →
      ExitS (fun a s' => Runs a s' ((xcuts LG room dc x R ra t n).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 19)))
        (Kraken.Labels.label! "ps_lines__x_slow") s' (Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := by
    intro s' h hr
    rw [← hr]
    xcut (.slow j p q g c0 t0)
    · exact h.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  have htab : ∀ (g' : Rd) (d i : Nat) (s' : MachineData), LpSt LG room dc x t n j p q g' s' → LpNum x j p q d i s' → s'.regs.rsp = s.regs.rsp →
      ExitS (fun a s' => Runs a s' ((xcuts LG room dc x R ra t n).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 19)))
        (Kraken.Labels.label! "ps_lines__x_tab_in") s' (Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q c0 t0) g' s.regs.rsp.toBitVec)) := by
    intro g' d i s' h hn hr
    rw [← hr]
    xcut (.tabin j p q g' c0 t0 d i)
    · exact ⟨h.same, hn⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, hst⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hEx := acc_ex hacc
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have hXA := acc_xm hacc
  have hSS : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg _ h14
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by lia)
  have hD : s.regs.rbx.toBitVec + 14#64 = lpAt x j 14 := (lpAt_add h0.rbx).trans (lpAt_eq (by lia))
  have rD := rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + 14) .W8
      (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; lia) hD
  have kD := rd_at_off (n := 1) hrL (o := off x.ls j + 14) (by lia) hLA.2.2.2 hD
  have hDl : 8 ≤ (x.L.drop (off x.ls j + 14)).length := by rw [List.length_drop]; lia
  xstep 5
  rw [hax, show win x.L (off x.ls j + 14) ^^^ 3472328296227680304#64 = xw (x.L.drop (off x.ls j + 14)) from rfl]
  xstep 2
  ·
    exact hslow _ h0.same rfl
  rename_i h48
  have h48' := byte_ne (o := off x.ls j + 14) (i := 0) (by lia) (by lia) h48
  clear rD kD h48
  xstep 5
  rw [← mk.eq_1]
  xstep 1
  ·
    exact hslow _ h0.same rfl
  rename_i hz0
  obtain ⟨d, hd8, hd, hnd, -⟩ := ConLecheX86.Prove.F1.PsNat.entry_n hDl hz0
  have hp := pos_bswap_mk hDl hd8 hd hnd
  have hne := bswap_mk_ne hDl hd8 hd hnd
  have hf := fun h1 => fold_short hDl (n := d) h1 hd8 hd
  generalize mk (x.L.drop (off x.ls j + 14)) = M at hp hne ⊢
  generalize xw (x.L.drop (off x.ls j + 14)) = X at hf ⊢
  xstep 3
  generalize BitVec.setWidth 32 (63#64 - (X86WP.bswap64 M).clz) ^^^ 63#32 = E0 at hp ⊢
  xstep 1
  ·
    have h : ∀ (a b c : BitVec 64) (f : StatusFlags), ExitS (fun a s' => Runs a s' ((xcuts LG room dc x R ra t n).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 19)))
        (Kraken.Labels.label! "ps_lines__x_slow") { s with regs := { s.regs with rcx := ⟨a⟩, rdx := ⟨b⟩, rsi := ⟨c⟩, rdi := s.regs.rcx }, status := f }
        (Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := fun a b c f => hslow _ h0.same rfl
    exact h _ _ _ _
  rename_i h7
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
    · exact h
  have hNA := NumAt.of_isD hd1 (by lia) hd (Or.inl h48')
  xstep 2
  rw [advance8 hp hd8]
  xstep 2
  rw [shift_count8 hp hd1 hd8]
  xstep 11
  rw [← Swar.fold.eq_1, hf hd1]
  clear hf hp hne hz0 h7 hd hnd
  generalize val (x.L.drop (off x.ls j + 14)) d = i at hNA ⊢
  have hi32 : i < 2 ^ 32 := Nat.lt_of_lt_of_le hNA.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show d ≤ 9 by lia)) (by decide))
  xstep 2
  ·
    exact hslow _ h0.same rfl
  rename_i hlt
  rw [h0.r9] at hlt
  have hvs : i < p.exprs.size := by
    have := (ult_nat (by lia)).1 hlt
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this
  have hbx := h0.bigx
  have m4 := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (idx := BitVec.ofNat 64 i) h0.r8 h0.xlen rfl (show i < q.ids.xl by lia)
  have a4 := RdOK.of_wr (lp_exmok (idx := BitVec.ofNat 64 i) hXA h0.r8 h0.xlen rfl (show i < q.ids.xl by lia))
  xstep 1
  clear m4 a4
  have mM := lp_map (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (v := i) h0.r8 (show i < q.ids.ex.cells.length by lia) hi32
  have wM := lp_mapok hEx h0.r8 (show i < q.ids.cap by lia) hi32
  xstep 1
  clear mM wM
  have hcM := h0.cov_at hvs
  obtain ⟨m, hmE⟩ : ∃ m, m = q.ids.exm.getD i 0#32 := ⟨_, rfl⟩
  rw [show (qSt q c0 t0).ids.exm.getD i 0#32 = m from hmE.symm]
  rw [← hmE] at hcM
  clear hmE
  have hlim := rdTab_rd hTA 2424888 8 (by decide) (by decide)
  have mL := lp_lim (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec) hSS
  xstep 2
  ·
    exact htab g d i _ h0.same ⟨by lia, hNA, hvs, rfl, rfl, m, rfl, hcM⟩ rfl
  rename_i hlm
  clear mL hlim
  have hl8 : g.lim = 8#64 := by
    rcases hst.lim with h | h
    · rw [h] at hlm
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hlm
      lia
    · exact h
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + 14))
  have hcn : s.regs.rcx.toBitVec.toNat = slot 12 (win x.L (off x.ls j + 14)) := by rw [hcx]; exact slot12 _
  have hgood := NumAt.good (c := p.exprs.size) (m := exAt q.ids) (L := x.L) (o := off x.ls j + 14) (by lia) (by lia) hNA hvs
  have hst' := hst.putNum (k := m) hgood.2 ⟨hgood.1, hcM⟩ (by rw [hl8]; decide)
  refine wpS_num4 (rest := ⸨prog|
      jmp ps_lines__x_tab_in⸩) (i := slot 12 (win x.L (off x.ls j + 14))) (w := win x.L (off x.ls j + 14)) (v := exAt q.ids i) (l := BitVec.ofNat 32 d) (k := m)
    hSS hTA hcn hslt hax ?_ ?_ ?_ hst.num.lk hst.num.lv hst.num.lm ?_
  · show BitVec.setWidth 32 (BitVec.ofNat 64 d) = BitVec.ofNat 32 d
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (exAt q.ids i)) = exAt q.ids i
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  · show BitVec.setWidth 32 (BitVec.setWidth 64 m) = m
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  xstep 1
  exact htab _ d i _ (h0.setNum hst').same ⟨by lia, hNA, hvs, rfl, rfl, m, rfl, hcM⟩ rfl

set_option maxHeartbeats 8000000 in
theorem z_digs [LinesMore] (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (_ : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.digs j p q g c0 t0) := by
  obtain ⟨_, hk⟩ := LinesMore.here
  xenter hk
  obtain ⟨h0, hax, hcx⟩ := hpre
  have hslow : ∀ s' : MachineData, LpSt LG room dc x t 9 j p q g s' → s'.regs.rsp = s.regs.rsp →
      ExitS (fun a s' => Runs a s' ((zcuts LG room dc x R ra t w v).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 19)))
        (Kraken.Labels.label! "ps_lines__z_slow") s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := by
    intro s' h hr
    rw [← hr]
    xcut (.slow j p q g c0 t0)
    · exact h.same
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  have htab : ∀ (g' : Rd) (d i : Nat) (s' : MachineData), LpSt LG room dc x t 9 j p q g' s' → LpNum x j p q d i s' → s'.regs.rsp = s.regs.rsp →
      ExitS (fun a s' => Runs a s' ((zcuts LG room dc x R ra t w v).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 19)))
        (Kraken.Labels.label! "ps_lines__z_tab_in") s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g' s.regs.rsp.toBitVec)) := by
    intro g' d i s' h hn hr
    rw [← hr]
    xcut (.tabin j p q g' c0 t0 d i)
    · exact ⟨h.same, hn⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, hst⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hEx := acc_ex hacc
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have hXA := acc_xm hacc
  have hSS : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg _ h14
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by lia)
  have hD : s.regs.rbx.toBitVec + 14#64 = lpAt x j 14 := (lpAt_add h0.rbx).trans (lpAt_eq (by lia))
  have rD := rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + 14) .W8
      (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; lia) hD
  have kD := rd_at_off (n := 1) hrL (o := off x.ls j + 14) (by lia) hLA.2.2.2 hD
  have hDl : 8 ≤ (x.L.drop (off x.ls j + 14)).length := by rw [List.length_drop]; lia
  xstep 5
  rw [hax, show win x.L (off x.ls j + 14) ^^^ 3472328296227680304#64 = xw (x.L.drop (off x.ls j + 14)) from rfl]
  xstep 2
  ·
    exact hslow _ h0.same rfl
  rename_i h48
  have h48' := byte_ne (o := off x.ls j + 14) (i := 0) (by lia) (by lia) h48
  clear rD kD h48
  xstep 5
  rw [← mk.eq_1]
  xstep 1
  ·
    exact hslow _ h0.same rfl
  rename_i hz0
  obtain ⟨d, hd8, hd, hnd, -⟩ := ConLecheX86.Prove.F1.PsNat.entry_n hDl hz0
  have hp := pos_bswap_mk hDl hd8 hd hnd
  have hne := bswap_mk_ne hDl hd8 hd hnd
  have hf := fun h1 => fold_short hDl (n := d) h1 hd8 hd
  generalize mk (x.L.drop (off x.ls j + 14)) = M at hp hne ⊢
  generalize xw (x.L.drop (off x.ls j + 14)) = X at hf ⊢
  xstep 3
  generalize BitVec.setWidth 32 (63#64 - (X86WP.bswap64 M).clz) ^^^ 63#32 = E0 at hp ⊢
  xstep 1
  ·
    have h : ∀ (a b c : BitVec 64) (f : StatusFlags), ExitS (fun a s' => Runs a s' ((zcuts LG room dc x R ra t w v).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 19)))
        (Kraken.Labels.label! "ps_lines__z_slow") { s with regs := { s.regs with rcx := ⟨a⟩, rdx := ⟨b⟩, rsi := ⟨c⟩, rdi := s.regs.rcx }, status := f }
        (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := fun a b c f => hslow _ h0.same rfl
    exact h _ _ _ _
  rename_i h7
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
    · exact h
  have hNA := NumAt.of_isD hd1 (by lia) hd (Or.inl h48')
  xstep 2
  rw [advance8 hp hd8]
  xstep 2
  rw [shift_count8 hp hd1 hd8]
  xstep 11
  rw [← Swar.fold.eq_1, hf hd1]
  clear hf hp hne hz0 h7 hd hnd
  generalize val (x.L.drop (off x.ls j + 14)) d = i at hNA ⊢
  have hi32 : i < 2 ^ 32 := Nat.lt_of_lt_of_le hNA.lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show d ≤ 9 by lia)) (by decide))
  xstep 2
  ·
    exact hslow _ h0.same rfl
  rename_i hlt
  rw [h0.r9] at hlt
  have hvs : i < p.exprs.size := by
    have := (ult_nat (by lia)).1 hlt
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this
  have hbx := h0.bigx
  have m4 := lp_exm (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (idx := BitVec.ofNat 64 i) h0.r8 h0.xlen rfl (show i < q.ids.xl by lia)
  have a4 := RdOK.of_wr (lp_exmok (idx := BitVec.ofNat 64 i) hXA h0.r8 h0.xlen rfl (show i < q.ids.xl by lia))
  xstep 1
  clear m4 a4
  have mM := lp_map (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (v := i) h0.r8 (show i < q.ids.ex.cells.length by lia) hi32
  have wM := lp_mapok hEx h0.r8 (show i < q.ids.cap by lia) hi32
  xstep 1
  clear mM wM
  have hcM := h0.cov_at hvs
  obtain ⟨m, hmE⟩ : ∃ m, m = q.ids.exm.getD i 0#32 := ⟨_, rfl⟩
  rw [show (qSt q c0 t0).ids.exm.getD i 0#32 = m from hmE.symm]
  rw [← hmE] at hcM
  clear hmE
  have hlim := rdTab_rd hTA 2424888 8 (by decide) (by decide)
  have mL := lp_lim (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec) hSS
  xstep 2
  ·
    exact htab g d i _ h0.same ⟨by lia, hNA, hvs, rfl, rfl, m, rfl, hcM⟩ rfl
  rename_i hlm
  clear mL hlim
  have hl8 : g.lim = 8#64 := by
    rcases hst.lim with h | h
    · rw [h] at hlm
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hlm
      lia
    · exact h
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + 14))
  have hcn : s.regs.rcx.toBitVec.toNat = slot 12 (win x.L (off x.ls j + 14)) := by rw [hcx]; exact slot12 _
  have hgood := NumAt.good (c := p.exprs.size) (m := exAt q.ids) (L := x.L) (o := off x.ls j + 14) (by lia) (by lia) hNA hvs
  have hst' := hst.putNum (k := m) hgood.2 ⟨hgood.1, hcM⟩ (by rw [hl8]; decide)
  refine wpS_num4 (rest := ⸨prog|
      jmp ps_lines__z_tab_in⸩) (i := slot 12 (win x.L (off x.ls j + 14))) (w := win x.L (off x.ls j + 14)) (v := exAt q.ids i) (l := BitVec.ofNat 32 d) (k := m)
    hSS hTA hcn hslt hax ?_ ?_ ?_ hst.num.lk hst.num.lv hst.num.lm ?_
  · show BitVec.setWidth 32 (BitVec.ofNat 64 d) = BitVec.ofNat 32 d
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (exAt q.ids i)) = exAt q.ids i
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  · show BitVec.setWidth 32 (BitVec.setWidth 64 m) = m
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  xstep 1
  exact htab _ d i _ (h0.setNum hst').same ⟨by lia, hNA, hvs, rfl, rfl, m, rfl, hcM⟩ rfl

end ConLecheX86.F2.Prove.F1.PsLines2
