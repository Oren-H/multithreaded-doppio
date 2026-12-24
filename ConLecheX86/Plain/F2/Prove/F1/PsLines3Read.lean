import ConLecheX86.Plain.F2.Prove.F1.PsLines3Exit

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

/-- A word of the loop may be read. -/
theorem lp_rd {S : BitVec 64} (h : WrOK (S + 2425088#64) 152) (o n : Nat) (h1 : 2425088 ≤ o) (h2 : o + n ≤ 2425240) :
    RdOK (S + BitVec.ofNat 64 o) n := by
  refine RdOK.of_wr (h.within ?_)
  have e : (S + BitVec.ofNat 64 o - (S + 2425088#64)).toNat = o - 2425088 := by
    rw [show S + BitVec.ofNat 64 o - (S + 2425088#64) = BitVec.ofNat 64 o - 2425088#64 by generalize BitVec.ofNat 64 o = y; bv_omega,
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]; omega

theorem lpAt_eq {x : LsArgs V (withTab W)} {j a b : Nat} (h : a = b) : lpAt x j a = lpAt x j b := by rw [h]

/-- Byte `i` of the line behind a register that holds the line's byte `a`. -/
theorem lpAt_add {x : LsArgs V (withTab W)} {j a c : Nat} {r : BitVec 64} (h : r = lpAt x j a) : r + BitVec.ofNat 64 c = lpAt x j (a + c) := by
  rw [h]; simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]

theorem lpAt_r10 {x : LsArgs V (withTab W)} {j a c n : Nat} {r r10 : BitVec 64} (h : r = lpAt x j a) (h10 : r10 = BitVec.ofNat 64 n - 8#64)
    (hc : 8 ≤ n + c) : r + r10 + BitVec.ofNat 64 c = lpAt x j (a + (n + c - 8)) := by
  have e : BitVec.ofNat 64 n - 8#64 + BitVec.ofNat 64 c = BitVec.ofNat 64 (n + c - 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [BitVec.add_assoc, h10, e, h]; simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]

theorem LpStW.r10n {kw : List UInt8} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h3 : 3 ≤ n) (h9 : n ≤ 9) : s.regs.r10.toBitVec = BitVec.ofNat 64 n - 8#64 := by
  obtain ⟨d1, d2, h1, -⟩ := h.due
  rw [h.r10, h1, sext_off h3 h9]

theorem LpStW.same {kw : List UInt8} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (hrsp : s'.regs.rsp = s.regs.rsp := by rfl) (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl)
    (hdf : s'.df = s.df := by rfl) (hk : Kept s s' := by exact ⟨rfl, rfl, rfl, rfl⟩) (hbp : s'.regs.rbp = s.regs.rbp := by rfl)
    (hbx : s'.regs.rbx = s.regs.rbx := by rfl) (h8 : s'.regs.r8 = s.regs.r8 := by rfl) (h9 : s'.regs.r9 = s.regs.r9 := by rfl)
    (h10 : s'.regs.r10 = s.regs.r10 := by rfl) (h11 : s'.regs.r11 = s.regs.r11 := by rfl) (h12 : s'.regs.r12 = s.regs.r12 := by rfl)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) : LpStW kw LG room dc x t n j p q g s' :=
  ⟨h.core.same hrsp h14 h15 hdf hk hbp, h.lt, h.win, by rw [hbx]; exact h.rbx, by rw [h8]; exact h.r8, by rw [h9]; exact h.r9, by rw [h10]; exact h.r10,
    by rw [h11]; exact h.r11, by rw [h11]; exact h.top, by rw [h13]; exact h.due, by rw [h12]; exact h.last, h.low, h.cnt⟩

/-- **The last id by its image**: the window that ends where a number of `n` digits at byte `a` of the line would is `r12`. -/
theorem LpStW.last_hit {kw : List UInt8} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h3 : 3 ≤ n) (h8 : n ≤ 8) {o : Nat} (ho : 5 ≤ o) (hL : o + 9 ≤ x.L.length) (hc : x.L[o - 1]'(by omega) = 0x3A#8)
    (hw : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (o + n - 8) = s.regs.r12.toBitVec) : NumAt (x.L.drop o) n (p.exprs.size - 1) :=
  (h.last.1.hit h3 (by omega) ho hL hc hw (fun h9 => by omega)).numAtPlain

omit [XHost] in
/-- The bytes before the function's number are the end of `,"fn":`. -/
theorem pre_fn {L : List (BitVec 8)} {o n : Nat} (h2 : 2 ≤ n) (h8 : n ≤ 8) (hL : o + 6 ≤ L.length) (h : Win (bytesU L) o kApp1) :
    (L.drop (o + 6 + n - 8)).take (8 - n) = preB n := by
  have e6 : (L.drop o).take 6 = bFn := by
    unfold Win at h
    rw [← ConLecheX86.Prove.F1.PsLines.bytesU_drop] at h
    have h' : bytesU ((L.drop o).take 6) = kApp1 := by rw [bytesU, List.map_take]; exact h
    have h2 := congrArg (List.map UInt8.toBitVec) h'
    rw [ConLecheX86.Hand.Prove.F1.PsLinesPred2.map_toBitVec_bytesU] at h2
    exact h2
  rw [preB, ← e6, List.drop_take, List.drop_drop, show o + 6 + n - 8 = o + (n - 2) by omega, show 8 - n = 6 - (n - 2) by omega]

/-- The loop's words and the kept text `,"fn":` as they are read: one closed fact, so that the search for an assumption does not meet nine reads at once. -/
@[irreducible] def LpW (Q : DataMem → Prop) (S r fw : BitVec 64) (n : Nat) : Prop :=
  X86WP.MemRd Q r .W64 fw ∧ X86WP.MemRd Q (S + 2425120#64) .W64 (tailW n) ∧
    X86WP.MemRd Q (S + 2425128#64) .W64 8536140394893047414#64 ∧ X86WP.MemRd Q (S + 2425136#64) .W64 9259542123273814144#64 ∧
    X86WP.MemRd Q (S + 2425144#64) .W64 71777214294589695#64 ∧ X86WP.MemRd Q (S + 2425152#64) .W64 281470681808895#64 ∧
    X86WP.MemRd Q (S + 2425160#64) .W64 42949672960001#64 ∧ X86WP.MemRd Q (S + 2425168#64) .W64 2481606957173770877#64 ∧
    X86WP.MemRd Q (S + 2425176#64) .W64 4189024344361564986#64

section
unseal LpW
variable {Q : DataMem → Prop} {S r fw : BitVec 64} {n : Nat}
omit [XHost] in theorem LpW.fn (h : LpW Q S r fw n) : X86WP.MemRd Q r .W64 fw := h.1
omit [XHost] in theorem LpW.tail (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425120#64) .W64 (tailW n) := h.2.1
omit [XHost] in theorem LpW.w76 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425128#64) .W64 8536140394893047414#64 := h.2.2.1
omit [XHost] in theorem LpW.w80 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425136#64) .W64 9259542123273814144#64 := h.2.2.2.1
omit [XHost] in theorem LpW.m1 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425144#64) .W64 71777214294589695#64 := h.2.2.2.2.1
omit [XHost] in theorem LpW.m2 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425152#64) .W64 281470681808895#64 := h.2.2.2.2.2.1
omit [XHost] in theorem LpW.m3 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425160#64) .W64 42949672960001#64 := h.2.2.2.2.2.2.1
omit [XHost] in theorem LpW.app (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425168#64) .W64 2481606957173770877#64 := h.2.2.2.2.2.2.2.1
omit [XHost] in theorem LpW.arg (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425176#64) .W64 4189024344361564986#64 := h.2.2.2.2.2.2.2.2

theorem lp_reads {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {n : Nat} {S : BitVec 64} (hS : S = t.regs.r14.toBitVec) :
    LpW (Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t q g r)) S r g.fn n := by
  subst hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact MemRd.of_pts64 (by simp only [LoopMem, LpCells, LpWords]; xent)
end

omit [XHost] in
theorem map_off (b : BitVec 64) {v : Nat} (hv : v < 2 ^ 32) : (b + BitVec.ofNat 64 v * 4#64 - b).toNat = 4 * v := by
  rw [show b + BitVec.ofNat 64 v * 4#64 - b = BitVec.ofNat 64 v * 4#64 by generalize BitVec.ofNat 64 v * 4#64 = z; bv_omega,
    BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The map read at a number below its length. -/
theorem lp_map {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r r8 : BitVec 64} {v : Nat} (h8 : r8 = q.ids.ex.base) (hv : v < q.ids.ex.cells.length) (hv' : v < 2 ^ 32) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (r8 + BitVec.ofNat 64 v * 4#64) .W32 (exAt q.ids v) := by
  subst h8
  have h := MemRd.of_words32_in (P := LoopMem dc x R ra t q g r) (a := q.ids.ex.base) (vs := q.ids.ex.cells)
    (by dsimp only [LoopMem, PCells, IdCells, toW]; xent) (map_off q.ids.ex.base hv') (by omega) (by omega)
  rwa [show 4 * v / 4 = v by omega] at h

/-- And its access. -/
theorem lp_mapok {b r8 : BitVec 64} {c v : Nat} (h : WrOK b (4 * c)) (h8 : r8 = b) (hv : v < c) (hv' : v < 2 ^ 32) :
    RdOK (r8 + BitVec.ofNat 64 v * 4#64) 4 := by
  subst h8
  exact RdOK.of_wr (h.within (by rw [map_off r8 hv']; omega))

omit [XHost] in
/-- A byte that is not `b` as the compare says it. -/
theorem byte_ne {L : List (BitVec 8)} {o a i : Nat} {b : BitVec 8} (e : a = o + i) (h : o + i < L.length)
    (hb : (wordOfBytes .W8 ((L.drop a).take 1) == b) = false) : (L.drop o)[i]'(by rw [List.length_drop]; omega) ≠ b := by
  subst e
  have h1 := ConLecheX86.Prove.F1.wob8_at h
  rw [List.getElem_drop]
  intro e
  rw [e] at h1
  rw [BitVec.eq_of_toNat_eq h1] at hb
  simp at hb

/-- **The line up to the end of the function's number.** -/
theorem lp_fnok {L : List (BitVec 8)} {o m a f : Nat} {P : List UInt8} (hA : ArgOK P a) (hW : Win (bytesU L) o P)
    (hK : Win (bytesU L) (o + P.length) kApp1) (hN : NumAt (L.drop (o + P.length + 6)) m f) (hm : m ≤ (L.drop (o + P.length + 6)).length)
    (h19 : m ≤ 19) :
    ∃ P', FnOK P' a f ∧ Win (bytesU L) o P' ∧ P'.length = P.length + 6 + m := by
  obtain ⟨sA, rfl, hsA⟩ := hA
  refine ⟨kApp0 ++ sA ++ kApp1 ++ bytesU ((L.drop (o + (kApp0 ++ sA).length + 6)).take m), ⟨sA, _, rfl, hsA, hN.text hm h19⟩,
    win_app' (win_app' hW hK rfl) (win_lend hm) (by rw [List.length_append (as := kApp0 ++ sA) (bs := kApp1), show kApp1.length = 6 from rfl]; omega), ?_⟩
  rw [List.length_append (as := kApp0 ++ sA ++ kApp1), List.length_append (as := kApp0 ++ sA) (bs := kApp1), bytesU_take_length hm, show kApp1.length = 6 from rfl]

set_option maxHeartbeats 4000000 in
theorem x_on {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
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
  have hEx := hacc.2.2.1.2.2.1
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
    · exact ⟨h0.same, hArg, hwP, by omega, hsi, by rw [hPl]; exact hB⟩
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
  have wM := lp_mapok hEx h0.r8 (show v < q.ids.cap by omega) hv32
  xstep 1
  xrun hk stops ["ps_plain__x_ie1"]
  obtain ⟨P', hF, hwF, hlF⟩ := lp_fnok hArg hwP (by rw [hPl]; exact hK) (by rw [hPl]; exact hNF) (by rw [hPl]; exact hDl) (by omega)
  xcut (.ie1 j p q g c0 t0 P' (p.exprs.size - 1) v)
  · refine ⟨h0.same, ⟨hF, hwF, by omega, hvs, hsi, rfl, ?_⟩, Or.inl rfl⟩
    rw [hlF, hPl]
    exact (lpAt_add hB).trans (lpAt_eq (by omega))
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
