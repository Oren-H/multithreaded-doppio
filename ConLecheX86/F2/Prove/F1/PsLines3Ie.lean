import ConLecheX86.F2.Prove.F1.PsLines3Fn
import ConLecheX86.F2.Prove.F1.PsLines3Top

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
theorem win_take1 {Z : List UInt8} {o : Nat} {c1 c2 : List UInt8} (h : Win Z o (c1 ++ c2)) : Win Z o c1 := by
  unfold Win at h ⊢
  have h' := congrArg (List.take c1.length) h
  rw [List.take_take, Nat.min_eq_left (by rw [List.length_append]; omega), List.take_left' rfl] at h'
  exact h'

/-- **The due id stands behind the function**: the two compares. -/
theorem LpSt.due_hit {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpSt LG room dc x t n j p q g s)
    (h3 : 3 ≤ n) (h9 : n ≤ 9) {o : Nat} (hrm : o + 64 ≤ x.L.length) (h1 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L o = g.ie)
    (h2 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (o + (n - 1)) = s.regs.r13.toBitVec) :
    Win (bytesU x.L) o kIe ∧ NumAt (x.L.drop (o + 7)) n p.exprs.size := by
  obtain ⟨d1, d2, -, hie, -, -, -, hdue, hd9⟩ := h.due
  obtain ⟨hw7, hd1⟩ := kIe_of8 (L := x.L) (o := o) (by omega) (h1.trans hie)
  have hcol : x.L[o + 7 - 1]'(by omega) = 0x3A#8 := win_byte (i := 6) hw7 (by decide) (by omega)
  exact ⟨hw7, (hdue.hit h3 h9 (o := o + 7) (by omega) (by omega) hcol (by rw [show o + 7 + n - 8 = o + (n - 1) by omega]; exact h2)
    (fun hn => by rw [hd1]; exact hd9 hn)).numAt⟩

/-- **The whole line, and the next one begins with `{"app":{"arg":`.** -/
theorem LpSt.line {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpSt LG room dc x t n j p q g s)
    (h9 : n ≤ 9) {P : List UInt8} {a f : Nat} (hF : FnOK P a f) (hW : Win (bytesU x.L) (off x.ls j) P) (ha : a < p.exprs.size) (hf : f < p.exprs.size)
    (hrm : off x.ls j + P.length + 64 ≤ x.L.length) (hw7 : Win (bytesU x.L) (off x.ls j + P.length) kIe)
    (hN : NumAt (x.L.drop (off x.ls j + P.length + 7)) n p.exprs.size)
    (h3 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (off x.ls j + P.length + 7 + n) = 2481606957173770877#64)
    (h4 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (off x.ls j + P.length + 7 + n + 8) = 4189024344361564986#64) :
    (∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a)) ∧
      (∃ hj : j < x.ls.length, 12 ≤ (x.ls[j]'(hj)).length + 1 ∧ (x.ls[j]'(hj)).length + 1 ≤ 64) ∧
      (j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kApp0) ∧ off x.ls (j + 1) = off x.ls j + P.length + n + 9 := by
  have hLA : LinesAt x.ls x.L := h.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hok := h.core.2.2.2.2.2.2.2.2.2.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hDl : n ≤ (x.L.drop (off x.ls j + P.length + 7)).length := by rw [List.length_drop]; omega
  have hI := hN.text hDl (by omega)
  have hl := bytesU_take_length hDl
  generalize hsI : bytesU ((x.L.drop (off x.ls j + P.length + 7)).take n) = sI at hI hl
  have hwI : Win (bytesU x.L) (off x.ls j) (P ++ kIe ++ sI) := by
    rw [← hsI]
    exact win_app' (win_app' hW hw7 rfl) (win_lend hDl) (by rw [List.length_append]; rfl)
  have hP : (P ++ kIe ++ sI).length = P.length + 7 + n := by rw [List.length_append, List.length_append, hl]; rfl
  have w16 : Win (bytesU x.L) (off x.ls j + P.length + 7 + n) ((kEnd1 ++ [10]) ++ kApp0) :=
    win_app' (c := [0x7D, 0x0A, 0x7B, 0x22, 0x61, 0x70, 0x70, 0x22]) (d := [0x3A, 0x7B, 0x22, 0x61, 0x72, 0x67, 0x22, 0x3A])
      (win_cmp (w := .W64) (n := 8) (by omega) rfl rfl h3 (by decide)) (win_cmp (w := .W64) (n := 8) (by omega) rfl rfl h4 (by decide)) rfl
  have hwE : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ sI ++ kEnd1) ++ [10]) := by
    rw [List.append_assoc (P ++ kIe ++ sI)]
    exact win_app' hwI (win_take1 w16) (by rw [hP]; omega)
  obtain ⟨hst, hoffn, hl12, -, hl51⟩ := appStep (room := room) hLA h.lt hF hF.nlf (by omega) (by omega) hI hwE
  have hlen1 := off_succ h.lt
  have hc1 : 1 ≤ (lpCnt g p.exprs.size).toInt := by rw [lpCnt_toInt h.low.1 h.low.2]; have := h.low.1; omega
  have c1 := h.cnt.bytes (by omega)
  refine ⟨fun _ => hst, ⟨h.lt, hl12, by omega⟩, ⟨?_, ?_⟩, by rw [hoffn, hl]; omega⟩
  · rcases Nat.lt_or_ge (j + 1) x.ls.length with h' | h'
    · exact h'
    · exfalso
      have e : j + 1 = x.ls.length := by have := h.lt; omega
      have := ConLecheX86.Prove.F1.PsLines.off_full x.ls
      rw [← e] at this; omega
  · have h' := win_drop2 w16
    rw [show off x.ls j + P.length + 7 + n + (kEnd1 ++ [(10 : UInt8)]).length = off x.ls (j + 1) by
      rw [hoffn, hl, show (kEnd1 ++ [(10 : UInt8)]).length = 2 from rfl]] at h'
    exact h'

/-- The places behind the function: `rdx` stands `n + 6` before its end. -/
theorem ie_adr {x : LsArgs V (withTab W)} {j a n c : Nat} {r r10 : BitVec 64} (h : r + BitVec.ofNat 64 (n + 6) = lpAt x j a)
    (h10 : r10 = BitVec.ofNat 64 n - 8#64) (h9 : n ≤ 9) (hc : 22 ≤ n + c) : r + r10 * 2#64 + BitVec.ofNat 64 c = lpAt x j (a + (n + c - 22)) := by
  have e1 : ∀ n : Fin 10, (BitVec.ofNat 64 n.1 - 8#64) * 2#64 + BitVec.ofNat 64 (22 - n.1) = BitVec.ofNat 64 (n.1 + 6) := by decide
  have e2 : BitVec.ofNat 64 c = BitVec.ofNat 64 (22 - n) + BitVec.ofNat 64 (n + c - 22) := by
    rw [BitVec.ofNat_add_ofNat]; congr 1; omega
  rw [e2, h10, ← BitVec.add_assoc, BitVec.add_assoc r, e1 ⟨n, by omega⟩, h]
  simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]

/-- The first of them. -/
theorem ie_adr0 {x : LsArgs V (withTab W)} {j a n : Nat} {r r10 : BitVec 64} (h : r + BitVec.ofNat 64 (n + 6) = lpAt x j a)
    (h10 : r10 = BitVec.ofNat 64 n - 8#64) : r + r10 + 14#64 = lpAt x j a := by
  have e6 : BitVec.ofNat 64 (n + 6) = BitVec.ofNat 64 n + 6#64 := (BitVec.ofNat_add_ofNat n 6).symm
  have e : ∀ r N : BitVec 64, r + (N - 8#64) + 14#64 = r + (N + 6#64) := by intro r N; bv_omega
  rw [h10, e, ← e6, h]

omit [XHost] in
/-- A node lies below the arena's top. -/
theorem kid_top {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeE h).isSome) : h + 3 ≤ img.top := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 := hok.wf2.span h ent hent
  have h2 := hok.top
  have h5 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := two_le_words ent.node; omega
  simp only [Handle] at h1
  omega

set_option maxHeartbeats 4000000 in
/-- The due id behind the function, the next line's head: the line is whole. -/
theorem x_ie2 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
    (P : List UInt8) (a f : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.ie2 j p q g c0 P a f) := by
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
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) w
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by omega) hLA.2.2.2 ha
  have hw := lp_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qNe q c0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hA0 := ie_adr0 hdx h10
  have hA1 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 21#64 = lpAt x j (P.length + (n - 1)) :=
    (ie_adr (c := 21) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA2 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 29#64 = lpAt x j (P.length + (7 + n)) :=
    (ie_adr (c := 29) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA3 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 37#64 = lpAt x j (P.length + (7 + n + 8)) :=
    (ie_adr (c := 37) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA4 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + n + 9) :=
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
  have r1 := rd (n - 1) .W64 _ hA1 (by simp only [Width.bytes]; omega)
  have k1 := rk (n - 1) 8 _ hA1 (by omega)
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
    rw [show off x.ls j + P.length + (n - 1) = off x.ls j + (P.length + (n - 1)) by omega]; exact hc2)
  clear hc1 hc2
  have hDl : n ≤ (x.L.drop (off x.ls j + P.length + 7)).length := by rw [List.length_drop]; omega
  have r2 := rd (7 + n) .W64 _ hA2 (by simp only [Width.bytes]; omega)
  have k2 := rk (7 + n) 8 _ hA2 (by omega)
  xstep 1
  clear r2 k2
  have m1 := hw.app
  have w1 := lp_rd hLP 2425168 8 (by decide) (by decide)
  xstep 1
  clear m1 w1
  have hEnd : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n p.exprs.size) := by
    rw [← hN.bytes]; exact win_app' hw7 (win_lend hDl) rfl
  xstep 1
  ·
    xcut (.fin j p q g c0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hEnd⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc3
  have r3 := rd (7 + n + 8) .W64 _ hA3 (by simp only [Width.bytes]; omega)
  have k3 := rk (7 + n + 8) 8 _ hA3 (by omega)
  xstep 1
  clear r3 k3
  have m2 := hw.arg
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
    rw [show off x.ls j + P.length + 7 + n = off x.ls j + (P.length + (7 + n)) by omega]; exact hc3) (by
    rw [show off x.ls j + P.length + 7 + n + 8 = off x.ls j + (P.length + (7 + n + 8)) by omega]; exact hc4)
  have hbx : lpAt x j (P.length + n + 9) = lpAt x (j + 1) 0 := by
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2; omega
  xrun hk stops ["ps_lines__x_any"]
  xcut (.any j p q g c0 a f)
  · exact ⟨⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hsi, hdi, hA4.trans hbx, h0.r10, h0.due, h0.low, h0.cnt⟩, h0.r9, h0.r8⟩
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

set_option maxHeartbeats 4000000 in
/-- The same when one of the two children is the last id: if its node is the arena's last, the new node is made at the top. -/
theorem x_ie1 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
    (P : List UInt8) (a f : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.ie1 j p q g c0 P a f) := by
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
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) w
      (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by omega) hLA.2.2.2 ha
  have hw := lp_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qNe q c0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hA0 := ie_adr0 hdx h10
  have hA1 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 21#64 = lpAt x j (P.length + (n - 1)) :=
    (ie_adr (c := 21) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA2 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 29#64 = lpAt x j (P.length + (7 + n)) :=
    (ie_adr (c := 29) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA3 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 37#64 = lpAt x j (P.length + (7 + n + 8)) :=
    (ie_adr (c := 37) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have hA4 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + n + 9) :=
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
  have r1 := rd (n - 1) .W64 _ hA1 (by simp only [Width.bytes]; omega)
  have k1 := rk (n - 1) 8 _ hA1 (by omega)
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
    rw [show off x.ls j + P.length + (n - 1) = off x.ls j + (P.length + (n - 1)) by omega]; exact hc2)
  clear hc1 hc2
  have hDl : n ≤ (x.L.drop (off x.ls j + P.length + 7)).length := by rw [List.length_drop]; omega
  have r2 := rd (7 + n) .W64 _ hA2 (by simp only [Width.bytes]; omega)
  have k2 := rk (7 + n) 8 _ hA2 (by omega)
  xstep 1
  clear r2 k2
  have m1 := hw.app
  have w1 := lp_rd hLP 2425168 8 (by decide) (by decide)
  xstep 1
  clear m1 w1
  have hEnd : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n p.exprs.size) := by
    rw [← hN.bytes]; exact win_app' hw7 (win_lend hDl) rfl
  xstep 1
  ·
    xcut (.fin j p q g c0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hEnd⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc3
  have r3 := rd (7 + n + 8) .W64 _ hA3 (by simp only [Width.bytes]; omega)
  have k3 := rk (7 + n + 8) 8 _ hA3 (by omega)
  xstep 1
  clear r3 k3
  have m2 := hw.arg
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
    rw [show off x.ls j + P.length + 7 + n = off x.ls j + (P.length + (7 + n)) by omega]; exact hc3) (by
    rw [show off x.ls j + P.length + 7 + n + 8 = off x.ls j + (P.length + (7 + n + 8)) by omega]; exact hc4)
  have hbx : lpAt x j (P.length + n + 9) = lpAt x (j + 1) 0 := by
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2; omega
  have hF := (show LpLine LG room dc x t n j p q g a f { s with regs := { s.regs with rbx := ⟨lpAt x (j + 1) 0⟩ } } from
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
  clear hLP hw hA0 hA1 hA2 hA3 rd rk hEnd
  have hrT : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + 72#64) .W64 (BitVec.ofNat 64 q.img.top) := by
    refine MemRd.of_pts64 (F := LoopFr dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q c0).vi (qNe q c0).ids (qNe q c0).wi g s.regs.rsp.toBitVec ∗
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
  refine lnode_wpS (nd := n) hLG hV (hF.same) (by omega) h8' h9 hax hmx w1 ?_
  clear w1 hrT
  intro s' p' q' hrsp hr14 hon hwr
  rw [← hr14] at w2
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q' c0) g s.regs.rsp.toBitVec))
      (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hr14, h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q' c0) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q' c0) g r) m := by
    intro r m e hm; subst e; exact hm
  have hjn := hnext.1
  xrun hk stops ["ps_lines__x_on", "ps_lines__x_wrap"]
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
