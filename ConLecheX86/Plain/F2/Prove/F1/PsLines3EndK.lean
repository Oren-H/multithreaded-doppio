import ConLecheX86.Plain.F2.Prove.F1.PsLines3Any
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Line
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Cuts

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
open _root_.ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length lf_not_mem_digitsN intText_digitsN)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- **The whole line**, the due id's digits seen, and the next line begins with `kn`. -/
theorem LpStW.line_of {kw kn : List UInt8} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h3 : 4 ≤ n) (h9 : n ≤ 9) {P : List UInt8} {a f : Nat} (hF : FnOK P a f) (hW : Win (bytesU x.L) (off x.ls j) P) (ha : a < p.exprs.size) (hf : f < p.exprs.size)
    (hwD : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ digitsN n p.exprs.size))
    (w8 : Win (bytesU x.L) (off x.ls j + P.length + 7 + n) ((kEnd1 ++ [10]) ++ kn)) :
    (∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a)) ∧
      (∃ hj : j < x.ls.length, 12 ≤ (x.ls[j]'(hj)).length + 1 ∧ (x.ls[j]'(hj)).length + 1 ≤ 128) ∧
      (j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kn) ∧ off x.ls (j + 1) = off x.ls j + P.length + n + 9 := by
  have hLA : LinesAt x.ls x.L := h.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hio := h.core.2.2.2.2.2.2.2.2.2.1.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  obtain ⟨d1, d2, -, -, -, -, -, hdue, -⟩ := h.due
  have hlow : 10 ^ (n - 1) ≤ p.exprs.size ∧ p.exprs.size < 10 ^ n := by
    cases hdue with
    | img _ _ h1 h2 _ => exact ⟨h1, h2⟩
    | dead h => omega
  have hI := digitsN_tx (n := n) (v := p.exprs.size) (by omega) (by omega) hlow.1 hlow.2
  have hl := digitsN_length n p.exprs.size
  have hwI : Win (bytesU x.L) (off x.ls j) (P ++ kIe ++ digitsN n p.exprs.size) := by
    rw [List.append_assoc]; exact win_app' hW hwD rfl
  have hP : (P ++ kIe ++ digitsN n p.exprs.size).length = P.length + 7 + n := by rw [List.length_append, List.length_append, hl]; rfl
  have hwE : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ digitsN n p.exprs.size ++ kEnd1) ++ [10]) := by
    rw [List.append_assoc (P ++ kIe ++ digitsN n p.exprs.size)]
    exact win_app' hwI (win_take1 w8) (by rw [hP]; omega)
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
  · have h' := win_drop2 w8
    rw [show off x.ls j + P.length + 7 + n + (kEnd1 ++ [(10 : UInt8)]).length = off x.ls (j + 1) by
      rw [hoffn, hl, show (kEnd1 ++ [(10 : UInt8)]).length = 2 from rfl]] at h'
    exact h'

set_option maxHeartbeats 4000000 in
/-- The next line begins like a lambda line. -/
theorem x_end {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8n : n ≤ 8)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
    (hN : j + 1 < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n) :
    (xcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t n).Region (fun st => Runs st.pc st.data T) (.fin j p q g c0 t0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have h10 := h0.r10n (by omega) (by omega)
  have hA4 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + n + 9) :=
    (ie_adr (c := 31) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have m1 := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (congrArg _ h14) 2425240 4189022105632443005#64
  have k1 := kt_ok (S := s.regs.r14.toBitVec) (by rw [h14]; exact hKt) 2425240
  xstep 3
  ·
    xcut (.finpi j p q g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD, hax⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc
  clear m1 k1
  rw [hax] at hc
  obtain ⟨hstep, hlen, hnext, hoff⟩ := h0.line_of (kn := kLamW) (by omega) (by omega) hFn hwP hav hfv hwD
    (win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide))
  have hbx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x (j + 1) 0 := by
    rw [hA4]
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2 <;> omega
  have hF32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = exAt q.ids f := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hA32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = exAt q.ids a := by
    rw [hsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hR32 : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = s.regs.r11.toBitVec.toNat := by
    rw [h0.r11.2]; simp only [BitVec.toNat_setWidth]; omega
  have hmx := max_eax (F := exAt q.ids f) (A := exAt q.ids a)
  generalize hE : (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) = E at hmx
  have hmx' : max (exAt q.ids f).toNat (exAt q.ids a).toNat = E.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hmx
    have := E.isLt; omega
  have hEn : ∀ r : BitVec 32, r = BitVec.setWidth 32 s.regs.r11.toBitVec → r = E → max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 = q.img.top := by
    intro r h1 h2; rw [hmx', ← h2, h1, hR32]; exact h0.top
  xstep 5
  ·
    xcut (.finold j p q g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hz
  have hmt := hEn _ hz (by rw [hF32, hA32, hE])
  xstep 1
  rw [hbx]
  have hF := (show LpLine kLamW LG room dc x t n j p q g a f { s with regs := { s.regs with rbx := ⟨lpAt x (j + 1) 0⟩ } } from
    ⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hsi, hdi, rfl, h0.r8, h0.r9, h0.r10, h0.r11, h0.top, h0.due, h0.low, h0.cnt⟩).lnF
  have w1 := lp_rdok (o := 2425096) hWd (congrArg _ h14) (by decide) (by decide)
  have w2 := lp_rdok (o := 2425104) hWd (congrArg _ h14) (by decide) (by decide)
  refine lnode_wpS (nd := n) hLG hV hF.same (by omega) h0.r8 h0.r9 h0.top hmt w1 ?_
  clear w1
  intro s' p' q' hrsp hr14 hon hwr
  have hr14' : s'.regs.r14 = s.regs.r14 := hr14
  have hrsp' : s'.regs.rsp = s.regs.rsp := hrsp
  rw [← hr14'] at w2
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))
      (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hr14', h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g r) m := by
    intro r m e hm; subst e; exact hm
  have hN := hN hnext.1
  xrun hk stops ["ps_plain__kl", "ps_plain__kl_wrap"]
  · rename_i hu
    exact exit_end fun m hm => hN.lam p' q' g c0 t0 _ (hon hu).same (hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp']) hm)
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
    have hw : LpWrapH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T kLamW "ps_plain__kl_wrap" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) := hN.lamw
    exact exit_end fun m hm => hw p' q' g c0 t0 _ ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
      (hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp']) hm)

set_option maxHeartbeats 4000000 in
/-- The next line begins like an arrow line. -/
theorem x_end_pi {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8n : n ≤ 8)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
    (hN : j + 1 < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n) :
    (xcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t n).Region (fun st => Runs st.pc st.data T) (.finpi j p q g c0 t0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have h10 := h0.r10n (by omega) (by omega)
  have hA4 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + n + 9) :=
    (ie_adr (c := 31) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have m1 := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (congrArg _ h14) 2425248 7021797253479860861#64
  have k1 := kt_ok (S := s.regs.r14.toBitVec) (by rw [h14]; exact hKt) 2425248
  xstep 3
  ·
    xcut (.finold j p q g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc
  clear m1 k1
  rw [hax] at hc
  obtain ⟨hstep, hlen, hnext, hoff⟩ := h0.line_of (kn := kPiW) (by omega) (by omega) hFn hwP hav hfv hwD
    (win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide))
  have hbx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x (j + 1) 0 := by
    rw [hA4]
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2 <;> omega
  have hF32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = exAt q.ids f := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hA32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = exAt q.ids a := by
    rw [hsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hR32 : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = s.regs.r11.toBitVec.toNat := by
    rw [h0.r11.2]; simp only [BitVec.toNat_setWidth]; omega
  have hmx := max_eax (F := exAt q.ids f) (A := exAt q.ids a)
  generalize hE : (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) = E at hmx
  have hmx' : max (exAt q.ids f).toNat (exAt q.ids a).toNat = E.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hmx
    have := E.isLt; omega
  have hEn : ∀ r : BitVec 32, r = BitVec.setWidth 32 s.regs.r11.toBitVec → r = E → max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 = q.img.top := by
    intro r h1 h2; rw [hmx', ← h2, h1, hR32]; exact h0.top
  xstep 5
  ·
    xcut (.finold j p q g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hz
  have hmt := hEn _ hz (by rw [hF32, hA32, hE])
  xstep 1
  rw [hbx]
  have hF := (show LpLine kPiW LG room dc x t n j p q g a f { s with regs := { s.regs with rbx := ⟨lpAt x (j + 1) 0⟩ } } from
    ⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hsi, hdi, rfl, h0.r8, h0.r9, h0.r10, h0.r11, h0.top, h0.due, h0.low, h0.cnt⟩).lnF
  have w1 := lp_rdok (o := 2425096) hWd (congrArg _ h14) (by decide) (by decide)
  have w2 := lp_rdok (o := 2425104) hWd (congrArg _ h14) (by decide) (by decide)
  refine lnode_wpS (nd := n) hLG hV hF.same (by omega) h0.r8 h0.r9 h0.top hmt w1 ?_
  clear w1
  intro s' p' q' hrsp hr14 hon hwr
  have hr14' : s'.regs.r14 = s.regs.r14 := hr14
  have hrsp' : s'.regs.rsp = s.regs.rsp := hrsp
  rw [← hr14'] at w2
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))
      (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hr14', h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g r) m := by
    intro r m e hm; subst e; exact hm
  have hN := hN hnext.1
  xrun hk stops ["ps_plain__kp", "ps_plain__kp_wrap"]
  · rename_i hu
    exact exit_end fun m hm => hN.pi p' q' g c0 t0 _ (hon hu).same (hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp']) hm)
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
    have hw : LpWrapH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T kPiW "ps_plain__kp_wrap" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) := hN.piw
    exact exit_end fun m hm => hw p' q' g c0 t0 _ ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
      (hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp']) hm)

set_option maxHeartbeats 4000000 in
/-- The next line begins like a lambda line. -/
theorem z_end {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
    (hN : j + 1 < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T w v) :
    (zcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t w v).Region (fun st => Runs st.pc st.data T) (.fin j p q g c0 t0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have h10 := h0.r10n (by omega) (by omega)
  have hA4 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + 9 + 9) :=
    (ie_adr (c := 31) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have m1 := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec)
    (w := w) (v := v) (congrArg _ h14) 2425240 4189022105632443005#64
  have k1 := kt_ok (S := s.regs.r14.toBitVec) (by rw [h14]; exact hKt) 2425240
  xstep 3
  ·
    xcut (.finpi j p q g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD, hax⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc
  clear m1 k1
  rw [hax] at hc
  obtain ⟨hstep, hlen, hnext, hoff⟩ := h0.line_of (kn := kLamW) (by omega) (by omega) hFn hwP hav hfv hwD
    (win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide))
  have hbx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x (j + 1) 0 := by
    rw [hA4]
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2 <;> omega
  have hF32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = exAt q.ids f := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hA32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = exAt q.ids a := by
    rw [hsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hR32 : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = s.regs.r11.toBitVec.toNat := by
    rw [h0.r11.2]; simp only [BitVec.toNat_setWidth]; omega
  have hmx := max_eax (F := exAt q.ids f) (A := exAt q.ids a)
  generalize hE : (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) = E at hmx
  have hmx' : max (exAt q.ids f).toNat (exAt q.ids a).toNat = E.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hmx
    have := E.isLt; omega
  have hEn : ∀ r : BitVec 32, r = BitVec.setWidth 32 s.regs.r11.toBitVec → r = E → max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 = q.img.top := by
    intro r h1 h2; rw [hmx', ← h2, h1, hR32]; exact h0.top
  xstep 5
  ·
    xcut (.finold j p q g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hz
  have hmt := hEn _ hz (by rw [hF32, hA32, hE])
  xstep 1
  rw [hbx]
  have hF := (show LpLine kLamW LG room dc x t 9 j p q g a f { s with regs := { s.regs with rbx := ⟨lpAt x (j + 1) 0⟩ } } from
    ⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hsi, hdi, rfl, h0.r8, h0.r9, h0.r10, h0.r11, h0.top, h0.due, h0.low, h0.cnt⟩).lnF
  have w1 := lp_rdok (o := 2425096) hWd (congrArg _ h14) (by decide) (by decide)
  have w2 := lp_rdok (o := 2425104) hWd (congrArg _ h14) (by decide) (by decide)
  refine lnode_wpS (nd := 9) hLG hV hF.same (by omega) h0.r8 h0.r9 h0.top hmt w1 ?_
  clear w1
  intro s' p' q' hrsp hr14 hon hwr
  have hr14' : s'.regs.r14 = s.regs.r14 := hr14
  have hrsp' : s'.regs.rsp = s.regs.rsp := hrsp
  rw [← hr14'] at w2
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))
      (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hr14', h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g r) m := by
    intro r m e hm; subst e; exact hm
  have hN := hN hnext.1
  xrun hk stops ["ps_plain__ql", "ps_plain__ql_wrap"]
  · rename_i hu
    exact exit_end fun m hm => hN.lam p' q' g c0 t0 _ (hon hu).same (hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp']) hm)
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
    have hw : LpWrapH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T kLamW "ps_plain__ql_wrap" 9 w v := hN.lamw
    exact exit_end fun m hm => hw p' q' g c0 t0 _ ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
      (hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp']) hm)

set_option maxHeartbeats 4000000 in
/-- The next line begins like an arrow line. -/
theorem z_end_pi {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
    (hN : j + 1 < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T w v) :
    (zcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t w v).Region (fun st => Runs st.pc st.data T) (.finpi j p q g c0 t0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have h10 := h0.r10n (by omega) (by omega)
  have hA4 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + 9 + 9) :=
    (ie_adr (c := 31) hdx h10 (by omega) (by omega)).trans (lpAt_eq (by omega))
  have m1 := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec)
    (w := w) (v := v) (congrArg _ h14) 2425248 7021797253479860861#64
  have k1 := kt_ok (S := s.regs.r14.toBitVec) (by rw [h14]; exact hKt) 2425248
  xstep 3
  ·
    xcut (.finold j p q g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc
  clear m1 k1
  rw [hax] at hc
  obtain ⟨hstep, hlen, hnext, hoff⟩ := h0.line_of (kn := kPiW) (by omega) (by omega) hFn hwP hav hfv hwD
    (win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide))
  have hbx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x (j + 1) 0 := by
    rw [hA4]
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2 <;> omega
  have hF32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = exAt q.ids f := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hA32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = exAt q.ids a := by
    rw [hsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hR32 : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = s.regs.r11.toBitVec.toNat := by
    rw [h0.r11.2]; simp only [BitVec.toNat_setWidth]; omega
  have hmx := max_eax (F := exAt q.ids f) (A := exAt q.ids a)
  generalize hE : (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) = E at hmx
  have hmx' : max (exAt q.ids f).toNat (exAt q.ids a).toNat = E.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hmx
    have := E.isLt; omega
  have hEn : ∀ r : BitVec 32, r = BitVec.setWidth 32 s.regs.r11.toBitVec → r = E → max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 = q.img.top := by
    intro r h1 h2; rw [hmx', ← h2, h1, hR32]; exact h0.top
  xstep 5
  ·
    xcut (.finold j p q g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hz
  have hmt := hEn _ hz (by rw [hF32, hA32, hE])
  xstep 1
  rw [hbx]
  have hF := (show LpLine kPiW LG room dc x t 9 j p q g a f { s with regs := { s.regs with rbx := ⟨lpAt x (j + 1) 0⟩ } } from
    ⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hsi, hdi, rfl, h0.r8, h0.r9, h0.r10, h0.r11, h0.top, h0.due, h0.low, h0.cnt⟩).lnF
  have w1 := lp_rdok (o := 2425096) hWd (congrArg _ h14) (by decide) (by decide)
  have w2 := lp_rdok (o := 2425104) hWd (congrArg _ h14) (by decide) (by decide)
  refine lnode_wpS (nd := 9) hLG hV hF.same (by omega) h0.r8 h0.r9 h0.top hmt w1 ?_
  clear w1
  intro s' p' q' hrsp hr14 hon hwr
  have hr14' : s'.regs.r14 = s.regs.r14 := hr14
  have hrsp' : s'.regs.rsp = s.regs.rsp := hrsp
  rw [← hr14'] at w2
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))
      (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hr14', h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q' c0 t0) g r) m := by
    intro r m e hm; subst e; exact hm
  have hN := hN hnext.1
  xrun hk stops ["ps_plain__qp", "ps_plain__qp_wrap"]
  · rename_i hu
    exact exit_end fun m hm => hN.pi p' q' g c0 t0 _ (hon hu).same (hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp']) hm)
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
    have hw : LpWrapH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T kPiW "ps_plain__qp_wrap" 9 w v := hN.piw
    exact exit_end fun m hm => hw p' q' g c0 t0 _ ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
      (hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp']) hm)

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
