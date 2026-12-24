import ConLecheX86.F2.Prove.F1.PsLines6KlLine
import ConLecheX86.F2.Prove.F1.PsLines6KpEnd
import ConLecheX86.F2.Prove.F1.PsLines6Line
import ConLecheX86.F2.Prove.F1.PsLines3Lem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win in_bytes win_cmp win_prefix win_app' win_lend bytesU_take_length rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The loops' words in the frame of the first form. -/
theorem lp_memi {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {m : DataMem} {w : BitVec 32} {v : BitVec 64} (hwv : LpSet w v)
    (hm : m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r) : m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g r := by
  simp only [LoopMem, ← sepConj_assoc] at hm ⊢
  exact Satisfies.mono (sepConj_mono_left (sepConj_mono_right (lp_invw hwv))) hm

omit [XHost] in
/-- The two low bytes of a window: a closing brace and the newline. -/
theorem win_brace_nl {L : List (BitVec 8)} {o : Nat} (hl : o + 8 ≤ L.length) (h : BitVec.setWidth 16 (win L o) = 2685#16) : Win (bytesU L) o [0x7D, 0x0A] := by
  have h0 := byteAt_win (L := L) (i := o) (k := 0) (by decide) hl
  have h1 := byteAt_win (L := L) (i := o) (k := 1) (by decide) hl
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth] at e
  replace e : (win L o).toNat % 65536 = 2685 := e
  replace h0 : (win L o).toNat / 1 % 256 = (L[o + 0]'(by omega)).toNat := h0
  replace h1 : (win L o).toNat / 256 % 256 = (L[o + 1]'(by omega)).toNat := h1
  have a0 : L[o]'(by omega) = 0x7D#8 := BitVec.eq_of_toNat_eq (by rw [show (0x7D#8).toNat = 125 from rfl, show L[o].toNat = L[o + 0].toNat from rfl, ← h0]; omega)
  have a1 : L[o + 1]'(by omega) = 0x0A#8 := BitVec.eq_of_toNat_eq (by rw [show (0x0A#8).toNat = 10 from rfl, ← h1]; omega)
  unfold Win
  rw [← ConLecheX86.Prove.F1.PsLines.bytesU_drop, List.drop_eq_getElem_cons (by omega : o < L.length), List.drop_eq_getElem_cons (by omega : o + 1 < L.length), a0, a1]
  rfl

section
variable {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
  {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} {R : SepProp} {ra : Int64} {c0 t0 : Nat} {w : BitVec 32} {v : BitVec 64}

/-- **The node of a whole lambda line and the next line's state.** -/
theorem lmL_next {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (hLG : LGKeep LG) (hV : TablesKeep2 V) {nm ty : Nat} {bi : BinderInfoRec}
    {kw : List UInt8} (h : LmLine (.lam nm bi ty (p.exprs.size - 1)) LG room dc x t n j p q g ty s) (h4 : 4 ≤ n)
    (hnx : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kw) (hW : WrOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (hQ : ∀ (s' : MachineData) (p' : PState) (q2 : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = t.regs.r14 →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = true → LpStW kw LG room dc x t n (j + 1) p' q2 g s') →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = false → LpWrapW kw LG room dc x t n (j + 1) p' q2 g s') →
      wpS rest Q E s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q2 c0 t0) g s.regs.rsp.toBitVec))) :
    wpS (c_lmL ++ (c_add3 ++ (c_ltail ++ rest))) Q E s (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := by
  have h14 : s.regs.r14 = t.regs.r14 := h.core.2.2.1
  refine lmL_made hLG hV h fun s1 p' q' e1 e2 hM => ?_
  rw [← e1]
  refine lmTail hM h4 hnx (by rw [e2, h14]; exact lp_rd hW 2425096 8 (by decide) (by decide)) fun s2 q2 e3 e4 h1 h2 => ?_
  have := hQ s2 p' q2 (e3.trans e1) (e4.trans (e2.trans h14)) h1 h2
  rw [← e1] at this
  exact this

end

/-- The places behind the type's number: `rdx` stands 24 bytes before its end. -/
theorem lp24 {x : LsArgs V (withTab W)} {j a c : Nat} {r : BitVec 64} (h : r + BitVec.ofNat 64 24 = lpAt x j a) : r + BitVec.ofNat 64 (24 + c) = lpAt x j (a + c) := by
  rw [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]; exact lpAt_add h

theorem LmLine.same {e : ExprRec} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
    {p : PState} {q : PImg V (withTab W)} {g : Rd} {ty : Nat} {s s' : MachineData} (h : LmLine e LG room dc x t n j p q g ty s) (hrsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hdi : s'.regs.rdi = s.regs.rdi) (h8 : s'.regs.r8 = s.regs.r8) (h9 : s'.regs.r9 = s.regs.r9) (h10 : s'.regs.r10 = s.regs.r10) (h11 : s'.regs.r11 = s.regs.r11)
    (h13 : s'.regs.r13 = s.regs.r13) : LmLine e LG room dc x t n j p q g ty s' :=
  ⟨h.core.same hrsp h14 h15 hdf hk hbp, h.step, h.len, h.ty_lt, h.cov, by rw [hdi]; exact h.rdi, by rw [hbx]; exact h.rbx, by rw [h8]; exact h.r8, by rw [h9]; exact h.r9,
    by rw [h10]; exact h.r10, by rw [h11]; exact h.r11, by rw [h11]; exact h.top, by rw [h13]; exact h.due, h.low, h.cnt⟩

section
variable {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
  {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} {R : SepProp} {ra : Int64} {w : BitVec 32} {v : BitVec 64}

/-- The words of an application line's beginning as the loops read them. -/
theorem app1_rd {r S : BitVec 64} (hS : S = t.regs.r14.toBitVec) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) (S + 2425168#64) .W64 2481606957173770877#64 := by
  rw [hS]; exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)

theorem app2_rd {r S : BitVec 64} (hS : S = t.regs.r14.toBitVec) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) (S + 2425176#64) .W64 4189024344361564986#64 := by
  rw [hS]; exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)

/-- **The next line's beginning** stands behind a whole line's closing brace and newline. -/
theorem LpStW.nxt (h0 : LpStW kPiW LG room dc x t n j p q g s) {a : Nat} {kw : List UInt8} (hoff : off x.ls (j + 1) = off x.ls j + (a + n + 9)) (hl : a + n + 9 < 128)
    (hw : Win (bytesU x.L) (off x.ls j + a + 7 + n) ((kEnd1 ++ [10]) ++ kw)) : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kw := by
  refine ⟨h0.goes_on hoff hl, ?_⟩
  have h := win_drop2 hw
  rwa [show off x.ls j + a + 7 + n + (kEnd1 ++ [(10 : UInt8)]).length = off x.ls (j + 1) by
    rw [hoff, show (kEnd1 ++ [(10 : UInt8)]).length = 2 from rfl]; omega] at h

omit [XHost] in
/-- The low half word of eight bytes read. -/
theorem win_lo16 {L : List (BitVec 8)} {o : Nat} (hL : o + 8 ≤ L.length) (h : BitVec.setWidth 16 (win L o) = 2685#16) : Win (bytesU L) o (kEnd1 ++ [10]) := by
  have h' : (win L o).toNat % 65536 = 2685 := by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_setWidth] at this
  have b0 := byteAt_win (L := L) (i := o) (k := 0) (by decide) hL
  have b1 := byteAt_win (L := L) (i := o) (k := 1) (by decide) hL
  simp only [byteAt] at b0 b1
  have e0 : L[o + 0]'(by omega) = 0x7D#8 := by apply BitVec.eq_of_toNat_eq; rw [← b0]; show _ = 125; omega
  have e1 : L[o + 1]'(by omega) = 0x0A#8 := by apply BitVec.eq_of_toNat_eq; rw [← b1]; show _ = 10; omega
  unfold Win
  apply List.ext_getElem?
  intro i
  show ((bytesU L).drop o |>.take 2)[i]? = [(0x7D : UInt8), 10][i]?
  match i with
  | 0 => rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, bytesU, List.getElem?_map, List.getElem?_eq_getElem (by omega), e0]; rfl
  | 1 => rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, bytesU, List.getElem?_map, List.getElem?_eq_getElem (by omega), e1]; rfl
  | i + 2 => rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by show 2 ≤ _; omega)]

end

omit [XHost] in
/-- The first of two texts that stand one behind the other. -/
theorem win_pre {Z : List UInt8} {o : Nat} {c1 c2 : List UInt8} (h : Win Z o (c1 ++ c2)) : Win Z o c1 := by
  unfold Win at h ⊢
  have h' := congrArg (List.take c1.length) h
  rw [List.take_take, Nat.min_eq_left (by rw [List.length_append]; omega), List.take_left' rfl] at h'
  exact h'

section
variable {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
  {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} {R : SepProp} {ra : Int64} {c0 t0 : Nat} {w : BitVec 32} {v : BitVec 64}

theorem LpWrapW.same {kw : List UInt8} (h : LpWrapW kw LG room dc x t n j p q g s) {s' : MachineData}
    (hrsp : s'.regs.rsp = s.regs.rsp := by rfl) (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl)
    (hdf : s'.df = s.df := by rfl) (hk : Kept s s' := by exact ⟨rfl, rfl, rfl, rfl⟩) (hbp : s'.regs.rbp = s.regs.rbp := by rfl)
    (hbx : s'.regs.rbx = s.regs.rbx := by rfl) (h8 : s'.regs.r8 = s.regs.r8 := by rfl) (h9 : s'.regs.r9 = s.regs.r9 := by rfl)
    (h10 : s'.regs.r10 = s.regs.r10 := by rfl) (h11 : s'.regs.r11 = s.regs.r11 := by rfl) (h12 : s'.regs.r12 = s.regs.r12 := by rfl)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) : LpWrapW kw LG room dc x t n j p q g s' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b1, b2, b3, b4, b5, b6, b7⟩ := h
  exact ⟨⟨a1.same hrsp h14 h15 hdf hk hbp, a2, by rw [hbx]; exact a3, by rw [h8]; exact a4, by rw [h9]; exact a5, by rw [h10]; exact a6, a7, by rw [h11]; exact a8,
    by rw [h11]; exact a9⟩, b1, by rw [h12]; exact b2, by rw [h13, h12]; exact b3, by rw [h12]; exact b4, b5, b6, b7⟩

/-- **The node of a whole arrow line and the next line's state.** -/
theorem lmP_next {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (hLG : LGKeep LG) (hV : TablesKeep2 V) {nm ty : Nat} {bi : BinderInfoRec}
    {kw : List UInt8} (h : LmLine (.forallE nm bi ty (p.exprs.size - 1)) LG room dc x t n j p q g ty s) (h4 : 4 ≤ n)
    (hnx : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kw) (hW : WrOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (hQ : ∀ (s' : MachineData) (p' : PState) (q2 : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = t.regs.r14 →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = true → LpStW kw LG room dc x t n (j + 1) p' q2 g s') →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = false → LpWrapW kw LG room dc x t n (j + 1) p' q2 g s') →
      wpS rest Q E s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q2 c0 t0) g s.regs.rsp.toBitVec))) :
    wpS (c_lmP ++ (c_add3 ++ (c_ltail ++ rest))) Q E s (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := by
  have h14 : s.regs.r14 = t.regs.r14 := h.core.2.2.1
  refine lmP_made hLG hV h fun s1 p' q' e1 e2 hM => ?_
  rw [← e1]
  refine lmTail hM h4 hnx (by rw [e2, h14]; exact lp_rd hW 2425096 8 (by decide) (by decide)) fun s2 q2 e3 e4 h1 h2 => ?_
  have := hQ s2 p' q2 (e3.trans e1) (e4.trans (e2.trans h14)) h1 h2
  rw [← e1] at this
  exact this

/-- The bound of the images, read. -/
theorem ends_rd {r S : BitVec 64} (hS : S = t.regs.r14.toBitVec) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) (S + 2425104#64) .W64 4179340454199820288#64 := by
  rw [hS]; exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)

end

/-- The loops at a line behind the last one: nothing is owed there. -/
theorem NextLn.of_lt {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData}
    {j : Nat} {T : MachineState → Prop} {X L P : String} {n : Nat} {w : BitVec 32} {v : BitVec 64} (h : j < x.ls.length → NextLn LG room dc x R ra t j T X L P n w v) :
    NextLn LG room dc x R ra t j T X L P n w v where
  app := fun p q g c0 t0 s hS hm => (h hS.lt).app p q g c0 t0 s hS hm
  appw := fun p q g c0 t0 s hS hm => (h hS.1.2.1).appw p q g c0 t0 s hS hm
  lam := fun p q g c0 t0 s hS hm => (h hS.lt).lam p q g c0 t0 s hS hm
  lamw := fun p q g c0 t0 s hS hm => (h hS.1.2.1).lamw p q g c0 t0 s hS hm
  pi := fun p q g c0 t0 s hS hm => (h hS.lt).pi p q g c0 t0 s hS hm
  piw := fun p q g c0 t0 s hS hm => (h hS.1.2.1).piw p q g c0 t0 s hS hm

def LineX (V : Tables2) (W : RestView) (kw : List UInt8) (lab old : String) : Prop :=
  ∀ (LG : LGT) (_ : LGKeep LG) (_ : TablesKeep2 V) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (T : MachineState → Prop) (_ : RdLoopAcc t.regs.r14.toBitVec) (n : Nat) (_ : 6 ≤ n) (_ : n ≤ 8) (j : Nat),
    (∀ p q, LnOldH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t j T kw old p q) →
    (∀ p q, StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (j + 1) T p q) →
    (j + 1 < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n) →
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kw lab n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)

/-- The same for nine digits. -/
def LineZ (V : Tables2) (W : RestView) (kw : List UInt8) (lab old : String) : Prop :=
  ∀ (LG : LGT) (_ : LGKeep LG) (_ : TablesKeep2 V) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (T : MachineState → Prop) (_ : RdLoopAcc t.regs.r14.toBitVec) (w : BitVec 32) (v : BitVec 64) (_ : LpSet w v) (j : Nat),
    (∀ p q, LnOldH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t j T kw old p q) →
    (∀ p q, StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (j + 1) T p q) →
    (j + 1 < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T w v) →
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kw lab 9 w v

end ConLecheX86.F2.Prove.F1.PsLines2
