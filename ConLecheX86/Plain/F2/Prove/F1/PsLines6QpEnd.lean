import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpEndL
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Exit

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
open ConLeche.Frontend (ExprRec BinderInfoRec)
open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_prefix win_lend win_app' bytesU_take_length nlf_bytesU rd_at_off)
open _root_.ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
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

set_option maxHeartbeats 4000000 in
/-- **The type's number is read**: the due id behind it, then another arrow line, or a line of another kind. -/
theorem qp_type {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (hN : NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T w v)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P0 : List UInt8) (d v3 : Nat) :
    (Qpcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.type g bi P0 d v3) := by
  xenter hk
  obtain ⟨h0, hNm, ⟨hwP0, hnl0, hdx0⟩, hd1, hd9, hNA, hv3, hdi, hcx⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hbp : s.regs.rbp.toBitVec = g.ie := h0.core.2.2.2.2.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h10 := h0.r10n (by omega) (by omega)
  have hrm0 := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl0 hwP0) (show 64 ≤ 64 by omega)
  have hDl : d ≤ (x.L.drop (off x.ls j + P0.length)).length := by rw [List.length_drop]; omega
  obtain ⟨P, hT, hwP, hnl, hPl⟩ : ∃ P, TypeOK HdPi P bi (p.exprs.size - 1) v3 ∧ Win (bytesU x.L) (off x.ls j) P ∧ (10 : UInt8) ∉ P ∧ P.length = P0.length + d :=
    ⟨P0 ++ bytesU ((x.L.drop (off x.ls j + P0.length)).take d), ⟨P0, _, hNm, rfl, hNA.text hDl (by omega)⟩, win_app' hwP0 (win_lend hDl) rfl,
      by simp only [List.mem_append, not_or]; exact ⟨hnl0, nlf_bytesU hNA.no_lf⟩, by rw [List.length_append, bytesU_take_length hDl]⟩
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  have hdx : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + BitVec.ofNat 64 24 = lpAt x j P.length := by
    rw [hcx, show BitVec.ofNat 64 d + s.regs.rdx.toBitVec + BitVec.ofNat 64 24 = s.regs.rdx.toBitVec + BitVec.ofNat 64 24 + BitVec.ofNat 64 d by ac_rfl, hdx0, hPl]
    simp only [lpAt]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_assoc]
  have hAA : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + 24#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length) := hdx
  have hAB : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 31#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + (9 - 1)) :=
    (end_adr (c := 31) hdx h10 (by omega)).trans (by simp only [lpAt]; congr 2)
  have hAC : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 39#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + 7 + 9) :=
    (end_adr (c := 39) hdx h10 (by omega)).trans (by simp only [lpAt]; congr 2)
  have rd := fun (o : Nat) (addr : BitVec 64) (ha : addr = x.base + BitVec.ofNat 64 o) (hb : o + 8 ≤ x.L.length) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) o .W64
      (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) ha
  have rk := fun (o : Nat) (addr : BitVec 64) (ha : addr = x.base + BitVec.ofNat 64 o) (hb : o + 8 ≤ x.L.length) => rd_at_off (n := 8) hrL (o := o) (by omega) hLA.2.2.2 ha
  have rA := rd _ _ hAA (by omega)
  have kA := rk _ _ hAA (by omega)
  clear hmem
  dsimp only [QpCut.g]
  xstep 3
  clear rA kA
  xstep 1
  ·
    xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hcA
  have rB := rd _ _ hAB (by omega)
  have kB := rk _ _ hAB (by omega)
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hcB
  clear rB kB
  have rC := rd _ _ hAC (by omega)
  have kC := rk _ _ hAC (by omega)
  xstep 1
  clear rC kC
  have m1 := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (congrArg _ h14) 2425248 7021797253479860861#64
  have k1 := kt_ok hA.2.1 2425248
  rw [← h14] at k1
  have hwD : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ digitsN 9 p.exprs.size) := h0.due_at (by omega) (by omega) hrm (hcA.trans hbp) hcB
  xstep 2
  ·
    xcut (.app g bi P v3)
    · exact ⟨h0.same, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, rfl⟩
    · exact hm
  rename_i hc
  clear m1 k1
  have hw8 : Win (bytesU x.L) (off x.ls j + P.length + 7 + 9) ((kEnd1 ++ [10]) ++ kPiW) :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
  obtain ⟨hoff, hl, nm, hL⟩ := pi_whole h0 (by omega) (by omega) hT hnl hwP hwD (win_pre hw8) hv3
  have hbx : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 41#64 = lpAt x j (P.length + 9 + 9) :=
    (end_adr (c := 41) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  xstep 1
  refine lmP_next hLG hV (hL _ hdi hbx rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl) (by omega) (h0.nxt hoff hl hw8) hA.1 fun s' p' q2 e1 e2 hon hwr => ?_
  have m2 := ends_rd (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (t := t) (q := qSt q2 c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (S := s'.regs.r14.toBitVec) (congrArg _ e2)
  have k2 := lp_rd hA.1 2425104 8 (by decide) (by decide)
  rw [← e2] at k2
  have e1' : s'.regs.rsp = s.regs.rsp := e1
  xrun hk stops ["ps_plain__qp", "ps_plain__qp_wrap"]
  · rename_i hu
    refine exit_end fun m hm => hN.pi p' q2 g c0 t0 _ (hon hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm
  · rename_i hu
    refine exit_end fun m hm => hN.piw p' q2 g c0 t0 _ (hwr hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm

set_option maxHeartbeats 4000000 in
/-- **An application line follows**, or a line of another kind. -/
theorem qp_app {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (hN : NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T w v)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat) :
    (Qpcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.app g bi P v3) := by
  xenter hk
  obtain ⟨h0, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  have hAB : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 47#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + 7 + 9 + 8) :=
    (end_adr (c := 47) hdx h10 (by omega)).trans (by simp only [lpAt]; congr 2)
  have m1 := app1_rd (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have k1 := lp_rd hA.1 2425168 8 (by decide) (by decide)
  rw [← h14] at k1
  clear hmem
  dsimp only [QpCut.g]
  xstep 2
  clear m1 k1
  xstep 1
  ·
    xcut (.lam g bi P v3)
    · exact ⟨h0.same, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩
    · exact hm
  rename_i hc
  rw [hax] at hc
  have rB := rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
    (off x.ls j + P.length + 7 + 9 + 8) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hAB
  have kB := rd_at_off (n := 8) hrL (o := off x.ls j + P.length + 7 + 9 + 8) (by omega) hLA.2.2.2 hAB
  xstep 1
  clear rB kB
  have m3 := app2_rd (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have k3 := lp_rd hA.1 2425176 8 (by decide) (by decide)
  rw [← h14] at k3
  xstep 2
  ·
    xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hc2
  clear m3 k3
  have hw8 : Win (bytesU x.L) (off x.ls j + P.length + 7 + 9) ((kEnd1 ++ [10]) ++ kApp0) := by
    have a1 : Win (bytesU x.L) (off x.ls j + P.length + 7 + 9) ((kEnd1 ++ [10]) ++ kApp0.take 6) := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
    have a2 : Win (bytesU x.L) (off x.ls j + P.length + 7 + 9 + 8) (kApp0.drop 6) := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc2 (by decide)
    rw [show (kEnd1 ++ [(10 : UInt8)]) ++ kApp0 = ((kEnd1 ++ [10]) ++ kApp0.take 6) ++ kApp0.drop 6 from rfl]
    exact win_app' a1 a2 rfl
  obtain ⟨hoff, hl, nm, hL⟩ := pi_whole h0 (by omega) (by omega) hT hnl hwP hwD (win_pre hw8) hv3
  have hbx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 41#64 = lpAt x j (P.length + 9 + 9) :=
    (end_adr (c := 41) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  xstep 1
  refine lmP_next hLG hV (hL _ hdi hbx rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl) (by omega) (h0.nxt hoff hl hw8) hA.1 fun s' p' q2 e1 e2 hon hwr => ?_
  have m2 := ends_rd (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (t := t) (q := qSt q2 c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (S := s'.regs.r14.toBitVec) (congrArg _ e2)
  have k2 := lp_rd hA.1 2425104 8 (by decide) (by decide)
  rw [← e2] at k2
  have e1' : s'.regs.rsp = s.regs.rsp := e1
  xrun hk stops ["ps_plain__z_on", "ps_plain__z_wrap"]
  · rename_i hu
    refine exit_end fun m hm => hN.app p' q2 g c0 t0 _ (hon hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm
  · rename_i hu
    refine exit_end fun m hm => hN.appw p' q2 g c0 t0 _ (hwr hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm

set_option maxHeartbeats 4000000 in
/-- **A lambda line follows**, or a line of another kind. -/
theorem qp_lam {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (hN : NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T w v)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat) :
    (Qpcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.lam g bi P v3) := by
  xenter hk
  obtain ⟨h0, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  have m1 := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (congrArg _ h14) 2425240 4189022105632443005#64
  have k1 := kt_ok hA.2.1 2425240
  rw [← h14] at k1
  clear hmem
  dsimp only [QpCut.g]
  xstep 2
  clear m1 k1
  xstep 1
  ·
    xcut (.oth g bi P v3)
    · exact ⟨h0.same, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩
    · exact hm
  rename_i hc
  rw [hax] at hc
  have hw8 : Win (bytesU x.L) (off x.ls j + P.length + 7 + 9) ((kEnd1 ++ [10]) ++ kLamW) :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
  obtain ⟨hoff, hl, nm, hL⟩ := pi_whole h0 (by omega) (by omega) hT hnl hwP hwD (win_pre hw8) hv3
  have hnx : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kLamW := by
    refine ⟨h0.goes_on hoff hl, ?_⟩
    have h := win_drop2 hw8
    rwa [show off x.ls j + P.length + 7 + 9 + (kEnd1 ++ [(10 : UInt8)]).length = off x.ls (j + 1) by
      rw [hoff, show (kEnd1 ++ [(10 : UInt8)]).length = 2 from rfl]; omega] at h
  have hbx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 41#64 = lpAt x j (P.length + 9 + 9) :=
    (end_adr (c := 41) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  xstep 1
  refine lmP_next hLG hV (hL _ hdi hbx rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl) (by omega) hnx hA.1 fun s' p' q2 e1 e2 hon hwr => ?_
  have m2 := ends_rd (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (t := t) (q := qSt q2 c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (S := s'.regs.r14.toBitVec) (congrArg _ e2)
  have k2 := lp_rd hA.1 2425104 8 (by decide) (by decide)
  rw [← e2] at k2
  have e1' : s'.regs.rsp = s.regs.rsp := e1
  xrun hk stops ["ps_plain__ql", "ps_plain__ql_wrap"]
  · rename_i hu
    refine exit_end fun m hm => hN.lam p' q2 g c0 t0 _ (hon hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm
  · rename_i hu
    refine exit_end fun m hm => hN.lamw p' q2 g c0 t0 _ (hwr hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm

set_option maxHeartbeats 4000000 in
/-- **A line of another kind follows**: the node, then the first form at `ps_plain__step`. -/
theorem qp_oth {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hwv : LpSet w v) {T : MachineState → Prop} (j : Nat) (hstep : ∀ p q, StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (j + 1) T p q)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat) :
    (Qpcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.oth g bi P v3) := by
  xenter hk
  obtain ⟨h0, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  clear hmem
  dsimp only [QpCut.g]
  xstep 2
  xstep 1
  ·
    xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hc
  rw [hax] at hc
  have hw2 : Win (bytesU x.L) (off x.ls j + P.length + 7 + 9) (kEnd1 ++ [10]) := win_lo16 (by omega) hc
  obtain ⟨hoff, hl, nm, hL⟩ := pi_whole h0 (by omega) (by omega) hT hnl hwP hwD hw2 hv3
  have hbx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 41#64 = lpAt x j (P.length + 9 + 9) :=
    (end_adr (c := 41) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  xstep 1
  refine lmP_made hLG hV (hL _ hdi hbx rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl) fun s1 p' q' e1 e2 hM => ?_
  rw [← e1]
  refine lmStep hM (by omega) (by omega) fun s2 q2 e3 e4 hS hC => ?_
  xrun hk stops ["ps_plain__step"]
  refine exit_end fun m hm => hstep p' q2 g _ hS hC (lp_memi hwv ?_)
  rw [e3]; exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
