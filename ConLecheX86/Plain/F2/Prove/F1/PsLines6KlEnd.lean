import ConLecheX86.Plain.F2.Prove.F1.PsLines6KlLine
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpEndL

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
open ConLecheX86.Prove.F1.PsLines (off Win in_bytes win_cmp win_prefix win_app' win_lend bytesU_take_length rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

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
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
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

theorem LmLine.same {e : ExprRec} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
    {p : PState} {q : PImg V (withTab W)} {g : Rd} {ty : Nat} {s s' : MachineData} (h : LmLine e LG room dc x t n j p q g ty s) (hrsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hdi : s'.regs.rdi = s.regs.rdi) (h8 : s'.regs.r8 = s.regs.r8) (h9 : s'.regs.r9 = s.regs.r9) (h10 : s'.regs.r10 = s.regs.r10) (h11 : s'.regs.r11 = s.regs.r11)
    (h13 : s'.regs.r13 = s.regs.r13) : LmLine e LG room dc x t n j p q g ty s' :=
  ⟨h.core.same hrsp h14 h15 hdf hk hbp, h.step, h.len, h.ty_lt, by rw [hdi]; exact h.rdi, by rw [hbx]; exact h.rbx, by rw [h8]; exact h.r8, by rw [h9]; exact h.r9,
    by rw [h10]; exact h.r10, by rw [h11]; exact h.r11, by rw [h11]; exact h.top, by rw [h13]; exact h.due, h.low, h.cnt⟩

set_option maxHeartbeats 4000000 in
/-- **A line of another kind follows**, or none: the way out by `ps_plain__step`. -/
theorem kl_oth {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop} (j : Nat) (hS : ∀ p q, StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (j + 1) T p q)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat) :
    (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.oth g bi P v3) := by
  xenter hk
  obtain ⟨h0, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  clear hmem
  dsimp only [KlCut.g]
  xstep 3
  ·
    xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hc
  rw [hax] at hc
  have hwE : Win (bytesU x.L) (off x.ls j + P.length) (kEnd2 ++ [10]) :=
    win_app' (c := [0x7D]) (d := [0x7D, 0x0A]) hwD (win_brace_nl (by omega) hc) rfl
  have hbx : s.regs.rdx.toBitVec + 27#64 = lpAt x j (P.length + 3) := lp24 (c := 3) hdx
  xstep 1
  obtain ⟨⟨nm, hL⟩, hoff, hj1⟩ := h0.lam_line (s' := { s with regs := { s.regs with rbx := ⟨s.regs.rdx.toBitVec + 27#64⟩ } }) hT hwP hnl hv3 hwE hdi hbx
  refine lmL_made hLG hV ((hL.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl)) fun s1 p' q' e1 e2 hM => ?_
  have e1' : s1.regs.rsp = s.regs.rsp := e1
  show wpS _ _ _ s1 (Satisfies (LoopMem dc x _ ra t _ g s.regs.rsp.toBitVec))
  rw [← e1']
  refine lmStep hM (by omega) (by omega) fun s2 q2 e3 e4 hR hC => ?_
  rw [← e3]
  xrun hk stops ["ps_plain__step"]
  exact exit_end fun m hm => hS p' q2 g _ hR hC (lp_mem h6 h8 hm)

set_option maxHeartbeats 4000000 in
/-- **An application line follows**, or a line of another kind. -/
theorem kl_app {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (hN : NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat) :
    (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.app g bi P v3) := by
  xenter hk
  obtain ⟨h0, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrL, -, -, -, -⟩ := h0.core
  have hw := lp_reads (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hLP := hA.1
  rw [← h14] at hLP
  clear hmem
  dsimp only [KlCut.g]
  have m1 := hw.app
  have k1 := lp_rd hLP 2425168 8 (by decide) (by decide)
  xstep 2
  clear m1 k1
  xstep 1
  ·
    xcut (.oth g bi P v3)
    · exact ⟨h0.same, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩
    · exact hm
  rename_i hc
  rw [hax] at hc
  have hA2 : s.regs.rdx.toBitVec + 33#64 = lpAt x j (P.length + 9) := lp24 (c := 9) hdx
  have r2 := rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
    (off x.ls j + (P.length + 9)) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hA2
  have k2 := rd_at_off (n := 8) hrL (o := off x.ls j + (P.length + 9)) (by omega) hLA.2.2.2 hA2
  xstep 1
  clear r2 k2
  have m3 := hw.arg
  have k3 := lp_rd hLP 2425176 8 (by decide) (by decide)
  xstep 1
  clear m3 k3
  xstep 1
  ·
    xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hc2
  have hw9 : Win (bytesU x.L) (off x.ls j + (P.length + 9)) [0x3A, 0x7B, 0x22, 0x61, 0x72, 0x67, 0x22, 0x3A] :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc2 (by decide)
  have hw8 : Win (bytesU x.L) (off x.ls j + P.length + 1) [0x7D, 0x0A, 0x7B, 0x22, 0x61, 0x70, 0x70, 0x22] :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
  have hwE : Win (bytesU x.L) (off x.ls j + P.length) ((kEnd2 ++ [10]) ++ kApp0) :=
    win_app' (c := [0x7D, 0x7D, 0x0A, 0x7B, 0x22, 0x61, 0x70, 0x70, 0x22]) (win_app' (c := [0x7D]) hwD hw8 rfl) hw9 (by show _ = _ + 9; omega)
  have hbx : s.regs.rdx.toBitVec + 27#64 = lpAt x j (P.length + 3) := lp24 (c := 3) hdx
  obtain ⟨⟨nm, hL⟩, hoff, hj1⟩ := h0.lam_line (s' := { s with regs := { s.regs with rbx := ⟨s.regs.rdx.toBitVec + 27#64⟩ } }) hT hwP hnl hv3 (win_pre hwE) hdi hbx
  have hnx : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kApp0 := by
    refine ⟨hj1, ?_⟩
    have h := win_drop2 hwE
    rwa [show off x.ls j + P.length + (kEnd2 ++ [(10 : UInt8)]).length = off x.ls (j + 1) by rw [hoff]; show _ + 3 = _; omega] at h
  xstep 1
  refine lmL_next hLG hV (hL.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl) (by omega) hnx hA.1 fun s' p' q2 e1 e2 hon hwr => ?_
  have m2 := ends_rd (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (t := t) (q := qSt q2 c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (S := s'.regs.r14.toBitVec) (congrArg _ e2)
  have k2 := lp_rd hA.1 2425104 8 (by decide) (by decide)
  rw [← e2] at k2
  have e1' : s'.regs.rsp = s.regs.rsp := e1
  xrun hk stops ["ps_plain__x_on", "ps_plain__x_wrap"]
  · rename_i hu
    refine exit_end fun m hm => hN.app p' q2 g c0 t0 _ (hon hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm
  · rename_i hu
    refine exit_end fun m hm => hN.appw p' q2 g c0 t0 _ (hwr hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm

set_option maxHeartbeats 4000000 in
/-- **The line's end behind the type's number**, and another lambda line behind it. -/
theorem kl_type {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (hN : NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v3 : Nat) :
    (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.type g bi P d v3) := by
  xenter hk
  obtain ⟨h0, hNm, ⟨hwP0, hnl0, hdx0⟩, hd1, hd9, hNum, hv3, hdi, hcx⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrL, -, -, -, -⟩ := h0.core
  have hrm0 := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl0 hwP0) (show 64 ≤ 64 by omega)
  have hDl : d ≤ (x.L.drop (off x.ls j + P.length)).length := by rw [List.length_drop]; omega
  have hTx := hNum.text hDl (by omega)
  have hlT := bytesU_take_length hDl
  have hwP : Win (bytesU x.L) (off x.ls j) (P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d)) := win_app' hwP0 (win_lend hDl) rfl
  have hPl : (P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d)).length = P.length + d := by rw [List.length_append, hlT]
  have hT : TypeOK (HdLam p) (P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d)) bi (p.exprs.size - 1) v3 := ⟨P, _, hNm, rfl, hTx⟩
  have hnl : (10 : UInt8) ∉ P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d) := by
    rw [List.mem_append, not_or]; exact ⟨hnl0, hTx.1⟩
  have hdx : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + BitVec.ofNat 64 24 = lpAt x j (P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d)).length := by
    rw [hPl, hcx, BitVec.add_comm (BitVec.ofNat 64 d), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 d), ← BitVec.add_assoc]
    exact lpAt_add hdx0
  generalize P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d) = P' at hwP hPl hT hnl hdx
  clear hNum hNm hwP0 hnl0 hdx0 hDl hTx hlT hcx hd1 hd9
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P'.length + a)) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
      (off x.ls j + (P'.length + a)) w (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P'.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P'.length + a)) (by omega) hLA.2.2.2 ha
  clear hmem
  dsimp only [KlCut.g]
  xstep 2
  generalize s.regs.rcx.toBitVec + s.regs.rdx.toBitVec = rdx at hdx ⊢
  have r1 := rd 0 .W8 _ (lp24 (c := 0) hdx) (by decide)
  have k1 := rk 0 1 _ (lp24 (c := 0) hdx) (by decide)
  xstep 1
  clear r1 k1
  xstep 1
  ·
    xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hb
  have hwD : Win (bytesU x.L) (off x.ls j + P'.length) [0x7D] := win_cmp (w := .W8) (n := 1) (by omega) rfl rfl hb (by decide)
  have r2 := rd 1 .W64 _ (lp24 (c := 1) hdx) (by decide)
  have k2 := rk 1 8 _ (lp24 (c := 1) hdx) (by decide)
  xstep 1
  clear r2 k2
  have m1 := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (congrArg _ h14) 2425240 4189022105632443005#64
  have k3 := kt_ok hA.2.1 2425240
  rw [← h14] at k3
  xstep 1
  clear m1 k3
  xstep 1
  ·
    xcut (.app g bi P' v3)
    · exact ⟨h0.same, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, rfl⟩
    · exact hm
  rename_i hc
  have hwE : Win (bytesU x.L) (off x.ls j + P'.length) ((kEnd2 ++ [10]) ++ kLamW) :=
    win_app' (c := [0x7D]) hwD (win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)) rfl
  have hbx : rdx + 27#64 = lpAt x j (P'.length + 3) := lp24 (c := 3) hdx
  obtain ⟨⟨nm, hL⟩, hoff, hj1⟩ := h0.lam_line (s' := { s with regs := { s.regs with rbx := ⟨rdx + 27#64⟩ } }) hT hwP hnl hv3 (win_pre hwE) hdi hbx
  have hnx : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kLamW := by
    refine ⟨hj1, ?_⟩
    have h := win_drop2 hwE
    rwa [show off x.ls j + P'.length + (kEnd2 ++ [(10 : UInt8)]).length = off x.ls (j + 1) by rw [hoff]; show _ + 3 = _; omega] at h
  xstep 1
  refine lmL_next hLG hV (hL.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl) (by omega) hnx hA.1 fun s' p' q2 e1 e2 hon hwr => ?_
  have m2 := ends_rd (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (t := t) (q := qSt q2 c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (S := s'.regs.r14.toBitVec) (congrArg _ e2)
  have k2 := lp_rd hA.1 2425104 8 (by decide) (by decide)
  rw [← e2] at k2
  have e1' : s'.regs.rsp = s.regs.rsp := e1
  xrun hk stops ["ps_plain__kl", "ps_plain__kl_wrap"]
  · rename_i hu
    refine exit_end fun m hm => hN.lam p' q2 g c0 t0 _ (hon hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm
  · rename_i hu
    refine exit_end fun m hm => hN.lamw p' q2 g c0 t0 _ (hwr hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
