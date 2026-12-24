import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpEnd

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

omit [XHost] in
/-- The first of two texts that stand one behind the other. -/
theorem win_pre {Z : List UInt8} {o : Nat} {c1 c2 : List UInt8} (h : Win Z o (c1 ++ c2)) : Win Z o c1 := by
  unfold Win at h ⊢
  have h' := congrArg (List.take c1.length) h
  rw [List.take_take, Nat.min_eq_left (by rw [List.length_append]; omega), List.take_left' rfl] at h'
  exact h'

section
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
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

set_option maxHeartbeats 4000000 in
/-- **A lambda line follows**, or a line of another kind. -/
theorem kp_lam {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (hN : NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.lam g bi P v3) := by
  xenter hk
  obtain ⟨h0, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  have m1 := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (congrArg _ h14) 2425240 4189022105632443005#64
  have k1 := kt_ok hA.2.1 2425240
  rw [← h14] at k1
  clear hmem
  dsimp only [KpCut.g]
  xstep 2
  clear m1 k1
  xstep 1
  ·
    xcut (.oth g bi P v3)
    · exact ⟨h0.same, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩
    · exact hm
  rename_i hc
  rw [hax] at hc
  have hw8 : Win (bytesU x.L) (off x.ls j + P.length + 7 + n) ((kEnd1 ++ [10]) ++ kLamW) :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
  obtain ⟨hoff, hl, nm, hL⟩ := pi_whole h0 (by omega) (by omega) hT hnl hwP hwD (win_pre hw8) hv3
  have hnx : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kLamW := by
    refine ⟨h0.goes_on hoff hl, ?_⟩
    have h := win_drop2 hw8
    rwa [show off x.ls j + P.length + 7 + n + (kEnd1 ++ [(10 : UInt8)]).length = off x.ls (j + 1) by
      rw [hoff, show (kEnd1 ++ [(10 : UInt8)]).length = 2 from rfl]; omega] at h
  have hbx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 41#64 = lpAt x j (P.length + n + 9) :=
    (end_adr (c := 41) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  xstep 1
  refine lmP_next hLG hV (hL _ hdi hbx rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl) (by omega) hnx hA.1 fun s' p' q2 e1 e2 hon hwr => ?_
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
