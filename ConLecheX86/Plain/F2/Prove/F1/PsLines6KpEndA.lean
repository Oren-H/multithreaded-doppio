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
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)
open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_prefix win_lend win_app' bytesU_take_length nlf_bytesU rd_at_off)
open _root_.ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
/-- **An application line follows**, or a line of another kind. -/
theorem kp_app {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (hN : NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.app g bi P v3) := by
  xenter hk
  obtain ⟨h0, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrL, -, -, -, -⟩ := h0.core
  have hw := lp_reads (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hLP := hA.1
  rw [← h14] at hLP
  clear hmem
  dsimp only [KpCut.g]
  have m1 := hw.app
  have k1 := lp_rd hLP 2425168 8 (by decide) (by decide)
  xstep 2
  clear m1 k1
  xstep 1
  ·
    xcut (.lam g bi P v3)
    · exact ⟨h0.same, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩
    · exact hm
  rename_i hc
  rw [hax] at hc
  have hA2 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 47#64 = lpAt x j (P.length + (n + 15)) :=
    (end_adr (c := 47) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  have r2 := rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
    (off x.ls j + (P.length + (n + 15))) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hA2
  have k2 := rd_at_off (n := 8) hrL (o := off x.ls j + (P.length + (n + 15))) (by omega) hLA.2.2.2 hA2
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
  have hw9 : Win (bytesU x.L) (off x.ls j + (P.length + (n + 15))) [0x3A, 0x7B, 0x22, 0x61, 0x72, 0x67, 0x22, 0x3A] :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc2 (by decide)
  rw [show off x.ls j + (P.length + (n + 15)) = off x.ls j + P.length + 7 + n + 8 by omega] at hw9
  have hw8 : Win (bytesU x.L) (off x.ls j + P.length + 7 + n) ((kEnd1 ++ [10]) ++ kApp0) :=
    win_app' (c := [0x7D, 0x0A, 0x7B, 0x22, 0x61, 0x70, 0x70, 0x22]) (win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)) hw9 rfl
  obtain ⟨hoff, hl, nm, hL⟩ := pi_whole h0 (by omega) (by omega) hT hnl hwP hwD (win_pre hw8) hv3
  have hnx : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kApp0 := by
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
  xrun hk stops ["ps_plain__x_on", "ps_plain__x_wrap"]
  · rename_i hu
    refine exit_end fun m hm => hN.app p' q2 g c0 t0 _ (hon hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm
  · rename_i hu
    refine exit_end fun m hm => hN.appw p' q2 g c0 t0 _ (hwr hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
