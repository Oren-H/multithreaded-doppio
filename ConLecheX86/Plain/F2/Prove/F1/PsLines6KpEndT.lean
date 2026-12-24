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
/-- **The line's end behind the type's number**, and another arrow line behind it. -/
theorem kp_type {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (hN : NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v3 : Nat) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.type g bi P d v3) := by
  xenter hk
  obtain ⟨h0, hNm, ⟨hwP0, hnl0, hdx0⟩, hd1, hd9, hNum, hv3, hdi, hcx⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h10 := h0.r10n (by omega) (by omega)
  obtain ⟨-, -, -, -, -, -, hbp, -, -, -, -, -, -, -, -, hrL, -, -, -, -⟩ := h0.core
  have hrm0 := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl0 hwP0) (show 64 ≤ 64 by omega)
  have hDl : d ≤ (x.L.drop (off x.ls j + P.length)).length := by rw [List.length_drop]; omega
  have hTx := hNum.text hDl (by omega)
  have hlT := bytesU_take_length hDl
  have hwP : Win (bytesU x.L) (off x.ls j) (P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d)) := win_app' hwP0 (win_lend hDl) rfl
  have hPl : (P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d)).length = P.length + d := by rw [List.length_append, hlT]
  have hT : TypeOK HdPi (P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d)) bi (p.exprs.size - 1) v3 := ⟨P, _, hNm, rfl, hTx⟩
  have hnl : (10 : UInt8) ∉ P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d) := by
    rw [List.mem_append, not_or]; exact ⟨hnl0, hTx.1⟩
  have hdx : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + BitVec.ofNat 64 24 = lpAt x j (P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d)).length := by
    rw [hPl, hcx, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 d)]
    exact lpAt_add hdx0
  generalize P ++ bytesU ((x.L.drop (off x.ls j + P.length)).take d) = P' at hwP hPl hT hnl hdx
  clear hNum hNm hwP0 hnl0 hdx0 hDl hTx hlT hcx hd1 hd9
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  have rd := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P'.length + a)) (hb : a + 8 ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
      (off x.ls j + (P'.length + a)) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) ha
  have rk := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P'.length + a)) (hb : a + 8 ≤ 64) =>
    rd_at_off (n := 8) hrL (o := off x.ls j + (P'.length + a)) (by omega) hLA.2.2.2 ha
  clear hmem
  dsimp only [KpCut.g]
  xstep 2
  have r1 := rd 0 _ hdx (by omega)
  have k1 := rk 0 _ hdx (by omega)
  rw [Nat.add_zero] at r1
  xstep 1
  clear r1 k1
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hc1
  have hA1 : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 31#64 = lpAt x j (P'.length + (n - 1)) :=
    (end_adr (c := 31) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  have r2 := rd (n - 1) _ hA1 (by omega)
  have k2 := rk (n - 1) _ hA1 (by omega)
  xstep 1
  clear r2 k2
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hc2
  have hwD := h0.due_at (o := off x.ls j + P'.length) (by omega) (by omega) hrm (hc1.trans hbp) (by
    rw [show off x.ls j + P'.length + (n - 1) = off x.ls j + (P'.length + (n - 1)) by omega]; exact hc2)
  have hA2 : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 39#64 = lpAt x j (P'.length + (7 + n)) :=
    (end_adr (c := 39) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  have r3 := rd (7 + n) _ hA2 (by omega)
  have k3 := rk (7 + n) _ hA2 (by omega)
  xstep 1
  clear r3 k3
  have m4 := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (congrArg _ h14) 2425248 7021797253479860861#64
  have k4 := kt_ok hA.2.1 2425248
  rw [← h14] at k4
  xstep 1
  clear m4 k4
  have e8 : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (P'.length + (7 + n))) x.L)) = win x.L (off x.ls j + P'.length + 7 + n) := by
    rw [show off x.ls j + (P'.length + (7 + n)) = off x.ls j + P'.length + 7 + n by omega]
  xstep 1
  ·
    xcut (.app g bi P' v3)
    · exact ⟨h0.same, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, e8⟩
    · exact hm
  rename_i hc
  rw [e8] at hc
  have hw8 : Win (bytesU x.L) (off x.ls j + P'.length + 7 + n) ((kEnd1 ++ [10]) ++ kPiW) :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
  obtain ⟨hoff, hl, nm, hL⟩ := pi_whole h0 (by omega) (by omega) hT hnl hwP hwD (win_pre hw8) hv3
  have hnx : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kPiW := by
    refine ⟨h0.goes_on hoff hl, ?_⟩
    have h := win_drop2 hw8
    rwa [show off x.ls j + P'.length + 7 + n + (kEnd1 ++ [(10 : UInt8)]).length = off x.ls (j + 1) by
      rw [hoff, show (kEnd1 ++ [(10 : UInt8)]).length = 2 from rfl]; omega] at h
  have hbx : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 41#64 = lpAt x j (P'.length + n + 9) :=
    (end_adr (c := 41) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  xstep 1
  refine lmP_next hLG hV (hL _ hdi hbx rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl) (by omega) hnx hA.1 fun s' p' q2 e1 e2 hon hwr => ?_
  have m2 := ends_rd (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (t := t) (q := qSt q2 c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (S := s'.regs.r14.toBitVec) (congrArg _ e2)
  have k2 := lp_rd hA.1 2425104 8 (by decide) (by decide)
  rw [← e2] at k2
  have e1' : s'.regs.rsp = s.regs.rsp := e1
  xrun hk stops ["ps_plain__kp", "ps_plain__kp_wrap"]
  · rename_i hu
    refine exit_end fun m hm => hN.pi p' q2 g c0 t0 _ (hon hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm
  · rename_i hu
    refine exit_end fun m hm => hN.piw p' q2 g c0 t0 _ (hwr hu).same ?_
    show Satisfies (LoopMem dc x _ ra t _ g s'.regs.rsp.toBitVec) m
    rw [e1']; exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
