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

omit [XHost] in
/-- The low 16 bits of a 64-bit load are the 16-bit load of its first two bytes. -/
theorem wob_low16 {bs : List (BitVec 8)} : BitVec.setWidth 16 (wordOfBytes .W64 bs) = wordOfBytes .W16 (bs.take 2) := by
  unfold wordOfBytes
  rw [List.map_take, ← BitVec.ofInt_ofBytes_take 16 2 rfl]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.ofBytes_ge_zero (bs.map UInt8.ofBitVec))
  rw [hn]
  simp only [Width.bits, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
/-- **A line of another kind follows**, or none: the way out by `ps_plain__step`. -/
theorem kp_oth {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (hS : ∀ p q, StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (j + 1) T p q)
    (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.oth g bi P v3) := by
  xenter hk
  obtain ⟨h0, hT, ⟨hwP, hnl, hdx⟩, hv3, hdi, hwD, hax⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := h0.core.2.2.1
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  clear hmem
  dsimp only [KpCut.g]
  xstep 3
  ·
    xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hc
  have hw2 : Win (bytesU x.L) (off x.ls j + P.length + 7 + n) (kEnd1 ++ [10]) := by
    refine win_cmp (w := .W16) (n := 2) (v := 2685#16) (by omega) rfl rfl ?_ (by decide)
    rw [← hc, hax, wob_low16, List.take_take]
    rfl
  obtain ⟨hoff, hl, nm, hL⟩ := pi_whole h0 (by omega) (by omega) hT hnl hwP hwD hw2 hv3
  have hbx : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 41#64 = lpAt x j (P.length + n + 9) :=
    (end_adr (c := 41) hdx h10 (by omega)).trans (lpAt_eq (by omega))
  xstep 1
  refine lmP_made hLG hV (hL _ hdi hbx rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl) fun s1 p' q' e1 e2 hM => ?_
  have e1' : s1.regs.rsp = s.regs.rsp := e1
  show wpS _ _ _ s1 (Satisfies (LoopMem dc x _ ra t _ g s.regs.rsp.toBitVec))
  rw [← e1']
  refine lmStep hM (by omega) (by omega) fun s2 q2 e3 e4 hR hC => ?_
  rw [← e3]
  xrun hk stops ["ps_plain__step"]
  exact exit_end fun m hm => hS p' q2 g _ hR hC (lp_mem h6 h8 hm)

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
