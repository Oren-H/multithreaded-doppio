import ConLecheX86.F2.Prove.Kept.XPutWFind
import ConLecheX86.F2.Store.GivenReads
import ConLecheX86.Prove.Kept.Tail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.KrFarX
open ConLecheX86.F2.Prove.Kept.SecondX (x2PutC X2HeldIs takeIs X1Cells xCells_two)

namespace ConLecheX86.F2.Prove.Kept.XPutW

variable [XHost]

omit [XHost] in
theorem ret_cells {d : Nat} {Q : SepProp} {r : BitVec 64} {m : DataMem} (hd : d ≤ 2 ^ 64)
    (h : (Kraken.Stack.Owned 8 r ⋆ (Kraken.X64.Stack.Reserve d r ⋆ SepProp.Satisfies Q)) m) :
    m ⊨ memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 d) d ∗ Q :=
  sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned hd h) h)

omit [XHost] in
theorem open_two {r S : BitVec 64} {ra : Int64} {t : XImg} {G : SepProp} :
    ((r ↦₆₄ ra.toBitVec) ∗ memRegion (r - 72#64) 72 ∗ (XCells S t ∗ G)) = (X2HeldIs S t.base2 t.off2 t.m2 ∗ ((r ↦₆₄ ra.toBitVec) ∗ memRegion (r - 72#64) 72 ∗ X1Cells S t ∗ G)) := by
  rw [xCells_two]; ac_rfl

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (hput2 : x2PutC.Meets 72 (Kraken.Labels.label! "kr_x2_put")) (s0 : MachineData) {t : XImg} {h v : Nat} {us : List (BitVec 32)} {n ovl : BitVec 64}
    (F : SepProp) (ra : Int64) (hdf0 : s0.df = false) (hh : h < 2 ^ 32) (h0 : 0 < h) (hv0 : 0 < v) (hlen : h < us.length) (hB : RdOK s0.regs.r15.toBitVec (4 * us.length)) (h2 : WrOK t.base2 ConLecheX86.F2.Prove.Kept.SecondX.x2Bytes) :
    (pcuts s0 t h v (WCells s0.regs.r14.toBitVec s0.regs.r15.toBitVec us n ovl ∗ F) ra).Region
      (Done s0 ra (t.putKW (quietW us h s0.regs.r11.toBitVec n ovl) h v) (WCells s0.regs.r14.toBitVec s0.regs.r15.toBitVec us n ovl ∗ F)) .full := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, h11, hdx, hS, hrs, hstk, hal⟩, hz, hc⟩ := hpre
  obtain ⟨hsr, hsw⟩ := id hstk
  have hsv := hsaved
  obtain ⟨-, -, -, -, h14, h15⟩ := hsv
  rw [putKW_full hz hc]
  rw [← h14, ← h15, ← h11]
  rw [← h15] at hB
  have hdl : s.regs.rdi.toBitVec.toNat < us.length := by rw [hdi]; exact hlen
  have keep : ∀ (st : MachineData) (q : Bool), q = false → st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 → Kraken.X64.SysV.SavedRegs s st → st.df = s.df → Kept s st →
      st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (XCells s.regs.r14.toBitVec t ∗ (WCells s.regs.r14.toBitVec s.regs.r15.toBitVec us n ovl ∗ F)) →
      Done s0 ra (if q then { t with m2 := takeIs t.off2 t.m2 h (BitVec.ofNat 32 v) } else t) (WCells s.regs.r14.toBitVec s.regs.r15.toBitVec us n ovl ∗ F) ⟨st, ra⟩ := by
    intro st q hq h1 h2 h3 h4 hm
    rw [hq]
    exact done_of hsp hsaved hdf hkept h1 h2 h3 h4 hm
  refine wpS_conseq (M' := SepProp.Satisfies _) (fun m hm => by rw [open_two] at hm; exact hm) ?_
  unfold WCells
  xrun hk
  ·
    rename_i hq1 hq2 hq3
    have hq : quietW us h s.regs.r11.toBitVec n ovl = true := by
      rw [hdi] at hq3
      unfold quietW
      rw [hq1, hq2, hq3]
      simp only [BEq.rfl, Bool.and_self]
    rw [hq, ite_eq_left rfl]
    refine exit_runs (fun m hm => ?_)
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) (hput2 ⟨t.base2, t.off2, t.m2, h, v⟩ (X1Cells s.regs.r14.toBitVec t ∗ (WCells s.regs.r14.toBitVec s.regs.r15.toBitVec us n ovl ∗ F)) ra _ ?_ ?_ ?_ hstk)
    rotate_left
    · refine Tail.call_of_heap hal (hdf.trans hdf0) (by decide) ?_
      simp only [x2PutC, MachineData.noMem]
      unfold WCells
      xsep hm
    · exact ⟨hdi, h0, hh, hdx, hv0⟩
    · exact ⟨hS, h2⟩
    · obtain ⟨sd, pc⟩ := st
      rcases hst with ⟨hpc, ⟨hrsp', hdf', hsv', hm'⟩, hk', -⟩ | ⟨he, -⟩
      · dsimp only at hpc hrsp' hdf' hsv' hk' hm'
        subst hpc
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv'
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsaved
        refine Or.inl ⟨rfl, by rw [← hsp]; exact hrsp', ⟨g1.trans e1, g2.trans e2, g3.trans e3, g4.trans e4, g5.trans e5, g6.trans e6⟩, hdf'.trans hdf0.symm, Kept.intro, ?_⟩
        rw [← hsp, ← h14]
        have hc := ret_cells (by decide) hm'
        simp only [x2PutC, MachineData.noMem] at hc
        rw [xCells_two]
        refine SepProp.Satisfies.mono (Entails.of_eq ?_) hc
        show _ = (memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ ((X1Cells s.regs.r14.toBitVec t ∗
          X2HeldIs s.regs.r14.toBitVec t.base2 t.off2 (takeIs t.off2 t.m2 h (BitVec.ofNat 32 v))) ∗ (WCells s.regs.r14.toBitVec s.regs.r15.toBitVec us n ovl ∗ F)))
        ac_rfl
      · exact he.elim
  all_goals
    xend
    refine keep _ _ ?_ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    · rename_i hq1
      unfold quietW
      first
        | rw [hq1, Bool.false_and, Bool.false_and]
        | rw [hq1, Bool.and_false, Bool.false_and]
        | rw [hdi] at hq1; rw [hq1, Bool.and_false]
    · rw [open_two]
      unfold WCells
      xsep hm

end ConLecheX86.F2.Prove.Kept.XPutW
