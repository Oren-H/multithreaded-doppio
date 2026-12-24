import ConLecheX86.F2.Prove.Walk.WnClear
import ConLecheX86.F2.Prove.Walk.WkCode
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Walk.Wn

variable [XHost]

def NumSt.turned (c : NumSt) : NumSt := ⟨c.num, c.old, c.wn, ⟨0#32, c.wk.turn + 1#32, c.wk.ser, c.wk.ents, c.wk.tab, c.wk.nodes, c.wk.mark, c.wk.acct, tookTurn c.wk.took, c.wk.kept⟩⟩

/-- The one cut: the entry. -/
def wkcuts (x : NumSt) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "wk_clear"
  pre _ s := s = t
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec x ∗ R))
  meas _ _ := 0

theorem turn_out {x : NumSt} {R : SepProp} {ra : Int64} {t s : MachineData} (hr : s.regs = t.regs) (ht : x.wk.turn.toNat + 1 < 2 ^ 32) {st : MachineState}
    (h : emptyC.Outcome 16 x.turned R ra s st) : clearC.Outcome 16 x R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, h4⟩, -, h5⟩ | ⟨h1, -⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h3
    rw [hr] at h1 h4 g1 g2 g3 g4 g5 g6
    refine Or.inl ⟨hpc, ⟨h1, h2, ⟨g1, g2, g3, g4, g5, g6⟩, ?_⟩, Kept.intro, trivial⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (sepConj_mono_left ?_) h) h) h4
    simp only [emptyC, clearC, MachineData.noMem, NumSt.turned, NumSt.cleared]
    rw [hr]
    exact SepProp.pure_elim fun ha => SepProp.pure_intro ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, ht⟩
  · exact h1.elim

set_option maxHeartbeats 4000000 in
theorem r_turn {k : Nat} (hk : XInfixAt WkCode.code_wk_clear k) (he : emptyC.Meets 16 (Kraken.Labels.label! "inst_rev_n_clear"))
    (x : NumSt) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : clearC.args x t.noMem) (hacc : clearC.acc x t.noMem)
    (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 16 t) (i : Unit) :
    (wkcuts x R ra t).Region (clearC.Outcome 16 x R ra t) i := by
  xenter hk
  subst hpre
  obtain ⟨hwS, hwT⟩ := id hacc
  replace hwS : WrOK s.regs.r14.toBitVec 4096 := hwS
  simp only [NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
  have hgo : ∀ (f : type_of% s.status) (m' : DataMem), decide (4294967296 ≤ 1 + x.wk.turn.toNat) = false →
      m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells s.regs.r14.toBitVec x.turned ∗ R)) →
      Runs (Kraken.Labels.label! "inst_rev_n_clear") { regs := s.regs, zmms := s.zmms, status := f, df := s.df, dmem := m' } ((wkcuts x R ra s).Tgt (clearC.Outcome 16 x R ra s) 0) := by
    intro f m' hc hmem'
    have ht : x.wk.turn.toNat + 1 < 2 ^ 32 := by
      simp only [decide_eq_false_iff_not] at hc; omega
    refine Contract.Meets.use (t := { regs := s.regs, zmms := s.zmms, status := f, df := s.df, dmem := m' }) he (x := x.turned) (R := R) (ra := ra) ⟨hal, hdf, ?_⟩ hargs hacc hstk (fun st h => ?_)
    · exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by decide) h) (sat_split_retCell hmem')
    · exact Eventually.done _ (Or.inl (turn_out rfl ht h))
  have hR : ∀ {P F : SepProp}, (P ⊢ R ∗ F) → (P ⊢ SepProp.anyHeap ∗ R) := fun h =>
    entails_trans h (entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono_left (entails_anyHeap _)))
  xrun hk
  ·
    have h0 : tookTurn x.wk.took = x.wk.took := by
      have h1 : x.wk.took = 0#64 := by assumption
      unfold tookTurn; rw [h1]; rfl
    refine exit_runs (fun m' hm' => hgo _ m' ‹_› ?_)
    simp only [NumCells, NumSt.turned, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
    rw [h0]
    xsep hm'
  ·
    xend
    exact Or.inr ⟨⟨rfl, rfl, rfl, hdf, Kept.intro⟩, Satisfies.mono (hR (by xent)) hm⟩
  ·
    have h0 : tookTurn x.wk.took = 1#64 := by
      unfold tookTurn; exact ite_eq_right (by simpa using ‹(x.wk.took == 0#64) = false›)
    refine exit_runs (fun m' hm' => hgo _ m' ‹_› ?_)
    simp only [NumCells, NumSt.turned, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
    rw [h0]
    xsep hm'
  ·
    xend
    exact Or.inr ⟨⟨rfl, rfl, rfl, hdf, Kept.intro⟩, Satisfies.mono (hR (by xent)) hm⟩

theorem turn_meets {k : Nat} (hk : XInfixAt WkCode.code_wk_clear k) (he : emptyC.Meets 16 (Kraken.Labels.label! "inst_rev_n_clear")) :
    clearC.Meets 16 (Kraken.Labels.label! "wk_clear") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (wkcuts x R ra t).runs_label (fun i => r_turn hk he x R ra t hargs hacc hdf hal hstk i) () rfl rfl hmem

end ConLecheX86.F2.Prove.Walk.Wn
