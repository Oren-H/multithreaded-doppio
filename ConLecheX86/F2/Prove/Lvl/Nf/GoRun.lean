import ConLecheX86.F2.Prove.Lvl.Nf.GoImaxHead
import ConLecheX86.F2.Prove.Lvl.Nf.GoKeep
import ConLecheX86.F2.Prove.Lvl.Nf.GoProbe
import ConLecheX86.F2.Prove.Lvl.Nf.GoMax2
import ConLecheX86.F2.Prove.Lvl.Nf.GoSucc

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

variable [XHost]

def scuts (x : GoA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "lvl_nf_go__make"
  pre _ s := Mk x t s
  mem _ _ := Satisfies (EM x lo R ra t)
  meas _ _ := 0

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 2000000 in
/-- **No level of nesting is left**: 0. -/
theorem r_stop (hG : Give x lo t) (h0 : x.d = 0) : (scuts x lo R ra t).Region ((goAt 0).Out x lo R ra t) () := by
  xenter hk
  have hM : Mk x t s := hpre
  obtain ⟨hF, -, hbp, -, -, -, -, -, a9, a10⟩ := hG.args
  have hdep := a9.dep
  rw [h0] at hdep
  have hFw := hF.wr
  have hb : x.F = s.regs.rbp.toBitVec := by rw [hM.rbp]; exact hbp.symm
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hM.rsp]; have := (hG.area.guard (slack := 0) (by have := hG.area.1; omega)).1; simpa using this
  have hrsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hM.rsp]
  unfold EM FrM
  rw [hrsp]
  rw [hb] at hFw ⊢
  xstep 3
  · xrun hk
    xend
    refine Proc.out_ret (c := goAt 0) { x.f with dep := x.f.dep - 1#32 } hG.area.1 hG.top (by rw [hrsp]) hM.df ⟨hM.rbx, hM.rbp, hM.r14, hM.r15⟩ ⟨⟨a9.lens.bits, a9.lens.tab, a9.lens.W⟩, ?_⟩ ?_
    · rw [h0, go_stop hM.nz hM.new]; rfl
    · show _ ⊨ _ ∗ (_ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F { x.f with dep := x.f.dep - 1#32 }) ∗ R))
      unfold FrM
      rw [hrsp, hb]
      xsep hm
  · rename_i h1
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1; omega

end

/-- **`lvl_nf_go` meets its contract at every number of levels.** -/
theorem go_at {k : Nat} (hk : XInfixAt Go.code k) (hget : getC.Meets (Kraken.Labels.label! "lvl_nf_get")) (hhave : haveC.Meets (Kraken.Labels.label! "lvl_nf_have"))
    (hside : sideC.Meets (Kraken.Labels.label! "lvl_nf_side")) (hins : insC.Meets (Kraken.Labels.label! "lvl_nf_ins")) (hadd : addC.Meets (Kraken.Labels.label! "lvl_nf_add")) :
    ∀ n, (goAt n).Meets (Kraken.Labels.label! "lvl_nf_go")
  | 0 => by
    intro x lo R ra t hdf har hroom htop hargs hmem
    have hG : Give x lo t := ⟨hargs.1, har, hroom, htop⟩
    refine runs_trans ((hcuts x lo R ra t).runs_label (post := fun st => (goAt 0).Out x lo R ra t st ∨ (st.pc = Kraken.Labels.label! "lvl_nf_go__make" ∧ Mk x t st.data ∧ st.data.dmem ⊨ EM x lo R ra t))
      (fun _ => r_head hk x 0 lo R ra t hget hG (fun st h => Or.inl h) (fun s' h1 h2 => Or.inr ⟨rfl, h1, h2⟩)) () rfl ⟨rfl, hdf⟩ hmem) ?_
    rintro ⟨sd, pc⟩ (h | ⟨h1, h2, h3⟩)
    · exact Runs.done h
    · dsimp only at h1 h2 h3 ⊢
      rw [h1]
      exact (scuts x lo R ra t).runs_label (fun _ => r_stop hk x lo R ra t hG hargs.2) () rfl h2 h3
  | d + 1 => by
    intro x lo R ra t hdf har hroom htop hargs hmem
    have hG : Give x lo t := ⟨hargs.1, har, hroom, htop⟩
    have hE := hG.env hargs.2
    have hgo := go_at hk hget hhave hside hins hadd d
    have hme : cutMeas x .make < cutMeas x .entry := by
      have h0 : 0 < sizeOf x.l := by cases x.l <;> simp only [Level.zero.sizeOf_spec, Level.succ.sizeOf_spec, Level.max.sizeOf_spec, Level.imax.sizeOf_spec, Level.param.sizeOf_spec] <;> omega
      simp only [cutMeas]; omega
    refine (cuts x d lo R ra t).runs_label (fun c => ?_) .entry rfl ⟨hE, rfl, hdf⟩ hmem
    cases c with
    | entry =>
      intro s hpre m hm
      have h := r_head hk x (d + 1) lo R ra t hget hG (T := (cuts x d lo R ra t).Tgt ((goAt (d + 1)).Out x lo R ra t) (cutMeas x .entry)) (fun st h => Or.inl h)
        (fun s' h1 h2 => Or.inr ⟨.make, rfl, ⟨⟨hE, h1⟩, h2⟩, hme⟩) s hpre.2 m hm
      refine Runs.mono h ?_
      rintro st (h | ⟨j, -, -, hj⟩)
      · exact h
      · exact absurd hj (Nat.not_lt_zero _)
    | make => exact r_make hk x d lo R ra t hgo hG
    | sCopy f σ r i => exact r_sCopy hk x d lo R ra t hins f σ r i
    | param f y => exact r_param hk x d lo R ra t f y
    | mFirst f σ v a c => exact r_mfirst hk x d lo R ra t hside hgo f σ v a c
    | mSecond f σ v a c acc b => exact r_msecond hk x d lo R ra t hside hhave hadd f σ v a c acc b
    | imax f a c => exact r_imax hk x d lo R ra t hgo f a c
    | iCond f σ rc a acc j b re => exact Imax.r_iCond hk x d lo R ra t hins f σ rc a acc j b re
    | iCopy f σ rc a D j b cu => exact Imax.r_iCopy hk x d lo R ra t f σ rc a D j b cu
    | iEach f σ rc a D acc m b => exact Imax.r_iEach hk x d lo R ra t hadd f σ rc a D acc m b
    | keep f σ r => exact r_keep hk x d lo R ra t f σ r
    | probe f σ r n e => exact r_probe hk x d lo R ra t f σ r n e
    | fail f => exact r_fail hk x d lo R ra t f

/-- **`lvl_nf_go` meets its contract**, the other routines' contracts given. -/
theorem go_meets_of {k : Nat} (hk : XInfixAt Go.code k) (hget : getC.Meets (Kraken.Labels.label! "lvl_nf_get")) (hhave : haveC.Meets (Kraken.Labels.label! "lvl_nf_have"))
    (hside : sideC.Meets (Kraken.Labels.label! "lvl_nf_side")) (hins : insC.Meets (Kraken.Labels.label! "lvl_nf_ins")) (hadd : addC.Meets (Kraken.Labels.label! "lvl_nf_add")) :
    goC.Meets (Kraken.Labels.label! "lvl_nf_go") := fun x lo R ra t hdf har hroom htop hargs hmem =>
  go_at hk hget hhave hside hins hadd x.d x lo R ra t hdf har hroom htop ⟨hargs, rfl⟩ hmem

end ConLecheX86.F2.Prove.Lvl.Nf
