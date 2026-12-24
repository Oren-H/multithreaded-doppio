import ConLecheX86.F2.Prove.Env.Contracts
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Env.Ends

def codePush : Program := ⸨prog|
ovl_push_end:
  addl $1, 3860(%r14)
  movl $0, 3856(%r14)
  retq⸩

def codePop0 : Program := ⸨prog|
ovl_pop_end:
  addl $1, 3860(%r14)
  movl $0, 3856(%r14)
  testq %r9, %r9
  jne ovl_pop_end__ret
  movq 1392(%r14), %rax
  movq %rax, 544(%r14)⸩

def codePop1 : Program := ⸨prog|
ovl_pop_end__ret:
  retq⸩

def codePop : Program := codePop0 ++ codePop1

structure PairWords where
  r : Nat
  p : Nat

structure PopWords extends PairWords where
  rb : BitVec 64
  top : BitVec 64

def PairW (S : BitVec 64) (r p : Nat) : SepProp := ((S + 3856#64) ↦₃₂ BitVec.ofNat 32 r) ∗ ((S + 3860#64) ↦₃₂ BitVec.ofNat 32 p)

section Contracts
variable [XHost]

def ovlPushEndC : Contract PairWords where
  pre x t := PairW t.regs.r14.toBitVec x.r x.p
  post x t _ := PairW t.regs.r14.toBitVec ConLecheX86.F2.Prove.Kept.PairHome.hBound (x.p + 1)
  acc _ t := WrOK t.regs.r14.toBitVec 4096

def ovlPopEndC : Contract PopWords where
  pre x t := PairW t.regs.r14.toBitVec x.r x.p ∗ ((t.regs.r14.toBitVec + 544#64) ↦₆₄ x.top) ∗ ((t.regs.r14.toBitVec + 1392#64) ↦₆₄ x.rb)
  post x t _ := PairW t.regs.r14.toBitVec ConLecheX86.F2.Prove.Kept.PairHome.hBound (x.p + 1) ∗
    ((t.regs.r14.toBitVec + 544#64) ↦₆₄ (if t.regs.r9.toBitVec = 0#64 then x.rb else x.top)) ∗ ((t.regs.r14.toBitVec + 1392#64) ↦₆₄ x.rb)
  acc _ t := WrOK t.regs.r14.toBitVec 4096

end Contracts

inductive Cut | entry

def cuts {α : Type} (l : String) (c : Contract α) (x : α) (R : SepProp) (ra : Int64) (t : MachineData) [XHost] : Cuts Cut where
  lab | .entry => l
  pre | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ WrOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 8
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (c.pre x t.noMem ∗ R))
  meas | .entry => fun _ => 0

theorem inc_w (g : Nat) : BitVec.ofNat 32 g + 1#32 = BitVec.ofNat 32 (g + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem low_len (n : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

variable [XHost]

omit [XHost] in
theorem ret_out {α : Type} {c : Contract α} (hres : ∀ x t s, c.res x t s) {x : α} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (c.post x t.noMem st.noMem ∗ R)) : c.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, hres _ _ _⟩
  apply sysv_ret_mem (by lia)
  simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)) hm

theorem push_region {k : Nat} (hk : XInfixAt codePush k) (x : PairWords) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "ovl_push_end" ovlPushEndC x R ra t).Region (ovlPushEndC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hw, hrS⟩ := hpre
  simp only [ovlPushEndC, PairW, ← hregs]
  xrun hk
  xend
  rw [inc_w] at hm
  refine ret_out (fun _ _ _ => trivial) (by rw [← hregs]) hdf ⟨by rw [← hregs], by rw [← hregs], by rw [← hregs], by rw [← hregs], by rw [← hregs], by rw [← hregs]⟩ ?_
  show m ⊨ _
  simp only [← hregs, ConLecheX86.F2.Prove.Kept.PairHome.bound_w]
  xsep hm

theorem push_end_meets_code {k : Nat} (hk : XInfixAt codePush k) : ovlPushEndC.Meets 0 (Kraken.Labels.label! "ovl_push_end") := by
  intro x R ra t hcall _ hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts "ovl_push_end" ovlPushEndC x R ra t).runs_label (fun | .entry => push_region hk x R ra t) .entry rfl ⟨rfl, hdf, hacc, hstk.ret (by decide)⟩ hmem

theorem pop_region {k : Nat} (hk : XInfixAt codePop k) (x : PopWords) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "ovl_pop_end" ovlPopEndC x R ra t).Region (ovlPopEndC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hw, hrS⟩ := hpre
  simp only [ovlPopEndC, PairW, ← hregs]
  xrun hk
  ·
    have h9 : ¬ (s.regs.r9.toBitVec = 0#64) := by
      intro h
      have h0 : (s.regs.r9.toBitVec == 0#64) = false := by assumption
      rw [h] at h0
      exact absurd h0 (by decide)
    xend
    rw [inc_w] at hm
    refine ret_out (fun _ _ _ => trivial) (by rw [← hregs]) hdf ⟨by rw [← hregs], by rw [← hregs], by rw [← hregs], by rw [← hregs], by rw [← hregs], by rw [← hregs]⟩ ?_
    show m ⊨ _
    simp only [← hregs, ConLecheX86.F2.Prove.Kept.PairHome.bound_w, ite_eq_right h9]
    xsep hm
  ·
    have h9 : s.regs.r9.toBitVec = 0#64 := by assumption
    xend
    rw [inc_w] at hm
    refine ret_out (fun _ _ _ => trivial) (by rw [← hregs]) hdf ⟨by rw [← hregs], by rw [← hregs], by rw [← hregs], by rw [← hregs], by rw [← hregs], by rw [← hregs]⟩ ?_
    show m ⊨ _
    simp only [← hregs, ConLecheX86.F2.Prove.Kept.PairHome.bound_w, ite_eq_left h9]
    xsep hm

theorem pop_end_meets_code {k : Nat} (hk : XInfixAt codePop k) : ovlPopEndC.Meets 0 (Kraken.Labels.label! "ovl_pop_end") := by
  intro x R ra t hcall _ hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts "ovl_pop_end" ovlPopEndC x R ra t).runs_label (fun | .entry => pop_region hk x R ra t) .entry rfl ⟨rfl, hdf, hacc, hstk.ret (by decide)⟩ hmem

theorem jump_runs {α β : Type} {c : Contract α} {d : Contract β} {l : String} (hc : c.Meets 0 (Kraken.Labels.label! l)) (hno : ∀ x t a s, ¬ c.ends x t a s) {y : α} {x : β} {R F : SepProp}
    {ra : Int64} {t s : MachineData} (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 0 t) (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hargs : c.args y s.noMem) (hacc : c.acc y s.noMem) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (c.pre y s.noMem ∗ F))
    (hres : ∀ s', d.res x t.noMem s') (hpost : ∀ s', c.post y s.noMem s' ∗ F ⊢ d.post x t.noMem s' ∗ R) :
    Runs (Kraken.Labels.label! l) s (d.Outcome 0 x R ra t) := by
  refine Contract.Meets.use hc (x := y) (R := F) (ra := ra) ⟨by show s.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp]; exact hal, hdf, ?_⟩ hargs hacc (by unfold StackOK; rw [hsp]; exact hstk) ?_
  · refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (n := 0) (by decide) h) (sat_split_retCell ?_)
    rw [memRegion_zero, emp_sepConj]
    exact hm
  · rintro st (⟨hpc, ⟨h1, h2, h3, h4⟩, hk, -⟩ | ⟨he, -⟩)
    · refine Runs.done (Or.inl ⟨hpc, ⟨by rw [h1, hsp], h2, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, hres _⟩)
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h3
        exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
      · rw [← hsp]
        exact Std.ExtHashMap.sep_mono (fun _ hh => hh) (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh2 => hh2) (fun _ hh2 => SepProp.Satisfies.mono (hpost _) hh2) hh) h4
    · exact absurd he (hno _ _ _ _)

end ConLecheX86.F2.Prove.Env.Ends
