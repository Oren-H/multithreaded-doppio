import ConLecheX86.F2.Prove.Kept.SecondXSet
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Kept
open ConLecheX86.Model.FormSets (setOf count look)

namespace ConLecheX86.F2.Prove.Kept.SecondX

variable [XHost]

/-- The one cut: the entry. -/
def lcuts (x : X2Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "kr_x2_look"
  pre _ s := s = t
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (X2Cells t.regs.r14.toBitVec x.t ∗ R))
  meas _ _ := 0

/-- The return. -/
theorem l_ret {x : X2Args} {R : SepProp} {ra : Int64} {t st : MachineData} (hkept : Kept t st) (hdf : st.df = false) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64)
    (hsv : Kraken.X64.SysV.SavedRegs t st) (hk : KeptL t st) (hax : st.regs.rax.toBitVec.toNat = (look x.m x.h).getD 0)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (X2Cells t.regs.r14.toBitVec x.t ∗ R)) : x2LookC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsv, ?_⟩, hkept, trivial⟩
  refine sysv_ret_mem (by decide) (Satisfies.mono ?_ hm)
  rw [memRegion_zero, emp_sepConj]
  simp only [x2LookC]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (SepProp.pure_intro ⟨hax, ⟨hk.rdx, hk.rsi, hk.rdi, hk.r9, hk.r10, hk.r11⟩⟩))

set_option maxHeartbeats 4000000 in
theorem r_look {k : Nat} (hk : XInfixAt codeLook k) (x : X2Args) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : x2LookC.args x t.noMem) (hacc : x2LookC.acc x t.noMem)
    (hdf : t.df = false) (hstk : StackOK 0 t) (i : Unit) : (lcuts x R ra t).Region (x2LookC.Outcome 0 x R ra t) i := by
  xenter hk
  subst hpre
  obtain ⟨hdi, hh, hr⟩ := hargs
  obtain ⟨hS, hA⟩ := hacc
  replace hdi : s.regs.rdi.toBitVec.toNat = x.h := hdi
  replace hS : RdOK s.regs.r14.toBitVec 4096 := hS
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hrb : RdOK (s.regs.r14.toBitVec + 3880#64) 8 := hS.sub 3880 8 (by decide)
  have hq := ConLecheX86.Model.FormSets.setOf_lt x.h
  have hcn := places_count
  have hp : 4 * setOf x.h + 4 ≤ x.t.ws.length := by rw [hr.len]; lia
  have ha := set_addr (b := x.t.base) hdi hh
  have hans := hr.answer x.h
  have hback := set_cells x.t.base hp
  obtain ⟨a, haa⟩ : ∃ a, x.t.base + BitVec.ofNat 64 (8 * (4 * setOf x.h)) = a := ⟨_, rfl⟩
  have hra : RdOK a 32 := by
    have h4 : count = 4194304 := rfl
    have h5 := x2Bytes_eq
    rw [← haa]; exact hA.sub _ 32 (by lia)
  rw [haa] at hback ha
  generalize x.t.ws.getD (4 * setOf x.h) 0#64 = w0 at hans hback
  generalize x.t.ws.getD (4 * setOf x.h + 1) 0#64 = w1 at hans hback
  generalize x.t.ws.getD (4 * setOf x.h + 2) 0#64 = w2 at hans hback
  generalize x.t.ws.getD (4 * setOf x.h + 3) 0#64 = w3 at hans hback
  rw [half_cells a w0, half_cells _ w1, half_cells _ w2, half_cells _ w3] at hback
  simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd] at hback
  have ho : ∀ (st : MachineData), Kept s st → st.df = false → st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 → Kraken.X64.SysV.SavedRegs s st → KeptL s st →
      st.regs.rax.toBitVec.toNat = (look x.m x.h).getD 0 → (st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (X2Cells s.regs.r14.toBitVec x.t ∗ R)) → x2LookC.Outcome 0 x R ra s ⟨st, ra⟩ :=
    fun st h1 h2 h3 h4 h5 h6 h7 => l_ret h1 h2 h3 h4 h5 h6 h7
  simp only [X2Cells]
  rw [hback]
  xstep 4
  rw [ha]
  simp only [← half_eq hdi hh] at hans
  xrun hk
  all_goals
    xend
    refine ho _ ⟨rfl, rfl, rfl, rfl⟩ hdf rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ (by simp only [X2Cells]; rw [hback]; xsep hm)
    rw [hans]
    repeat' split
    all_goals first
      | exact hi_nat _
      | rfl
      | (exfalso; simp_all)

theorem look_meets_code {k : Nat} (hk : XInfixAt codeLook k) : x2LookC.Meets 0 (Kraken.Labels.label! "kr_x2_look") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨-, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  exact (lcuts x R ra t).runs_label (fun i => r_look hk x R ra t hargs hacc hdf hstk i) () rfl rfl hmem

end ConLecheX86.F2.Prove.Kept.SecondX
