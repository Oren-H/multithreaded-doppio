import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.F2.Prove.Kept

/-! ## The code -/

def ctyCode : Program := ⸨prog|
kr_ctty_get:
  movl 24(%r15,%rdi,4), %eax
  retq⸩

def cvalCode : Program := ⸨prog|
kr_ctval_get:
  movl 28(%r15,%rdi,4), %eax
  retq⸩

/-! ## The view's read -/

/-- Unit `k + 6` of the arena: the constant-type memo's slot
(`0` = miss). -/
def ctyRead (us : List (BitVec 32)) (k : Nat) : Nat := (us.getD (k + 6) 0#32).toNat

/-- Unit `k + 7` of the arena: the constant-value memo's slot
(`0` = miss). -/
def cvalRead (us : List (BitVec 32)) (k : Nat) : Nat := (us.getD (k + 7) 0#32).toNat

/-- The ghost values of a call: the arena units and the key handle. -/
structure HArgs where
  us : List (BitVec 32)
  k : Nat

/-- A unit as the 32-bit load reads it (zero-extended). -/
theorem unit_eq (u : BitVec 32) : (BitVec.setWidth 64 u).toNat = u.toNat := by
  simp [BitVec.toNat_setWidth]
  omega

variable [XHost]

def halfGetC (hi : Bool) : Contract HArgs where
  pre x t := t.regs.r15.toBitVec ↦₃₂* x.us
  args x t := t.regs.rdi.toBitVec.toNat = x.k ∧ x.k + 7 < x.us.length ∧ x.us.length ≤ 2 ^ 32
  post x t _ := t.regs.r15.toBitVec ↦₃₂* x.us
  res x _ s := s.regs.rax.toBitVec.toNat = if hi then cvalRead x.us x.k else ctyRead x.us x.k
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.us.length)

theorem halfGetC_pre (hi : Bool) (x : HArgs) (t : MachineData) :
    (halfGetC hi).pre x t.noMem = (t.regs.r15.toBitVec ↦₃₂* x.us) := rfl

inductive Cut | entry

def cuts (hi : Bool) (lab : String) (x : HArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => lab
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (halfGetC hi).args x s ∧ (halfGetC hi).acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((halfGetC hi).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return of a probe: what the contract's outcome asks. -/
theorem get_ret {hi : Bool} {x : HArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = if hi then cvalRead x.us x.k else ctyRead x.us x.k)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((t.regs.r15.toBitVec ↦₃₂* x.us) ∗ R)) :
    (halfGetC hi).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [halfGetC, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r_cty {k : Nat} (hk : XInfixAt ctyCode k) (x : HArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts false "kr_ctty_get" x R ra t).Region ((halfGetC false).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hk3, hlen⟩, hB, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [halfGetC] at hB
  rw [halfGetC_pre, ← h15]
  have hB' : RdOK s.regs.r15.toBitVec (4 * x.us.length) := hB
  have hj : s.regs.rdi.toBitVec.toNat + 6 < x.us.length := by omega
  xrun hk
  xend
  refine get_ret ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
  · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
  · simp only [Bool.false_eq_true, ↓reduceIte, ctyRead]
    rw [unit_eq, hdi]
  · rw [hsp, h15] at hm
    simp only [memRegion_zero, SepProp.emp_sepConj]
    xsep hm

theorem r_cval {k : Nat} (hk : XInfixAt cvalCode k) (x : HArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts true "kr_ctval_get" x R ra t).Region ((halfGetC true).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hk3, hlen⟩, hB, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [halfGetC] at hB
  rw [halfGetC_pre, ← h15]
  have hB' : RdOK s.regs.r15.toBitVec (4 * x.us.length) := hB
  have hj : s.regs.rdi.toBitVec.toNat + 7 < x.us.length := by omega
  xrun hk
  xend
  refine get_ret ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
  · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
  · simp only [↓reduceIte, cvalRead]
    rw [unit_eq, hdi]
  · rw [hsp, h15] at hm
    simp only [memRegion_zero, SepProp.emp_sepConj]
    xsep hm

theorem ctyGet_meets_code {k : Nat} (hk : XInfixAt ctyCode k) :
    (halfGetC false).Meets 0 (Kraken.Labels.label! "kr_ctty_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts false "kr_ctty_get" x R ra t).runs_label (fun | .entry => r_cty hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

theorem cvalGet_meets_code {k : Nat} (hk : XInfixAt cvalCode k) :
    (halfGetC true).Meets 0 (Kraken.Labels.label! "kr_ctval_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts true "kr_ctval_get" x R ra t).runs_label (fun | .entry => r_cval hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

omit [XHost] in
theorem ctyCode_eq_text : ctyCode = ConLecheX86.Text.F2.fn.kr_ctty_get := by rfl

omit [XHost] in
theorem cvalCode_eq_text : cvalCode = ConLecheX86.Text.F2.fn.kr_ctval_get := by rfl

theorem kr_ctty_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_get k) :
    (halfGetC false).Meets 0 (Kraken.Labels.label! "kr_ctty_get") :=
  ctyGet_meets_code (ctyCode_eq_text ▸ hk)

theorem kr_ctval_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_get k) :
    (halfGetC true).Meets 0 (Kraken.Labels.label! "kr_ctval_get") :=
  cvalGet_meets_code (cvalCode_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Kept
