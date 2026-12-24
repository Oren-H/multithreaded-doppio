import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.Cap16.Zero74
open_if_ns ConLecheX86.Prove.Cap16

variable [XHost]

/-- **The zero path's contract**: `edi = 0` (as `movl` leaves it, the whole register is 0), and the function
returns at once with nothing changed. -/
def zeroC : Contract Unit where
  pre _ _ := emp
  args _ t := t.regs.rdi.toBitVec.toNat = 0
  post _ _ _ := emp

/-- The one cut of the zero path: the entry. -/
def cuts (lab : String) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := lab
  pre _ := fun s => s = t ∧ t.df = false ∧ t.regs.rdi.toBitVec.toNat = 0 ∧ RdOK t.regs.rsp.toBitVec 8
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (emp ∗ R))
  meas _ := fun _ => 0

omit [XHost] in
/-- The fall-through of `je` is impossible when `edi = 0`. -/
theorem zero_ne {rdi : BitVec 64} (hdi : rdi.toNat = 0)
    (hz : (BitVec.setWidth 32 rdi == 0#32) = false) : False := by
  have h0 : rdi = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hdi)
  subst h0
  exact absurd hz (by decide)

omit [XHost] in
theorem zero_ne' {rdi : BitVec 64} (hdi : rdi.toNat = 0) (hz : ¬ BitVec.setWidth 32 rdi = 0#32) : False := by
  have h0 : rdi = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hdi)
  subst h0
  exact hz (by decide)

/-- **The return of the zero path**: the contract's outcome from the entry's memory. -/
theorem z_ret {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (emp ∗ R)) :
    zeroC.Outcome 0 () R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm

/-! ## The three regions: `testl`, `je` taken, `retq` -/

set_option maxHeartbeats 4000000 in
theorem r_list0 {k : Nat} (hk : XInfixAt Code.code_cap_promote_list k) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts "cap_promote_list" R ra t).Region (zeroC.Outcome 0 () R ra t) () := by
  xenter hk
  obtain ⟨hst, hdf, hdi, hrok⟩ := hpre
  subst hst
  xrun hk
  all_goals try (exfalso; first | exact zero_ne hdi (by assumption) | exact zero_ne' hdi (by assumption))
  xend
  refine z_ret ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first | rfl | exact hdf | exact hrok | (simpa using hrok) | (xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | xsep hm

set_option maxHeartbeats 4000000 in
theorem r_proj0 {k : Nat} (hk : XInfixAt Code.code_cap_promote_proj k) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts "cap_promote_proj" R ra t).Region (zeroC.Outcome 0 () R ra t) () := by
  xenter hk
  obtain ⟨hst, hdf, hdi, hrok⟩ := hpre
  subst hst
  xrun hk
  all_goals try (exfalso; first | exact zero_ne hdi (by assumption) | exact zero_ne' hdi (by assumption))
  xend
  refine z_ret ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first | rfl | exact hdf | exact hrok | (simpa using hrok) | (xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | xsep hm

set_option maxHeartbeats 4000000 in
theorem r_rules0 {k : Nat} (hk : XInfixAt Code.code_cap_promote_rules k) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts "cap_promote_rules" R ra t).Region (zeroC.Outcome 0 () R ra t) () := by
  xenter hk
  obtain ⟨hst, hdf, hdi, hrok⟩ := hpre
  subst hst
  xrun hk
  all_goals try (exfalso; first | exact zero_ne hdi (by assumption) | exact zero_ne' hdi (by assumption))
  xend
  refine z_ret ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first | rfl | exact hdf | exact hrok | (simpa using hrok) | (xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | xsep hm

/-! ## The three contracts -/

theorem list0_meets {k : Nat} (hk : XInfixAt Code.code_cap_promote_list k) :
    zeroC.Meets 0 (Kraken.Labels.label! "cap_promote_list") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts "cap_promote_list" R ra t).runs_label (fun _ => r_list0 hk R ra t) () rfl
    ⟨rfl, hdf, hargs, hstk.ret (by decide)⟩ hmem

theorem proj0_meets {k : Nat} (hk : XInfixAt Code.code_cap_promote_proj k) :
    zeroC.Meets 0 (Kraken.Labels.label! "cap_promote_proj") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts "cap_promote_proj" R ra t).runs_label (fun _ => r_proj0 hk R ra t) () rfl
    ⟨rfl, hdf, hargs, hstk.ret (by decide)⟩ hmem

theorem rules0_meets {k : Nat} (hk : XInfixAt Code.code_cap_promote_rules k) :
    zeroC.Meets 0 (Kraken.Labels.label! "cap_promote_rules") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts "cap_promote_rules" R ra t).runs_label (fun _ => r_rules0 hk R ra t) () rfl
    ⟨rfl, hdf, hargs, hstk.ret (by decide)⟩ hmem

structure Callees0 (V : Tables2) : Prop where
  list0 : zeroC.Meets 0 (Kraken.Labels.label! "cap_promote_list")
  proj0 : zeroC.Meets 0 (Kraken.Labels.label! "cap_promote_proj")
  rules0 : zeroC.Meets 0 (Kraken.Labels.label! "cap_promote_rules")

theorem callees0 (V : Tables2) {k1 k2 k3 : Nat} (h1 : XInfixAt Code.code_cap_promote_list k1)
    (h2 : XInfixAt Code.code_cap_promote_proj k2) (h3 : XInfixAt Code.code_cap_promote_rules k3) :
    Callees0 V :=
  ⟨list0_meets h1, proj0_meets h2, rules0_meets h3⟩

end ConLecheX86.F2.Prove.Cap16.Zero74
