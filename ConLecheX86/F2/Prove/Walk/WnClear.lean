import ConLecheX86.F2.Prove.Walk.WnMemo
import ConLecheX86.F2.Prove.Walk.WnCode
import ConLecheX86.Prove.Cap16.ZeroSide.Defs
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16.ZeroSide (zwC ZwArgs)

namespace ConLecheX86.F2.Prove.Walk.Wn

variable [XHost]

omit [XHost] in
theorem split16 (r : BitVec 64) : memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have h := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  exact h

/-- The one cut: the entry. -/
def ccuts (x : NumSt) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "inst_rev_n_clear"
  pre _ s := s = t
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec x ∗ R))
  meas _ _ := 0

set_option maxHeartbeats 4000000 in
theorem r_clear {k : Nat} (hk : XInfixAt WnCode.code_inst_rev_n_clear k) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words"))
    (x : NumSt) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : emptyC.args x t.noMem) (hacc : emptyC.acc x t.noMem)
    (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 16 t) (i : Unit) :
    (ccuts x R ra t).Region (emptyC.Outcome 16 x R ra t) i := by
  xenter hk
  subst hpre
  obtain ⟨hlen, hg1, hg2⟩ := id hargs
  obtain ⟨hwS, hwT⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  simp only [MachineData.noMem] at hg1 hg2 hwS hwT
  simp only [NumCells]
  rw [split16]
  xrun hk
  xcallHe hz with (⟨s.regs.r14.toBitVec + oWn, x.wn⟩ : ZwArgs) (frame := Fw)
  case Fw =>
    exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.num) ∗
      ((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW x.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
      ConLecheX86.Hand.Kept.WkTab.WkCells s.regs.r14.toBitVec x.wk ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R
  case hd => decide
  case hmem =>
    simp only [zwC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj]
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    generalize s.regs.rsp.toBitVec - 16#64 = r16, s.regs.rsp.toBitVec - 8#64 = r8
    exact Entails.of_eq (by ac_rfl)
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨hg1, ⟨32768, by decide, by rw [hlen]; rfl⟩, ?_, rfl, ?_⟩
    · show (s.regs.r14.toBitVec + oWn).toNat + 8 * x.wn.length ≤ 2 ^ 64
      rw [hlen]; exact hg2
    · show (2097152#64).toNat = 8 * x.wn.length
      rw [hlen]; rfl
  case hacc =>
    show WrOK (s.regs.r14.toBitVec + oWn) (8 * x.wn.length)
    rw [hlen]; exact hwT
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    obtain ⟨-, -, -, -, hdx', h8', h9', h10', h11'⟩ := hres
    simp only [zwC, memRegion_zero, emp_sepConj]
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, Kept.intro, trivial⟩
    refine sysv_ret_mem (by decide) (Satisfies.mono ?_ hm)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 16#64 from rfl, split16]
    simp only [emptyC, NumCells, numW_zero, numW_one]
    have h1 : s'.regs.rdx = s.regs.rdx := hdx'
    have h2 : s'.regs.r8 = s.regs.r8 := h8'
    have h3 : s'.regs.r9 = s.regs.r9 := h9'
    have h4 : s'.regs.r10 = s.regs.rdi := h10'
    have h5 : s'.regs.r11 = s.regs.rsi := h11'
    rw [pure_sepConj_of_true ⟨h4, h5, h1, h2, h3⟩, ← hlen]
    show _ ⊢ _ ∗ (_ ∗ ((((s.regs.r14.toBitVec + 3640#64) ↦₃₂ 65536#32) ∗ (((s.regs.r14.toBitVec + 3644#64) ↦₃₂ 0#32) ∗ _)) ∗ R))
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (pointsTo64_memRegion s.regs.rsp.toBitVec ra.toBitVec))
    generalize s.regs.rsp.toBitVec - 16#64 = r16, s.regs.rsp.toBitVec - 8#64 = r8
    ac_rfl

/-- **`inst_rev_n_clear` meets its contract**, when `cap_zero_words` meets its own. -/
theorem clear_meets {k : Nat} (hk : XInfixAt WnCode.code_inst_rev_n_clear k) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words")) :
    emptyC.Meets 16 (Kraken.Labels.label! "inst_rev_n_clear") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ccuts x R ra t).runs_label (fun i => r_clear hk hz x R ra t hargs hacc hdf hal hstk i) () rfl rfl hmem

end ConLecheX86.F2.Prove.Walk.Wn
