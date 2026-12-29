import X86Arm.MulDiv

/-!
# Every operation that `trOp` translates is simulated
-/

namespace X86Arm

open Kraken (Labels label!)
open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand Operation Effects undefined ShiftCountExpr)

attribute [local instance] addr64

variable {A : String → Int64} {lab : String → Bool} {Rd Wr : Nat → Prop}

theorem keep_some {f live : Live} {c : Option (List M)} {k} (h : trOp.keep f live c = some k) :
    live.sub f = true ∧ c = some k := by
  unfold trOp.keep at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

set_option maxHeartbeats 1000000 in
/-- **The translation of one operation is right**: from related states, if the x86-64 operation runs, then its AArch64
instructions run without a fault, and their end is related to a state from which x86-64 goes on. -/
theorem trOp_sim {w : Width} (op : XOp w) {f live : Live} {c} (h : trOp lab f live op = some c) {s : XData} {a : AState}
    (hr : Rel f s a) (hx : XRuns A lab Rd Wr op s) : Sim A lab Rd Wr live op c s a := by
  unfold trOp at h
  split at h
  · obtain ⟨hl, h⟩ := keep_some h; exact movReg_sim hl h hr hx
  · obtain ⟨hl, h⟩ := keep_some h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c1, x1⟩, h1, ⟨e, b, o⟩, h2, h⟩ := h
    split at h
    · cases h
    · cases h; exact movMem_sim hl h1 h2 hr hx
  · obtain ⟨hl, h⟩ := keep_some h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨l, h1, h⟩ := h
    split at h
    · cases h
    rename_i hw
    have hw : isWide w = true := by simpa using hw
    split at h
    · cases h; exact movzx_sim hl hw rfl h1 hr hx
    · cases h; exact movzx_sim hl hw rfl h1 hr hx
    · cases h
  · obtain ⟨hl, h⟩ := keep_some h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨l, h1, h⟩ := h
    split at h
    · cases h; exact movsx_sim hl h1 hr hx
    · cases h
  · obtain ⟨hl, h⟩ := keep_some h
    split at h
    · exact lea64_sim hl h hr
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨k, h1, rfl⟩ := h
      exact lea32_sim hl h1 hr
    · cases h
  · obtain ⟨hl, h⟩ := keep_some h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c1, x1⟩, h1, h⟩ := h
    split at h
    · split at h
      · cases h
      · cases h; exact push_sim hl h1 ‹_› hr hx
    · cases h
  · obtain ⟨hl, h⟩ := keep_some h
    split at h
    · split at h
      · cases h
      · cases h; exact pop_sim hl ‹_› hr hx
    · cases h
  · obtain ⟨hl, h⟩ := keep_some h
    split at h
    · cases h; exact xchg_sim hl hr
    · cases h
  · obtain ⟨hl, h⟩ := keep_some h
    split at h
    · cases h; exact bswap_sim hl ‹_› hr
    · cases h
  · obtain ⟨hl, h⟩ := keep_some h
    exact not_sim hl h hr hx
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨u, cc⟩, h1, h⟩ := h
    split at h
    · rename_i h2
      simp only [Bool.and_eq_true] at h2
      split at h
      · cases h; exact setcc_sim h1 h2.1 h2.2 hr
      · cases h
    · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨u, cc⟩, h1, h⟩ := h
    split at h
    · rename_i h2
      simp only [Bool.and_eq_true] at h2
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨l, h3, h⟩ := h
      cases h; exact cmovcc_sim h1 h2.1.1 h2.1.2 h2.2 h3 hr hx
    · cases h
  · obtain ⟨hl, h⟩ := keep_some h
    cases h; exact nop_sim hl hr fun hL Rd Wr Ex post p next jmp h => h
  · obtain ⟨hl, h⟩ := keep_some h
    cases h; exact nop_sim hl hr fun hL Rd Wr Ex post p next jmp h => h
  · exact binary_sim .add h hr hx
  · exact binary_sim .sub h hr hx
  · exact binary_sim .and h hr hx
  · exact binary_sim .or h hr hx
  · exact binary_sim .xor h hr hx
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨l, h1, ⟨c1, x1⟩, h2, rfl⟩ := h
    exact cmp_sim h1 h2 hr hx
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨l, h1, ⟨c1, x1⟩, h2, rfl⟩ := h
    exact test_sim h1 h2 hr hx
  · split at h
    · cases h
    rename_i hg
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨l, h1, ⟨c1, x1⟩, h2, e, h4, rfl⟩ := h
    exact adc_sim hg.1.1 hg.1.2 hg.2 h1 h2 h4 hr hx
  · split at h
    · cases h
    rename_i hg
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨l, h1, ⟨c1, x1⟩, h2, e, h4, rfl⟩ := h
    exact sbb_sim hg.1 hg.2 h1 h2 h4 hr hx
  · split at h
    · split at h
      · rename_i hg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨rfl, hf⟩ := hg
        exact incC_sim hf h hr hx
      · cases h
    · rename_i hc
      split at h
      · cases h
      · rename_i hw; exact inc_sim (by simpa using hw) (by simpa using hc) h hr hx
  · split at h
    · split at h
      · rename_i hg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨rfl, hf⟩ := hg
        exact decC_sim hf h hr hx
      · cases h
    · rename_i hc
      split at h
      · cases h
      · rename_i hw; exact dec_sim (by simpa using hw) (by simpa using hc) h hr hx
  · split at h
    · cases h
    · rename_i hw; exact neg_sim (by simpa using hw) h hr hx
  · exact shift_sim .shl h hr hx
  · exact shift_sim .shr h hr hx
  · exact shift_sim .sar h hr hx
  · split at h
    · cases h
    rename_i hg
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨l, h1, ⟨c1, x1⟩, h2, h⟩ := h
    split at h
    · rename_i h0
      cases h; exact imul_sim h0 hg.1.1 hg.1.2 hg.2 h1 h2 hr hx
    · cases h
  · split at h
    · cases h
    rename_i hg
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hg
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨l, h1, rfl⟩ := h
      exact mul_sim hg.1 hg.2 h1 hr hx
    · cases h
  · split at h
    · exact div_sim ‹_› h hr hx
    · cases h
  · split at h
    · cases h
    rename_i hg
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨l, h1, rfl⟩ := h
    exact bsr_sim hg.1.1.1 hg.1.1.2 hg.1.2 hg.2 h1 hr hx
  · cases h

end X86Arm
