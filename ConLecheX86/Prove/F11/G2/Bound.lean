import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86Text.F11G2_1
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.Bound

open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

def b0 : Program := ⸨prog|
ib_check_bound:
  pushq %rbx
  movq %rdi, %rbx
  xorl %esi, %esi
  callq ib_flags_at
  movq %rbx, %rdi
  popq %rbx
  testl $2, %edx
  je ib_check_bound__none
  xorl %esi, %esi
  jmp ib_check_ctors⸩

def b1 : Program := ⸨prog|
ib_check_bound__none:
  retq⸩

def code : Program := b0 ++ b1

/-! ## Small facts -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
local syntax "xdropB " term : tactic
macro_rules
  | `(tactic| xdropB $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-- The stack area at a frame of one pushed word (`[r - 8, r)`, `r` the entry's `rsp`). -/
theorem frame1 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 8) h]
  have e4 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e4]

theorem bit1_of_and {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 2#32 = 0#32)) : w.getLsbD 1 = false := by
  have := congrArg (fun v => v.getLsbD 1) h
  simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] using this

theorem bit1_of_and_ne {w : BitVec 64} (h : ¬(BitVec.setWidth 32 w &&& 2#32 = 0#32)) : w.getLsbD 1 = true := by
  cases hb : w.getLsbD 1
  · exfalso; apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
    rcases i with _ | _ | i
    · simp
    · simp_all
    · simp [Nat.testBit, Nat.shiftRight_succ]
      intros
      rw [Nat.shiftRight_eq_div_pow]
      have hq := Nat.div_le_self 2 (2 ^ i)
      generalize 2 / 2 ^ i = q at hq ⊢
      omega
  · rfl

section Proof

variable [XHost] (T : TierI)

inductive Cut | entry

end Proof

end ConLecheX86.Prove.F11.G2.Bound
