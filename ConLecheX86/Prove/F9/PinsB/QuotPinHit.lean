import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinsB.QuotPin

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB.QuotHit (QA h0 h1 h2 h3 l0 l1 l2 p0 p1)
open ConLecheX86.Model.Builtin (recBase)

namespace ConLecheX86.Prove.F9.PinsB.QuotPin

variable [XHost]

/-! ## The model -/

omit [XHost] in
/-- `quot_lifted` said `true`: so does `quot_pin_hit` (the lifted pin is the one that hit). -/
theorem pinHit_true {st : Store} {k : QuotKind} {cv : CValH} (h : quotLiftedH st k cv = some true) :
    quotPinHitH st k cv = some true := by
  unfold quotPinHitH
  rw [h]
  show quotPinHitAtH st (quotPinOf true k) cv = some true
  cases k <;> simp only [quotLiftedH] at h <;> first | exact h | exact absurd h (by simp)

omit [XHost] in
/-- `quot_lifted` said `false`: `quot_pin_hit` is the hit test against `quotPin k`. -/
theorem pinHit_false {st : Store} {k : QuotKind} {cv : CValH} (h : quotLiftedH st k cv = some false) :
    quotPinHitH st k cv = quotPinHitAtH st (quotPin k) cv := by
  unfold quotPinHitH
  rw [h]
  rfl

omit [XHost] in
/-- The pinned record of `quotPin k` is at `S + 10112 + 128 k.slot`. -/
theorem rec_off (k : QuotKind) : 8192 + 4 * recBase (11 + k.slot) = 10112 + 128 * k.slot := by
  rw [recBase_eq]; lia

/-! ## The stack frame: four pushes, a pad of 8 bytes, a call's return cell -/

omit [XHost] in
/-- Six 8-byte cells below `r` as one 48-byte region (as `OfReduceAx.region48`). -/
theorem region48 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 48) 48 = memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        memRegion (r - 8#64) 8)))) := by
  rw [show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 =
      r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e6, e5, e4, e3, e2, e1]

omit [XHost] in
/-- The frame of four pushes, the pad and a return cell, given back to the stack area. -/
theorem frame_close48 (lo r : BitVec 64) (h : lo.toNat + 48 ≤ r.toNat) (v1 v2 v3 v4 : BitVec 64) :
    ((r - 32#64) ↦₆₄ v4) ∗ ((r - 24#64) ↦₆₄ v3) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v1) ∗
      memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion lo ((r - 48#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 48 h, region48]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  xent

/-! ## `quot_pin_hit` -/

def codeP : Program := p0 ++ p1

theorem codeP_infix {k : Nat} (hk : XInfixAt QuotHit.code k) : ∃ k', XInfixAt codeP k' := by
  unfold QuotHit.code at hk
  rw [show h0 ++ h1 ++ h2 ++ h3 ++ l0 ++ l1 ++ l2 ++ p0 ++ p1 =
    (h0 ++ h1 ++ h2 ++ h3 ++ l0 ++ l1 ++ l2) ++ codeP by simp [codeP]] at hk
  exact ⟨_, hk.append_right⟩

inductive CutP | entry

end ConLecheX86.Prove.F9.PinsB.QuotPin
