import ConLecheX86.F2.Prove.F7.V13.CodeText
import X86WP.Core

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F7.DefeqTie

open ConLecheX86.F2.Prove.F7

variable [XHost] {k : Nat}

theorem at_defeq (hk : XInfixAt ConLecheX86.Text.Version29.fn.defeq k) : XInfixAt V13.Defeq.code k := by
  rw [V13.defeq_text] at hk
  exact hk.append_left.append_left.append_left.append_left.append_left.append_left

theorem at_defeqE (hk : XInfixAt ConLecheX86.Text.Version29.fn.defeq k) : ∃ k', XInfixAt V13.DefeqE.code k' := by
  rw [V13.defeq_text] at hk
  exact ⟨_, hk.append_left.append_left.append_left.append_left.append_left.append_right⟩

theorem at_defeqBody (hk : XInfixAt ConLecheX86.Text.Version29.fn.defeq k) : ∃ k', XInfixAt V13.DefeqBody.code k' := by
  rw [V13.defeq_text] at hk
  exact ⟨_, hk.append_left.append_left.append_left.append_left.append_right⟩

theorem at_defeqLazy (hk : XInfixAt ConLecheX86.Text.Version29.fn.defeq k) : ∃ k', XInfixAt V13.DefeqLazy.code k' := by
  rw [V13.defeq_text] at hk
  exact ⟨_, hk.append_left.append_left.append_left.append_right⟩

theorem at_ctorTarget (hk : XInfixAt ConLecheX86.Text.Version29.fn.defeq k) : ∃ k', XInfixAt V13.CtorTarget.code k' := by
  rw [V13.defeq_text] at hk
  exact ⟨_, hk.append_left.append_left.append_right⟩

theorem at_ctorAgainst (hk : XInfixAt ConLecheX86.Text.Version29.fn.defeq k) : ∃ k', XInfixAt V13.CtorAgainst.code k' := by
  rw [V13.defeq_text] at hk
  exact ⟨_, hk.append_left.append_right⟩

theorem at_ctorTargetFv (hk : XInfixAt ConLecheX86.Text.Version29.fn.defeq k) : ∃ k', XInfixAt V13.CtorTargetFv.code k' := by
  rw [V13.defeq_text] at hk
  exact ⟨_, hk.append_right⟩

theorem at_quick (hk : XInfixAt ConLecheX86.Text.Version29.fn.quick_defeq k) : XInfixAt V13.QuickDefeq.code k := by
  rw [V13.quick_defeq_text] at hk
  exact hk.append_left

theorem at_quickNe (hk : XInfixAt ConLecheX86.Text.Version29.fn.quick_defeq k) :
    ∃ k', XInfixAt V13.QuickDefeqNe.code k' := by
  rw [V13.quick_defeq_text] at hk
  exact ⟨_, hk.append_right⟩

end ConLecheX86.F2.Prove.F7.DefeqTie
