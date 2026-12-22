import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.G7eText
import ConLecheX86Text.F2
import X86WP.Core

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F7.DefeqTie

open ConLecheX86.F2.Prove.F7

theorem defeq_text : ConLecheX86.Text.Version9.fn.defeq = Defeq.code ++ DefeqE.code ++ DefeqBody.code ++
    DefeqLazy.code ++ DefeqCtorTarget.code ++ DefeqCtorAgainst.code :=
  Defeq.code_eq_text.symm

variable [XHost] {k : Nat}

theorem at_defeq (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) : XInfixAt Defeq.code k := by
  rw [defeq_text] at hk
  exact hk.append_left.append_left.append_left.append_left.append_left

theorem at_defeqE (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) : ∃ k', XInfixAt DefeqE.code k' := by
  rw [defeq_text] at hk
  exact ⟨_, hk.append_left.append_left.append_left.append_left.append_right⟩

theorem at_defeqBody (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) : ∃ k', XInfixAt DefeqBody.code k' := by
  rw [defeq_text] at hk
  exact ⟨_, hk.append_left.append_left.append_left.append_right⟩

theorem at_defeqLazy (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) : ∃ k', XInfixAt DefeqLazy.code k' := by
  rw [defeq_text] at hk
  exact ⟨_, hk.append_left.append_left.append_right⟩

theorem at_ctorTarget (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) :
    ∃ k', XInfixAt DefeqCtorTarget.code k' := by
  rw [defeq_text] at hk
  exact ⟨_, hk.append_left.append_right⟩

theorem at_ctorAgainst (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) :
    ∃ k', XInfixAt DefeqCtorAgainst.code k' := by
  rw [defeq_text] at hk
  exact ⟨_, hk.append_right⟩

end ConLecheX86.F2.Prove.F7.DefeqTie
