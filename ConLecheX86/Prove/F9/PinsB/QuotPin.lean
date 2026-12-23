import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F9.PinsB.QuotHit
import ConLecheX86.Prove.F9.PinsB.Forms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB.QuotHit (QA hitSig hitC h0 h1 h2 h3 l0 l1 l2 p0 p1)
open ConLecheX86.Model.Builtin (recBase)

namespace ConLecheX86.Prove.F9.PinsB.QuotPin

variable [XHost]

/-! ## Two transfers for the form `pC` -/

/-! ## `quot_lifted` -/

def codeL : Program := l0 ++ l1 ++ l2

theorem codeL_infix {k : Nat} (hk : XInfixAt QuotHit.code k) : ∃ k', XInfixAt codeL k' := by
  unfold QuotHit.code at hk
  have h := hk.append_left.append_left
  rw [show h0 ++ h1 ++ h2 ++ h3 ++ l0 ++ l1 ++ l2 = (h0 ++ h1 ++ h2 ++ h3) ++ codeL by simp [codeL]] at h
  exact ⟨_, h.append_right⟩

inductive Cut | entry

end ConLecheX86.Prove.F9.PinsB.QuotPin
