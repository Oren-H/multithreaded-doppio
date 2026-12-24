import ConLecheX86.Prove.F9.PinsC.PinsV
import ConLecheX86.Prove.F9.PinsC.SubstMemo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F9.ArmsBase
import X86WP.Mech.CallRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Model.Arms ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.Walk (MemoOK StampsLe clearStamps aWords)

namespace ConLecheX86.Prove.F9.PinsC.DivModPinVar

open ConLecheX86.Prove.F9.PinsC

/-! ## `pn_variant`'s answer is the parsed record -/

/-! ## The op block of a parsed record -/

abbrev blkW (k f : Nat) : Nat := 256 * k + 16 + 16 * f

/-! ## Store steps in a row -/

theorem cacheWordsQ_lt {v : Node} {w : Nat} (hw : w ∈ cacheWordsQ v) : w < v.words := by
  have h3 : ∀ x : NodeE, 3 ≤ (Node.e x).words := by
    intro x; cases x <;> simp only [Node.words] <;> (try split) <;> omega
  rcases v with x | l | us | nn | str | b
  · cases x with
    | const c us =>
      simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp [Node.words]
    | _ =>
      simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; exact Nat.lt_of_lt_of_le (by decide) (h3 _)
  · simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; simp [Node.words]
  · simp [cacheWordsQ] at hw
  · simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; cases nn <;> simp [Node.words]
  · simp [cacheWordsQ] at hw
  · simp [cacheWordsQ] at hw

/-! ## The walk begin (`addl $1, 532(%r14)`; `walk_wrap` on the carry) -/

/-! ## The machine's subst loop: a chain of `scaM` calls -/

/-! ## The call of `pn_variant` through `PinsVI.pv` -/

section Call

variable [XHost] (A : ArmsI)

end Call

end ConLecheX86.Prove.F9.PinsC.DivModPinVar
