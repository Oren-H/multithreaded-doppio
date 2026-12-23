import ConLecheX86.Prove.F11.G0.FvarGoCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0.FvarRangeCode ConLecheX86.Prove.F11.G0.Fvar

variable [XHost]

omit [XHost] in
theorem proj_of {v : NodeE} (ht : tagOf (.e v) = 11) : ∃ sn i e, v = .proj sn i e := by
  cases v <;> simp [tagOf] at ht ⊢

omit [XHost] in
/-- `cmpq %r12, %rax; cmova %rax, %r12`: the larger of the two. -/
theorem cmova_max (a b : BitVec 64) : (if a.ult b = true then b else a).toNat = max a.toNat b.toNat := by
  have e : a.ult b = decide (a.toNat < b.toNat) := rfl
  rw [e]
  by_cases h : a.toNat < b.toNat
  · rw [if_pos (decide_eq_true h)]; omega
  · rw [if_neg (by simpa using h)]; omega

/-- `fxr h`: `xnormt`, then `h` syntactically, or `rfl`. -/
macro "fxr " h:term : tactic => `(tactic| (xnormt; first | fexact $h | rfl))

end ConLecheX86.Prove.F11.G0.FvarGo
