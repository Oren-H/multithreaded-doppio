import ConLecheX86.Prove.F0.Exits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Exit

variable [XHost]

/-- The three give-ups of the checker. -/
def GiveUp (a : Int64) : Prop :=
  a = Kraken.Labels.label! "cl_decline" ∨ a = Kraken.Labels.label! "cl_reject" ∨
    a = Kraken.Labels.label! "cl_exhausted"

/-- **The give-up form** of every contract's `ends`: a give-up target, `r14` and `r15` as at the call `t`, DF clear,
`Kept t`. -/
def GiveUpAt (t : MachineData) (a : Int64) (s : MachineData) : Prop :=
  GiveUp a ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

theorem GiveUp.reject : GiveUp (Kraken.Labels.label! "cl_reject") := Or.inr (Or.inl rfl)
theorem GiveUp.decline : GiveUp (Kraken.Labels.label! "cl_decline") := Or.inl rfl
theorem GiveUp.exhausted : GiveUp (Kraken.Labels.label! "cl_exhausted") := Or.inr (Or.inr rfl)

omit [XHost] in
theorem kept_trans {a c : MachineData} (h1 h2 : Kept a c) (b : MachineData := a) : Kept a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- **A callee's give-up is the caller's**: the callee was entered at `t'` with the caller's `r14`, `r15` and
`Kept t t'`. -/
theorem GiveUpAt.trans {t t' s : MachineData} {a : Int64} (h : GiveUpAt t' a s)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') : GiveUpAt t a s :=
  ⟨h.1, h.2.1.trans h14, h.2.2.1.trans h15, h.2.2.2.1, kept_trans hk h.2.2.2.2⟩

end ConLecheX86.Prove.Exit
