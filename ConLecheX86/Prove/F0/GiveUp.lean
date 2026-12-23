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

/-- **From a give-up, the exits run** (`ExitPost` with `rax` one of 1, 2, 3): the saved words at `S = r14`, the
return cell holding `ra` and any frame `F` in memory, the access facts of the 56 bytes at `S` and of the cell. -/
theorem GiveUpAt.runs {kr kd ke : Nat}
    (hkr : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_reject kr)
    (hkd : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_decline kd)
    (hke : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_exhausted ke)
    {t s : MachineData} {a : Int64} {S : BitVec 64} {w : Saved} {ra : BitVec 64} {F : SepProp}
    (h : GiveUpAt t a s) (hS : t.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8)
    (hm : s.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F) :
    Runs a s (fun st => ∃ v : BitVec 64, (v = 1#64 ∨ v = 2#64 ∨ v = 3#64) ∧ ExitPost v S w ra F s st) := by
  obtain ⟨hg, h14, -, -, -⟩ := h
  have h14' : s.regs.r14.toBitVec = S := by rw [h14]; exact hS
  rcases hg with rfl | rfl | rfl
  · exact (decline_runs hkd h14' hrS hrR hm).mono fun st hp => ⟨2#64, Or.inr (Or.inl rfl), hp⟩
  · exact (reject_runs hkr h14' hrS hrR hm).mono fun st hp => ⟨1#64, Or.inl rfl, hp⟩
  · exact (exhausted_runs hke h14' hrS hrR hm).mono fun st hp => ⟨3#64, Or.inr (Or.inr rfl), hp⟩

end ConLecheX86.Prove.Exit
