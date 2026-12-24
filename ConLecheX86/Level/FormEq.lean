module

public import ConLecheX86.Level.Form
public import ConLecheX86.Level.Flat
public import ConLecheX86.Level.NfVal

public section

namespace ConLecheX86.Level

open ConLeche (Level)

/-- **An answer is con-leche's order, both ways.** -/
theorem form_eq {l r : Level} (h : form l r ≠ 0) :
    form l r = 4 + (ConLeche.Level.leq l r).toNat + 2 * (ConLeche.Level.leq r l).toNat := by
  unfold form at h ⊢
  split
  · next h0 => rw [ite_eq_left h0] at h; exact Nf.nfCode_eq h
  · next h0 => exact Flat.flatCode_eq h0

/-- con-leche's order does not see `simplify`. -/
theorem leq_simplify (l r : Level) : ConLeche.Level.leq (simplify l) (simplify r) = ConLeche.Level.leq l r := by
  rw [Bool.eq_iff_iff, ConLeche.Level.leq_iff, ConLeche.Level.leq_iff]
  simp only [eval_simplify]

theorem form_leq {l r : Level} (h : form (simplify l) (simplify r) ≠ 0) :
    (form (simplify l) (simplify r) % 2 == 1) = ConLeche.Level.leq l r := by
  rw [form_eq h, leq_simplify, leq_simplify]
  cases ConLeche.Level.leq l r <;> cases ConLeche.Level.leq r l <;> rfl

theorem form_isEquiv {l r : Level} (h : form (simplify l) (simplify r) ≠ 0) :
    (form (simplify l) (simplify r) == 7) = ConLeche.Level.isEquiv l r := by
  rw [form_eq h, leq_simplify, leq_simplify, Flat.isEquiv_eq_leq]
  cases ConLeche.Level.leq l r <;> cases ConLeche.Level.leq r l <;> rfl

end ConLecheX86.Level
