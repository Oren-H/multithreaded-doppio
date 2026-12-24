import ConLecheX86.Prove.F1.PsNatVal

open ConLeche.Json (isDigit digitsValue)

namespace ConLecheX86.F2.Prove.F1.FarDigits

/-- The value of a digit run, from `a`. -/
def valFrom (ds : List UInt8) (a : Nat) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - 0x30)) a

/-- A digit run as JSON writes a number. -/
structure Canon (ds : List UInt8) : Prop where
  digs : ∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57
  ne : ds ≠ []
  lead : ∀ d r, ds = d :: r → r ≠ [] → 49 ≤ d.toNat

theorem valFrom_lt : ∀ (ds : List UInt8) (a : Nat), (∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57) → valFrom ds a < (a + 1) * 10 ^ ds.length
  | [], a, _ => by simp [valFrom]
  | d :: ds, a, h => by
    have hd := h d List.mem_cons_self
    have := valFrom_lt ds (10 * a + (d.toNat - 48)) (fun e he => h e (List.mem_cons_of_mem _ he))
    show valFrom ds (10 * a + (d.toNat - 0x30)) < _
    refine Nat.lt_of_lt_of_le this ?_
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (10 ^ ds.length) 10, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

theorem valFrom_ge : ∀ (ds : List UInt8) (a : Nat), a * 10 ^ ds.length ≤ valFrom ds a
  | [], a => by simp [valFrom]
  | d :: ds, a => by
    refine Nat.le_trans ?_ (valFrom_ge ds (10 * a + (d.toNat - 0x30)))
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (10 ^ ds.length) 10, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Runs of one length: the start and the bytes are read off the value. -/
theorem valFrom_inj : ∀ (ds es : List UInt8) (a b : Nat), ds.length = es.length → (∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57) → (∀ d ∈ es, 48 ≤ d.toNat ∧ d.toNat ≤ 57) →
    valFrom ds a = valFrom es b → a = b ∧ ds = es
  | [], [], a, b, _, _, _, h => ⟨h, rfl⟩
  | [], _ :: _, _, _, hl, _, _, _ => absurd hl (by simp)
  | _ :: _, [], _, _, hl, _, _, _ => absurd hl (by simp)
  | d :: ds, e :: es, a, b, hl, hd, he, h => by
    have h1 := hd d List.mem_cons_self
    have h2 := he e List.mem_cons_self
    obtain ⟨h3, h4⟩ := valFrom_inj ds es _ _ (by simpa using hl) (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (fun x hx => he x (List.mem_cons_of_mem _ hx))
      (show valFrom ds (10 * a + (d.toNat - 0x30)) = valFrom es (10 * b + (e.toNat - 0x30)) from h)
    have h5 : d.toNat = e.toNat := by omega
    exact ⟨by omega, by rw [h4, UInt8.toNat_inj.mp h5]⟩

/-- A canonical run of two digits or more is at least a power of ten; so its value says its length. -/
theorem canon_ge {ds : List UInt8} (h : Canon ds) (h2 : 2 ≤ ds.length) : 10 ^ (ds.length - 1) ≤ valFrom ds 0 := by
  cases ds with
  | nil => exact absurd rfl h.ne
  | cons d r =>
    have hr : r ≠ [] := by rintro rfl; simp at h2
    have hl := h.lead d r rfl hr
    show 10 ^ (r.length + 1 - 1) ≤ valFrom r (10 * 0 + (d.toNat - 0x30))
    refine Nat.le_trans ?_ (valFrom_ge r _)
    rw [Nat.add_sub_cancel]
    exact Nat.le_mul_of_pos_left _ (by omega)

/-- **The same value, the same bytes.** -/
theorem canon_inj {ds es : List UInt8} (hd : Canon ds) (he : Canon es) (h : valFrom ds 0 = valFrom es 0) : ds = es := by
  have key : ∀ {ds es : List UInt8}, Canon ds → Canon es → valFrom ds 0 = valFrom es 0 → ¬ ds.length < es.length := by
    intro ds es hd he h hl
    have h0 : 1 ≤ ds.length := List.length_pos_iff.mpr hd.ne
    have h1 := canon_ge he (by omega)
    have h2 := valFrom_lt ds 0 hd.digs
    rw [Nat.zero_add, Nat.one_mul, h] at h2
    exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide) (by omega)))
  have hl : ds.length = es.length := by have := key hd he h; have := key he hd h.symm; omega
  exact (valFrom_inj ds es 0 0 hl hd.digs he.digs h).2

end ConLecheX86.F2.Prove.F1.FarDigits
