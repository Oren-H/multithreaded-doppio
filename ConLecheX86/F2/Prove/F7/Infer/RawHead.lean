import ConLecheX86.F2.Prove.F7.Infer.RawCuts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App

variable {fe : EnvV} {e hd nm us : Handle} {n : Nat} {σ : RState}

def recTy (fe : EnvV) (st : Store) (nm us : Handle) : Option Handle :=
  match fe.base.findH st nm, st.viewLs? us with
  | some c, some vs =>
    if vs.length ≠ 0 ∧ vs.length = c.cv.lps.length ∧ st.hasLP c.cv.type = true ∧ st.lbr c.cv.type = 0 ∧ ownLevels st vs c.cv.lps = false then some c.cv.type else none
  | _, _ => none

/-- The model's answer at a constant, as one condition. -/
theorem rawHead_run (hv : σ.store.viewE? hd = some (.const nm us)) {o : Option Handle} (hk : keptTypeH false hd σ = .ok (o, σ)) :
    rawHeadH constTyFirst false fe e hd n σ = .ok
      (if σ.store.lbr e = 0 ∧ n ≤ 65534 then
        (if (σ.store.resBit hd && fe.ovl.isEmpty && (σ.constTy.get? hd).isNone) = true then
          (match o with | some _ => none | none => recTy fe σ.store nm us)
         else none)
       else none, σ) := by
  unfold rawHeadH
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ConLecheX86.Prove.F7.RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  by_cases h1 : σ.store.lbr e = 0 ∧ n ≤ 65534
  · rw [ite_eq_left h1, ite_eq_left h1]
    unfold rawTyH
    rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
    dsimp only
    rw [ConLecheX86.Prove.F7.RM.bind_ok (show constTyFirst fe hd σ = .ok (σ.store.resBit hd && fe.ovl.isEmpty && (σ.constTy.get? hd).isNone, σ) from rfl)]
    by_cases h2 : (σ.store.resBit hd && fe.ovl.isEmpty && (σ.constTy.get? hd).isNone) = true
    · rw [ite_eq_left h2, ite_eq_left h2, ConLecheX86.Prove.F7.RM.bind_ok hk]
      cases o with
      | some x => rfl
      | none =>
        dsimp only
        rw [ConLecheX86.Prove.F7.RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
        unfold recTy
        cases fe.base.findH σ.store nm with
        | none => rfl
        | some c => cases σ.store.viewLs? us <;> rfl
    · rw [ite_eq_right h2, ite_eq_right h2]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]; rfl

/-- The head is no constant. -/
theorem rawHead_other {v : NodeE} (hv : σ.store.viewE? hd = some v) (hn : ∀ nm us, v ≠ .const nm us) :
    rawHeadH constTyFirst false fe e hd n σ = .ok (none, σ) := by
  unfold rawHeadH
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ConLecheX86.Prove.F7.RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  by_cases h1 : σ.store.lbr e = 0 ∧ n ≤ 65534
  · rw [ite_eq_left h1]
    unfold rawTyH
    rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
    cases v with
    | const nm us => exact absurd rfl (hn nm us)
    | _ => rfl
  · rw [ite_eq_right h1]; rfl

/-- The eager tower. -/
theorem rawHead_eager (first : EnvV → Handle → RM Bool) : rawHeadH first true fe e hd n σ = .ok (none, σ) := by
  unfold rawHeadH
  rfl

variable {o : Option Handle}

/-- A test of the application says no. -/
theorem rawHead_no1 (hv : σ.store.viewE? hd = some (.const nm us)) (hk : keptTypeH false hd σ = .ok (o, σ)) (h : ¬ (σ.store.lbr e = 0 ∧ n ≤ 65534)) :
    rawHeadH constTyFirst false fe e hd n σ = .ok (none, σ) := by
  rw [rawHead_run hv hk, ite_eq_right h]

/-- A test of the constant's node says no, or the text is inside a block. -/
theorem rawHead_no2 (hv : σ.store.viewE? hd = some (.const nm us)) (hk : keptTypeH false hd σ = .ok (o, σ))
    (h : ¬ (σ.store.resBit hd = true ∧ fe.ovl.isEmpty = true ∧ σ.constTy.get? hd = none)) : rawHeadH constTyFirst false fe e hd n σ = .ok (none, σ) := by
  have h' : ¬ (σ.store.resBit hd && fe.ovl.isEmpty && (σ.constTy.get? hd).isNone) = true := by simpa [and_assoc] using h
  rw [rawHead_run hv hk, ite_eq_right h']
  split <;> rfl

/-- A type is kept. -/
theorem rawHead_kept (hv : σ.store.viewE? hd = some (.const nm us)) {x : Handle} (hk : keptTypeH false hd σ = .ok (some x, σ)) :
    rawHeadH constTyFirst false fe e hd n σ = .ok (none, σ) := by
  rw [rawHead_run hv hk]
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem rawHead_no3 (hv : σ.store.viewE? hd = some (.const nm us)) (hk : keptTypeH false hd σ = .ok (o, σ)) (h : recTy fe σ.store nm us = none) :
    rawHeadH constTyFirst false fe e hd n σ = .ok (none, σ) := by
  rw [rawHead_run hv hk, h]
  cases o <;> (dsimp only; split) <;> first | rfl | (split <;> rfl)

/-- **Every test says yes.** -/
theorem rawHead_yes (hv : σ.store.viewE? hd = some (.const nm us)) (hk : keptTypeH false hd σ = .ok (none, σ)) (h1 : σ.store.lbr e = 0) (h2 : n ≤ 65534)
    (h3 : σ.store.resBit hd = true) (h4 : fe.ovl.isEmpty = true) (h5 : σ.constTy.get? hd = none) {ty : Handle} (h : recTy fe σ.store nm us = some ty) :
    rawHeadH constTyFirst false fe e hd n σ = .ok (some ty, σ) := by
  rw [rawHead_run hv hk, ite_eq_left ⟨h1, h2⟩, ite_eq_left (by simp [h3, h4, h5])]
  dsimp only
  rw [h]

/-- The record is not there. -/
theorem recTy_none {st : Store} (h : fe.base.findH st nm = none) : recTy fe st nm us = none := by
  unfold recTy; rw [h]

theorem recTy_eq {st : Store} {c : CInfoH} {vs : List Handle} (h : fe.base.findH st nm = some c) (hl : st.viewLs? us = some vs) : recTy fe st nm us =
    if vs.length ≠ 0 ∧ vs.length = c.cv.lps.length ∧ st.hasLP c.cv.type = true ∧ st.lbr c.cv.type = 0 ∧ ownLevels st vs c.cv.lps = false then some c.cv.type else none := by
  unfold recTy; rw [h, hl]

/-! ## The loop over the levels -/

/-- The level `u` is the parameter `m`. -/
def ownL (st : Store) (u m : Handle) : Prop := st.viewL? u = some (.param m)

theorem ownLevels_iff {st : Store} : ∀ (us ns : List Handle), us.length = ns.length → (ownLevels st us ns = true ↔ ∀ i, i < us.length → ownL st (us.getD i 0) (ns.getD i 0))
  | [], [], _ => by simp [ownLevels]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | u :: us, n :: ns, h => by
    have ih := ownLevels_iff (st := st) us ns (by simpa using h)
    unfold ownLevels
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero =>
        show st.viewL? u = some (.param n)
        cases hv : st.viewL? u with
        | none => rw [hv] at h1; simp at h1
        | some l =>
          cases l with
          | param m => rw [hv] at h1; simp at h1; rw [h1]
          | _ => rw [hv] at h1; simp at h1
      | succ i => exact h2 i (by simpa using hi)
    · intro h'
      refine ⟨?_, fun i hi => h' (i + 1) (by simpa using hi)⟩
      have h0 : st.viewL? u = some (.param n) := h' 0 (by simp)
      rw [h0]; simp

/-- A pair that is not so. -/
theorem ownLevels_no {st : Store} {us ns : List Handle} (h : us.length = ns.length) {i : Nat} (hi : i < us.length) (hn : ¬ ownL st (us.getD i 0) (ns.getD i 0)) :
    ownLevels st us ns = false := by
  cases hb : ownLevels st us ns with
  | false => rfl
  | true => exact absurd ((ownLevels_iff us ns h).1 hb i hi) hn

end ConLecheX86.F2.Prove.F7.Infer.Body.App
