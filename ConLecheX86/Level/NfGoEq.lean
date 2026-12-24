import ConLecheX86.Level.NfKeep

namespace ConLecheX86.Level.Nf
open ConLeche (Level Name)

/-- What a run gives. -/
abbrev GoAns := Option ((Nat × Nat) × St)

/-- Behind the side of a successor `l`. -/
def kSucc (l : Level) : GoAns → GoAns
  | none => none
  | some (r, σ₁) => if σ₁.pool.length + ((σ₁.slice r.1 r.2).map Piece.up).length < 5200 then
      match ins ((σ₁.slice r.1 r.2).map Piece.up) (Piece.num 1) σ₁.b with
      | none => none
      | some (M, b') => St.keep { σ₁ with pool := σ₁.pool ++ M, b := b' } l (σ₁.pool.length, σ₁.pool.length + M.length)
    else none

/-- A parameter. -/
def kPar (l : Level) (x : Name) (σ : St) : GoAns := if σ.par.length < 256 ∧ σ.pool.length < 5200 then
    St.keep { σ with pool := σ.pool ++ [Piece.par σ.par.length], par := σ.par ++ [x] } l (σ.pool.length, σ.pool.length + 1)
  else none

/-- The gathered list of a max is kept. -/
def kGather (l : Level) (σ₁ : St) : Option (List Piece × Nat) → GoAns
  | none => none
  | some (M, b') => St.keep { σ₁ with pool := σ₁.pool ++ M, b := b' } l (σ₁.pool.length, σ₁.pool.length + M.length)

/-- Behind the lists of a max's parts. -/
def kMax (l : Level) : Option St → GoAns
  | none => none
  | some σ₁ => kGather l σ₁ (second σ₁ l [] σ₁.b)

/-- Behind the last condition's pieces. -/
def kEach (l : Level) (σ₂ : St) (D : List Piece) : Option (List Piece × Nat) → GoAns
  | none => none
  | some (M, b₂) => St.keep { σ₂ with pool := σ₂.pool ++ D ++ M, b := b₂ } l (σ₂.pool.length + D.length, σ₂.pool.length + D.length + M.length)

/-- Behind the conditions. -/
def kConds (l : Level) (rc ra : Nat × Nat) (σ₂ : St) : Option (List Piece × Nat) → GoAns
  | none => none
  | some (D, b₁) => if σ₂.pool.length + D.length + (σ₂.slice rc.1 rc.2).length < 5200 then
      kEach l σ₂ D (each (σ₂.pool.length + D.length) (σ₂.slice ra.1 ra.2) (σ₂.slice rc.1 rc.2) D b₁)
    else none

/-- Behind the left side of an `imax`. -/
def kLeft (l : Level) (rc : Nat × Nat) : GoAns → GoAns
  | none => none
  | some (ra, σ₂) => if ra.1 = ra.2 ∨ ra.1 = rc.1 then St.keep σ₂ l rc else kConds l rc ra σ₂ (conds σ₂.pool.length [] (σ₂.slice rc.1 rc.2) σ₂.b)

/-- Behind the right side of an `imax` with the left side `a`. -/
def kRight (d : Nat) (l a : Level) : GoAns → GoAns
  | none => none
  | some (rc, σ₁) => if rc.1 = rc.2 then St.keep σ₁ l rc else kLeft l rc (go d a σ₁)

theorem go_zero (d : Nat) (σ : St) : go d .zero σ = some ((σ.pool.length, σ.pool.length), σ) := by cases d <;> simp only [go]

theorem go_hit {d : Nat} {l : Level} {σ : St} {r : Nat × Nat} (hl : l ≠ .zero) (h : σ.get l = some r) : go d l σ = some (r, σ) := by
  cases d <;> cases l <;> first | exact absurd rfl hl | simp only [go, h, Option.map_some]

theorem go_stop {l : Level} {σ : St} (hl : l ≠ .zero) (h : σ.get l = none) : go 0 l σ = none := by
  cases l <;> first | exact absurd rfl hl | simp only [go, h, Option.map_none]

theorem go_succ {d : Nat} {a : Level} {σ : St} (h : σ.get (.succ a) = none) : go (d + 1) (.succ a) σ = kSucc (.succ a) (go d a σ) := by
  simp only [go, h]
  cases go d a σ with
  | none => rfl
  | some q => rfl

theorem go_param {d : Nat} {x : Name} {σ : St} (h : σ.get (.param x) = none) : go (d + 1) (.param x) σ = kPar (.param x) x σ := by
  simp only [go, h]; rfl

theorem go_max {d : Nat} {a c : Level} {σ : St} (h : σ.get (.max a c) = none) : go (d + 1) (.max a c) σ = kMax (.max a c) (first (go d) (.max a c) σ) := by
  simp only [go, h]
  cases first (go d) (.max a c) σ with
  | none => rfl
  | some σ₁ =>
    show _ = kGather (.max a c) σ₁ (second σ₁ (.max a c) [] σ₁.b)
    dsimp only
    cases second σ₁ (.max a c) [] σ₁.b <;> rfl

theorem go_imax {d : Nat} {a c : Level} {σ : St} (h : σ.get (.imax a c) = none) : go (d + 1) (.imax a c) σ = kRight d (.imax a c) a (go d c σ) := by
  simp only [go, h]
  cases go d c σ with
  | none => rfl
  | some q =>
    obtain ⟨rc, σ₁⟩ := q
    simp only [kRight]
    split
    · rfl
    · cases go d a σ₁ with
      | none => rfl
      | some q =>
        obtain ⟨ra, σ₂⟩ := q
        simp only [kLeft]
        split
        · rfl
        · cases conds σ₂.pool.length [] (σ₂.slice rc.1 rc.2) σ₂.b with
          | none => rfl
          | some q =>
            obtain ⟨D, b₁⟩ := q
            simp only [kConds]
            split
            · cases each (σ₂.pool.length + D.length) (σ₂.slice ra.1 ra.2) (σ₂.slice rc.1 rc.2) D b₁ <;> rfl
            · rfl

/-! ## The rounds of the loops -/

theorem first_max {goD : Level → St → GoAns} {a c : Level} {σ : St} : first goD (.max a c) σ = match goD (side a c).1 σ with
    | none => none
    | some (_, σ₁) => if isMax (side a c).2 then first goD (side a c).2 σ₁ else (goD (side a c).2 σ₁).map (·.2) := by
  rw [first]; rfl

theorem second_max {σ : St} {a c : Level} {acc : List Piece} {b : Nat} : second σ (.max a c) acc b = match σ.have (side a c).1 with
    | none => none
    | some L => match addL σ.pool.length (Piece.num 0) acc L b with
      | none => none
      | some (acc', b') => if isMax (side a c).2 then second σ (side a c).2 acc' b' else
        match σ.have (side a c).2 with
        | none => none
        | some L' => addL σ.pool.length (Piece.num 0) acc' L' b' := by
  rw [second]; rfl

theorem conds_nil {s b : Nat} {acc : List Piece} : conds s acc [] b = if s + acc.length < 5200 then some (acc, b) else none := by rw [conds]

theorem conds_cons {s b : Nat} {acc src : List Piece} {p : Piece} (h : s + acc.length < 5200) : conds s acc (p :: src) b = match ins acc p.cond b with
    | none => none
    | some (acc', b') => conds s acc' src b' := by rw [conds, if_pos h]; rfl

theorem conds_full {s b : Nat} {acc src : List Piece} (h : ¬ s + acc.length < 5200) : conds s acc src b = none := by cases src <;> rw [conds, if_neg h]

theorem each_cons {s b : Nat} {A acc C : List Piece} {c : Piece} : each s A acc (c :: C) b = match addL s c acc A b with
    | none => none
    | some (acc', b') => each s A acc' C b' := by rw [each]; rfl

theorem slice_nil {σ : St} {f : Nat} : σ.slice f f = [] := by unfold St.slice; simp

end ConLecheX86.Level.Nf
