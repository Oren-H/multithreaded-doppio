import ConLecheX86.F2.Prove.F9.Sg.Iface

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg.Try

/-- The data of an attempt: the view, the literal flags, the substitution, the statements, the stored value and the
pin, the type pins, the proofs. -/
structure GD where
  V : EnvV
  fl : LitFl
  s : Sb
  Q : List CStmt
  up : Option (Handle × Handle)
  tps : List (Handle × Handle)
  ps : List Handle

noncomputable section

variable (C : CoreI) (d : GD)

/-- After the pin: the certificates' checks. -/
def aPc (b : Bool) : WM C.CS Bool := if b then teleChecksHF2 C d.V d.s d.Q d.ps else pure false

/-- After the type pins: the pin. -/
def aTc (b : Bool) : WM C.CS Bool := if b then pinCheckH C d.V d.up >>= aPc C d else pure false

/-- After the pin's guard: the type pins. -/
def aPg (b : Bool) : WM C.CS Bool :=
  if b then NatPins.checkTypePinsHF2 C d.V d.tps >>= aTc C d else pure false

/-- After the type pins' guards: the pin's guard. -/
def aTg (b : Bool) : WM C.CS Bool := if b then pinGuardH C d.V d.fl d.up >>= aPg C d else pure false

/-- After the certificates' guards: the type pins' guards. -/
def aCg (b : Bool) : WM C.CS Bool :=
  if b then NatPins.typePinsGuardHF2 C d.V d.fl d.tps >>= aTg C d else pure false

/-- **The attempt as a chain.** -/
theorem gateTry_eq : gateTryHF2 C d.V d.fl d.s d.Q d.up d.tps d.ps =
    teleGuardsHF2 C d.V d.fl d.s d.Q d.ps >>= aCg C d := by
  unfold gateTryHF2 aCg aTg aPg aTc aPc
  rfl

/-- The rest from the guard of the pair `i` on. -/
def rCg (i : Nat) : WM C.CS Bool := teleGuardsHF2 C d.V d.fl d.s (d.Q.drop i) (d.ps.drop i) >>= aCg C d

/-- The rest from the check of the pair `i` on. -/
def rCc (i : Nat) : WM C.CS Bool := teleChecksHF2 C d.V d.s (d.Q.drop i) (d.ps.drop i)

variable {C d}

/-- One step of the monad. -/
theorem bind_ok {α β : Type} {m : WM C.CS α} {k : α → WM C.CS β} {c c' : C.CS} {a : α}
    (h : m c = .ok (a, c')) : (m >>= k) c = k a c' := by
  show (m c >>= fun p => k p.1 p.2) = _
  rw [h]; rfl

theorem rCg_zero : gateTryHF2 C d.V d.fl d.s d.Q d.up d.tps d.ps = rCg C d 0 := gateTry_eq C d

/-! ## The loop over the guards -/

theorem cg_step {i : Nat} (hQ : i < d.Q.length) (hp : i < d.ps.length) {c c' : C.CS} {b : Bool}
    (h : teleGuardHF2 C d.V d.fl d.s d.Q[i] d.ps[i] c = .ok (b, c')) :
    teleGuardsHF2 C d.V d.fl d.s (d.Q.drop i) (d.ps.drop i) c =
      (if b then teleGuardsHF2 C d.V d.fl d.s (d.Q.drop (i + 1)) (d.ps.drop (i + 1)) else pure false) c' := by
  rw [List.drop_eq_getElem_cons hQ, List.drop_eq_getElem_cons hp]
  simp only [teleGuardsHF2]
  exact bind_ok h

theorem bind_congr {α β : Type} {m m' : WM C.CS α} {k : α → WM C.CS β} {c c' : C.CS} (h : m c = m' c') :
    (m >>= k) c = (m' >>= k) c' := by
  show (m c >>= fun p => k p.1 p.2) = (m' c' >>= fun p => k p.1 p.2)
  rw [h]

/-- The guard of the pair `i` answered `true`. -/
theorem cg_true {i : Nat} (hQ : i < d.Q.length) (hp : i < d.ps.length) {c c' : C.CS}
    (h : teleGuardHF2 C d.V d.fl d.s d.Q[i] d.ps[i] c = .ok (true, c')) : rCg C d i c = rCg C d (i + 1) c' := by
  unfold rCg
  exact bind_congr (cg_step hQ hp h)

/-- The guard of the pair `i` answered `false`: so does the attempt. -/
theorem cg_false {i : Nat} (hQ : i < d.Q.length) (hp : i < d.ps.length) {c c' : C.CS}
    (h : teleGuardHF2 C d.V d.fl d.s d.Q[i] d.ps[i] c = .ok (false, c')) : rCg C d i c = .ok (false, c') := by
  have h1 : teleGuardsHF2 C d.V d.fl d.s (d.Q.drop i) (d.ps.drop i) c = .ok (false, c') := cg_step hQ hp h
  unfold rCg
  rw [bind_ok h1]; rfl

/-- The common part is guarded. -/
theorem cg_stop {i : Nat} (hm : min d.Q.length d.ps.length ≤ i) {c : C.CS} :
    rCg C d i c = aCg C d true c := by
  have h1 : teleGuardsHF2 C d.V d.fl d.s (d.Q.drop i) (d.ps.drop i) c = .ok (true, c) := by
    rcases (by omega : d.Q.length ≤ i ∨ d.ps.length ≤ i) with h | h
    · rw [List.drop_eq_nil_of_le h]; rfl
    · rw [List.drop_eq_nil_of_le h]
      cases d.Q.drop i <;> rfl
  unfold rCg
  exact bind_ok h1

/-! ## The straight part -/

theorem aTg_false {c : C.CS} : aTg C d false c = .ok (false, c) := rfl
theorem aPg_false {c : C.CS} : aPg C d false c = .ok (false, c) := rfl
theorem aTc_false {c : C.CS} : aTc C d false c = .ok (false, c) := rfl
theorem aPc_false {c : C.CS} : aPc C d false c = .ok (false, c) := rfl

/-- The type pins' guards answered. -/
theorem aCg_ok {c c' : C.CS} {b : Bool} (h : NatPins.typePinsGuardHF2 C d.V d.fl d.tps c = .ok (b, c')) :
    aCg C d true c = aTg C d b c' := bind_ok h

/-- The type pins' checks answered. -/
theorem aPg_ok {c c' : C.CS} {b : Bool} (h : NatPins.checkTypePinsHF2 C d.V d.tps c = .ok (b, c')) :
    aPg C d true c = aTc C d b c' := bind_ok h

theorem aTg_true : aTg C d true = pinGuardH C d.V d.fl d.up >>= aPg C d := rfl
theorem aTc_true : aTc C d true = pinCheckH C d.V d.up >>= aPc C d := rfl

/-- No pin: its guard and its check answer `true` at once. -/
theorem aTg_none (h : d.up = none) {c : C.CS} : aTg C d true c = aPg C d true c := by
  rw [aTg_true]
  exact bind_ok (by rw [h]; rfl)

theorem aTc_none (h : d.up = none) {c : C.CS} : aTc C d true c = rCc C d 0 c := by
  rw [aTc_true]
  exact (bind_ok (a := true) (c' := c) (by rw [h]; rfl)).trans rfl

theorem aTg_some {u p : Handle} (h : d.up = some (u, p)) {c c' : C.CS} {b : Bool}
    (hg : NatPins.termGuardH C d.V d.fl p c = .ok (b, c')) : aTg C d true c = aPg C d b c' := by
  rw [aTg_true]
  exact bind_ok (by rw [h]; exact hg)

theorem aTc_some {u p : Handle} (h : d.up = some (u, p)) {c c' : C.CS} {b : Bool}
    (hg : C.defeq d.V 0 u p c = .ok (b, c')) : aTc C d true c = aPc C d b c' := by
  rw [aTc_true]
  exact bind_ok (by rw [h]; exact hg)

/-! ## The loop over the checks -/

theorem cc_step {i : Nat} (hQ : i < d.Q.length) (hp : i < d.ps.length) {c c' : C.CS} {b : Bool}
    (h : teleCheckHF2 C d.V d.s d.Q[i] d.ps[i] c = .ok (b, c')) :
    rCc C d i c = (if b then rCc C d (i + 1) else pure false) c' := by
  unfold rCc
  rw [List.drop_eq_getElem_cons hQ, List.drop_eq_getElem_cons hp]
  simp only [teleChecksHF2]
  exact bind_ok h

theorem cc_true {i : Nat} (hQ : i < d.Q.length) (hp : i < d.ps.length) {c c' : C.CS}
    (h : teleCheckHF2 C d.V d.s d.Q[i] d.ps[i] c = .ok (true, c')) : rCc C d i c = rCc C d (i + 1) c' :=
  cc_step hQ hp h

theorem cc_false {i : Nat} (hQ : i < d.Q.length) (hp : i < d.ps.length) {c c' : C.CS}
    (h : teleCheckHF2 C d.V d.s d.Q[i] d.ps[i] c = .ok (false, c')) : rCc C d i c = .ok (false, c') :=
  cc_step hQ hp h

/-- The common part is checked: the answer is whether the two lists end together. -/
theorem cc_stop {i : Nat} (h : i = min d.Q.length d.ps.length) {c : C.CS} :
    rCc C d i c = .ok (decide (d.Q.length = d.ps.length), c) := by
  unfold rCc
  rcases Nat.lt_trichotomy d.Q.length d.ps.length with h1 | h1 | h1
  · rw [List.drop_eq_nil_of_le (by omega : d.Q.length ≤ i),
      List.drop_eq_getElem_cons (by omega : i < d.ps.length), decide_eq_false (by omega)]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega : d.Q.length ≤ i), List.drop_eq_nil_of_le (by omega : d.ps.length ≤ i),
      decide_eq_true h1]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega : d.ps.length ≤ i),
      List.drop_eq_getElem_cons (by omega : i < d.Q.length), decide_eq_false (by omega)]
    rfl

end

end ConLecheX86.F2.Prove.F9.Sg.Try
