module

public import ConLecheX86.M6.BiGhost
public import ConLecheX86.M4a.StrGate

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.StrGate

/-! ## The areas -/

/-- The slots of a list of equations at `b`: the number of equations, then the two sides of each. -/
def eqnSlots (b : Nat) (eqs : List (Expr × Expr)) : List (Nat × BV) :=
  (b, .r eqs.length) :: go (b + 1) eqs
where
  go : Nat → List (Expr × Expr) → List (Nat × BV)
    | _, [] => []
    | i, q :: qs => (i, .e q.1) :: (i + 1, .e q.2) :: go (i + 2) qs

/-- The slots of a list of terms from `i` on. -/
def exprSlots : Nat → List Expr → List (Nat × BV)
  | _, [] => []
  | i, e :: es => (i, .e e) :: exprSlots (i + 1) es

/-- The slots of a certificate statement at `i`: the number of binders, the depth, the conclusion, and from the
fifth slot on the binder types. -/
def stmtSlots (i : Nat) (q : CStmt) : List (Nat × BV) :=
  (i, .r q.tys.length) :: (i + 1, .r q.d) :: (i + 2, .e q.concl) :: exprSlots (i + 4) q.tys

/-- The slots of a list of certificate statements, 16 slots each. -/
def stmtsSlots : Nat → List CStmt → List (Nat × BV)
  | _, [] => []
  | i, q :: qs => stmtSlots i q ++ stmtsSlots (i + 16) qs

/-! ## The slots -/

/-- The first slot of the equations of the byte array operation `c`. -/
def byteEqnBase (c : Name) : Nat :=
  if c = byteArraySizeName then 1648 else if c = byteArrayGetAsNatName then 1664 else 1680

/-- The slot of the pinned type of the byte array operation `c`. -/
def byteTySlot (c : Name) : Nat :=
  if c = byteArraySizeName then 1699 else if c = byteArrayGetAsNatName then 1700 else 1698

/-- The level parameter of the pinned types that have one. -/
def uName : Name := .str .anonymous "u"

/-- The constants and the pinned types that the literal's rules and the checks of a stored constant read. -/
def litSlots : List (Nat × BV) :=
  [(69, .e (.const natName [])), (70, .e (.const natZeroName [])), (71, .e (.const natSuccName [])),
   (72, .e (.sort .zero)), (73, .e (.sort (.succ .zero))),
   (75, .e (.forallE (.const natName []) (.const charName []))),
   (76, .e (.forallE (.app (.const listName [.zero]) (.const charName [])) (.const stringName []))),
   (80, .n uName), (82, .e (.const stringName [])),
   (103, .e (.const byteArrayName [])), (104, .e (.const uint8OfNatName [])),
   (105, .e byteListNil),
   (106, .e (.app (.const listConsName [.zero]) (.const uint8Name []))),
   (107, .e (.app (.const arrayMkName [.zero]) (.const uint8Name []))),
   (1696, .e (.forallE (.app (.const arrayName [.zero]) (.const uint8Name [])) (.const byteArrayName []))),
   (1697, .e (.forallE (.sort (.succ (.param uName)))
     (.forallE (.app (.const listName [.param uName]) (.bvar 0)) (.app (.const arrayName [.param uName]) (.bvar 1))))),
   (1698, .e (byteOpTy uint8OfNatName)), (1699, .e (byteOpTy byteArraySizeName)),
   (1700, .e (byteOpTy byteArrayGetAsNatName)),
   (1704, .e (.forallE (.const byteArrayName [])
     (.forallE (.app (.const byteArrayIsValidUTF8Name []) (.bvar 0)) (.const stringName []))))]

/-- The terms of the string gates that are no certificate statement. -/
def gateSlots : List (Nat × BV) :=
  [(3296, .e (ofListBytesEq (.const stringOfListName [])).1),
   (3297, .e (ofListBytesEq (.const stringOfListName [])).2),
   (3298, .n listUtf8EncodeName),
   (3299, .e (.forallE (.const byteArrayName []) (.sort .zero))),
   (3300, .n uint32Name), (3301, .e (.const uint32Name []))]

/-- **The slots and what each holds.** -/
def biSlotTable : List (Nat × BV) :=
  litSlots ++ byteOpNames.flatMap (fun c => eqnSlots (byteEqnBase c) (byteOpEquations 0 c)) ++ gateSlots ++
    stmtsSlots 3072 strStmts ++ stmtsSlots 3168 ofListStmts ++ stmtsSlots 3264 charStmts

theorem biSlots_ok :
    ((runG biStrs biSteps ⟨emptyG, []⟩).map fun g => biSlotTable.all fun p => decide (rdS g.H p.1 = some p.2)) =
      some true := by
  decide +kernel

theorem biSlot {g : BG} (hg : runG biStrs biSteps ⟨emptyG, []⟩ = some g) {p : Nat × BV} (hp : p ∈ biSlotTable) :
    rdS g.H p.1 = some p.2 := by
  have h := biSlots_ok
  rw [hg] at h
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, decide_eq_true_eq] at h
  exact h p hp

/-! ## Reading an area -/

/-- **The equations `eqs` at slot `b`.** -/
def EqnAt (H : Nat → Option BV) (b : Nat) (eqs : List (Expr × Expr)) : Prop :=
  gR H b = some eqs.length ∧
    ∀ e q, eqs[e]? = some q → gE H (b + 1 + 2 * e) = some q.1 ∧ gE H (b + 2 + 2 * e) = some q.2

/-- **The certificate statement `q` at slot `i`.** -/
def StmtAt (H : Nat → Option BV) (i : Nat) (q : CStmt) : Prop :=
  gR H i = some q.tys.length ∧ gR H (i + 1) = some q.d ∧ gE H (i + 2) = some q.concl ∧
    ∀ j, j < q.tys.length → gE H (i + 4 + j) = q.tys[j]?

theorem gE_of_rdS {H : Nat → Option BV} {i : Nat} {e : Expr} (h : rdS H i = some (.e e)) : gE H i = some e := by
  unfold gE; rw [h]

theorem gR_of_rdS {H : Nat → Option BV} {i n : Nat} (h : rdS H i = some (.r n)) : gR H i = some n := by
  unfold gR; rw [h]

theorem gN_of_rdS {H : Nat → Option BV} {i : Nat} {n : Name} (h : rdS H i = some (.n n)) : gN H i = some n := by
  unfold gN; rw [h]

theorem eqnAt_of {H : Nat → Option BV} {b : Nat} {eqs : List (Expr × Expr)}
    (h : ∀ p ∈ eqnSlots b eqs, rdS H p.1 = some p.2) : EqnAt H b eqs := by
  refine ⟨gR_of_rdS (h (b, .r eqs.length) List.mem_cons_self), ?_⟩
  have key : ∀ (l : List (Expr × Expr)) (i : Nat), (∀ p ∈ eqnSlots.go i l, rdS H p.1 = some p.2) →
      ∀ e q, l[e]? = some q → gE H (i + 2 * e) = some q.1 ∧ gE H (i + 1 + 2 * e) = some q.2 := by
    intro l
    induction l with
    | nil => intro i _ e q hq; simp at hq
    | cons x l ih =>
      intro i hi e q hq
      rw [eqnSlots.go] at hi
      cases e with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
        subst hq
        exact ⟨gE_of_rdS (hi (i, .e x.1) List.mem_cons_self),
          gE_of_rdS (hi (i + 1, .e x.2) (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      | succ e =>
        simp only [List.getElem?_cons_succ] at hq
        have := ih (i + 2) (fun p hp => hi p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) e q hq
        rw [show i + 2 * (e + 1) = i + 2 + 2 * e by omega, show i + 1 + 2 * (e + 1) = i + 2 + 1 + 2 * e by omega]
        exact this
  intro e q hq
  have := key eqs (b + 1) (fun p hp => h p (List.mem_cons_of_mem _ hp)) e q hq
  rw [show b + 2 + 2 * e = b + 1 + 1 + 2 * e by omega]
  exact this

theorem exprSlots_at {H : Nat → Option BV} : ∀ (l : List Expr) (i : Nat),
    (∀ p ∈ exprSlots i l, rdS H p.1 = some p.2) → ∀ j, j < l.length → gE H (i + j) = l[j]?
  | [], _, _, j, hj => by simp at hj
  | x :: l, i, h, j, hj => by
    rw [exprSlots] at h
    cases j with
    | zero => exact gE_of_rdS (h (i, .e x) List.mem_cons_self)
    | succ j =>
      have := exprSlots_at l (i + 1) (fun p hp => h p (List.mem_cons_of_mem _ hp)) j (by simpa using hj)
      rw [show i + (j + 1) = i + 1 + j by omega, List.getElem?_cons_succ]
      exact this

theorem stmtAt_of {H : Nat → Option BV} {i : Nat} {q : CStmt} (h : ∀ p ∈ stmtSlots i q, rdS H p.1 = some p.2) :
    StmtAt H i q := by
  unfold stmtSlots at h
  simp only [List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨gR_of_rdS h0, gR_of_rdS h1, gE_of_rdS h2, exprSlots_at q.tys (i + 4) h3⟩

theorem stmtsAt_of {H : Nat → Option BV} : ∀ (l : List CStmt) (i : Nat),
    (∀ p ∈ stmtsSlots i l, rdS H p.1 = some p.2) → ∀ j q, l[j]? = some q → StmtAt H (i + 16 * j) q
  | [], _, _, j, q, hq => by simp at hq
  | x :: l, i, h, j, q, hq => by
    rw [stmtsSlots] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      exact stmtAt_of fun p hp => h p (List.mem_append_left _ hp)
    | succ j =>
      have := stmtsAt_of l (i + 16) (fun p hp => h p (List.mem_append_right _ hp)) j q (by simpa using hq)
      rw [show i + 16 * (j + 1) = i + 16 + 16 * j by omega]
      exact this

/-! ## What the slots hold -/

section Slots

variable {g : BG} (hg : runG biStrs biSteps ⟨emptyG, []⟩ = some g)
include hg

/-- The recurrences of a certified byte array operation. -/
theorem byteEqn_at {c : Name} (hc : c ∈ byteOpNames) : EqnAt g.H (byteEqnBase c) (byteOpEquations 0 c) :=
  eqnAt_of fun p hp => biSlot hg (by
    unfold biSlotTable
    simp only [List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inr ⟨c, hc, hp⟩)))))

/-- The pinned type of a certified byte array operation. -/
theorem byteTy_at {c : Name} (hc : c ∈ byteOpNames) : gE g.H (byteTySlot c) = some (byteOpTy c) := by
  simp only [byteOpNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact gE_of_rdS (biSlot hg (p := (_, .e _)) (by decide +kernel))

/-- A slot of `litSlots`. -/
theorem litSlot_at {p : Nat × BV} (hp : p ∈ litSlots) : rdS g.H p.1 = some p.2 :=
  biSlot hg (by
    unfold biSlotTable
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl hp)))))

/-- A slot of `gateSlots`. -/
theorem gateSlot_at {p : Nat × BV} (hp : p ∈ gateSlots) : rdS g.H p.1 = some p.2 :=
  biSlot hg (by
    unfold biSlotTable
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inr hp))))

/-- The statements of the UTF-8 certificates. -/
theorem strStmt_at {j : Nat} {q : CStmt} (hq : strStmts[j]? = some q) : StmtAt g.H (3072 + 16 * j) q :=
  stmtsAt_of strStmts 3072 (fun p hp => biSlot hg (by
    unfold biSlotTable
    simp only [List.mem_append]
    exact .inl (.inl (.inr hp)))) j q hq

/-- The statements of `String.ofList`'s certificates. -/
theorem ofListStmt_at {j : Nat} {q : CStmt} (hq : ofListStmts[j]? = some q) : StmtAt g.H (3168 + 16 * j) q :=
  stmtsAt_of ofListStmts 3168 (fun p hp => biSlot hg (by
    unfold biSlotTable
    simp only [List.mem_append]
    exact .inl (.inr hp))) j q hq

/-- The statements of `Char.ofNat`'s certificates. -/
theorem charStmt_at {j : Nat} {q : CStmt} (hq : charStmts[j]? = some q) : StmtAt g.H (3264 + 16 * j) q :=
  stmtsAt_of charStmts 3264 (fun p hp => biSlot hg (by
    unfold biSlotTable
    simp only [List.mem_append]
    exact .inr hp)) j q hq

end Slots

end ConLecheX86.Link
