module

public import ConLecheX86.F2.Model2.Copy3
public import ConLecheX86.M5.RenumDense

@[expose] public section

namespace ConLecheX86.Link.Renum

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Link.Parse ConLecheX86.Link.Parse.Entries

/-- `nameEntry_ids` over the second form. -/
theorem nameEntry_idsF2 {p : PState} {f : Nat → Nat} (hn : ∀ i, lk p.names (f i) = lk p.names i) (i : Nat)
    (r : NameRec) : nameEntryMkF2 p i (nameIds f r) = nameEntryMkF2 p i r := by
  cases r with
  | str q s => simp only [nameIds, nameEntryMkF2, hn]
  | num q k => simp only [nameIds, nameEntryMkF2, hn]

/-- `nameEntry_sizes` over the second form. -/
theorem nameEntry_sizesF2 {p p' : PState} {i : Nat} {r : NameRec} (ha : nameEntryMkF2 p i r = .ok p') :
    i = p.names.size ∧ i < 2 ^ 32 ∧ p'.names.size = p.names.size + 1 ∧ p'.levels = p.levels ∧ p'.exprs = p.exprs := by
  cases r with
  | str q s =>
    simp only [nameEntryMkF2, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at ha
    obtain ⟨_, ⟨h1, h2⟩, _, -, _, -, _, -, rfl⟩ := ha
    exact ⟨h1, h2, Array.size_push _, rfl, rfl⟩
  | num q k =>
    simp only [nameEntryMkF2, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at ha
    obtain ⟨_, ⟨h1, h2⟩, _, -, _, -, rfl⟩ := ha
    exact ⟨h1, h2, Array.size_push _, rfl, rfl⟩

/-- `exprEntry_ids` over the second form. -/
theorem exprEntry_idsF2 {p : PState} {f g h : Nat → Nat} (hn : ∀ i, lk p.names (f i) = lk p.names i)
    (hl : ∀ i, lk p.levels (g i) = lk p.levels i) (he : ∀ i, lk p.exprs (h i) = lk p.exprs i) (i : Nat)
    (r : ExprRec) : exprEntryF2 p i (exprIds f g h r) = exprEntryF2 p i r := by
  have : exprNodeMkF2 p (exprIds f g h r) = exprNodeMkF2 p r := by
    cases r with
    | bvar k => rfl
    | sort u => simp only [exprIds, exprNodeMkF2, hl]
    | const n us => simp only [exprIds, exprNodeMkF2, hn, mapM_ids hl]
    | app a b => simp only [exprIds, exprNodeMkF2, he]
    | lam n bi t b => simp only [exprIds, exprNodeMkF2, he]
    | forallE n bi t b => simp only [exprIds, exprNodeMkF2, he]
    | letE n t v b nd => simp only [exprIds, exprNodeMkF2, he]
    | proj n ix s => simp only [exprIds, exprNodeMkF2, hn, he]
    | natVal n => rfl
    | strVal s => rfl
    | byteArrayVal b => rfl
  unfold exprEntryF2
  rw [this]

end ConLecheX86.Link.Renum
