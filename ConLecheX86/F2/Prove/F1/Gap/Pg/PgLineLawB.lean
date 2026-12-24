import ConLecheX86.F2.Prove.F1.Gap.PgCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLeche.Frontend (LineRec ExprRec DeclRec LinePayload lineRecord)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1 (line)
open ConLecheX86.Prove.F1.PgLine hiding W
open ConLecheX86.Model.Renum (RenMap renLine dropB declIds)

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

/-- An expression's entry does not read the binder name. -/
theorem entry_dropB (p : PState) (j : Nat) (r : ExprRec) : exprEntryF2 p j (dropB r) = exprEntryF2 p j r := by cases r <;> rfl

theorem applyLine_eqB {room : Room} {p : PState} {n : Nat} {a b : LineRec} (h : EqB a b) : applyLineMF2 room p a n = applyLineMF2 room p b n := by
  unfold EqB at h
  split at h
  · rename_i i a j b
    obtain ⟨rfl, h⟩ := h
    have h1 : exprEntryF2 p i a = exprEntryF2 p i b := by rw [← entry_dropB p i a, h, entry_dropB]
    simp only [applyLineMF2, h1]
    rfl
  · rw [h]

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- **The step of the contract** on a line that is not the stream's first. -/
theorem stepR_of {room : Room} {x : RArgs V cap pre} {M M' : LineRec} {p' : PState} {ids' : GIds} (hfirst : x.fl = 0) (hrec : lineRecord (line x.L) = some M)
    (hren : renLine x.q.ids.m M = some (M', ids'.m)) (h : applyLineMF2 room x.p M' 1 = .ok p') : StepR room x p' ids' := by
  unfold StepR stepG
  rw [RArgs.fl_zero hfirst]
  simp only [Bool.false_eq_true, ↓reduceIte, ConLecheX86.Prove.F1.RenumLines.lineStepR, hrec, ConLecheX86.Link.Renum.stepR, hren, h]

/-- **The same from what an applier did.** -/
theorem stepR_ren {R : Type} {mk : Nat → R → LineRec} {entry : PState → Nat → R → Except Exit PState} {room : Room} {x : RArgs V cap pre} {M : LineRec} {m : RenMap}
    {p' : PState} {ids' : GIds} (hfirst : x.fl = 0) (hrec : lineRecord (line x.L) = some M) (hm : m = x.q.ids.m)
    (happ : ∀ p j r', applyLineMF2 room p (mk j r') 1 = entry p j r') (he : RenL mk entry x.p m M p' ids'.m) : StepR room x p' ids' := by
  obtain ⟨M', j, r', h1, h2, h3⟩ := he
  exact stepR_of hfirst hrec (hm ▸ h1) ((applyLine_eqB h2).trans ((happ _ _ _).trans h3))

omit [XHost] in
theorem IdSame.keep {a b : GIds} (h : IdSame a b) : IdKeepW a b :=
  ⟨by rcases h.maps with e | ⟨-, e⟩
      · rw [e]; exact ConLecheX86.Prove.Twin.IdKeepW.refl' _
      · rw [e]; exact ConLecheX86.Prove.Twin.IdKeepW.off _, h.cs, h.base, h.len⟩

omit [XHost] in
theorem IdSame.then {a b c : GIds} (h : IdSame a b) (h' : IdKeep b c) : IdKeepW a c :=
  ⟨h.keep.1.trans' h'.1.wide, h'.2.1.trans h.cs, h'.2.2.1.trans h.base, h'.2.2.2.trans h.len⟩

omit [XHost] in
/-- **A declaration by numbers and by places**: both renumber to the same record. -/
theorem renLine_decl_same {i : GIds} {M : LineRec} {d : DeclRec} (h : SameLine i.m i.r i.cap i.fs M (.decl d)) :
    renLine i.m M = some (.decl (declIds i.r.names.word i.r.exprs.word d), i.m) := by
  cases M <;> first | exact absurd h (fun e => e) | skip
  rename_i a
  have h' : declIds i.r.names.word i.r.exprs.word d = declIds i.m.names.word i.m.exprs.word a := h
  simp only [renLine, h']

end ConLecheX86.F2.Prove.F1.Gap.PgL
