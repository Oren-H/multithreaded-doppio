import ConLecheX86.F2.Prove.F1.OwnRec
import ConLecheX86.F2.M4a.FrontPacked

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F1.Decl (DeclImg BlkKeep setRec)

namespace ConLecheX86.F2.Prove.F1.Masks

variable {st st' : Store}

/-- **A chain of interns extends a store whose nodes lie below its top.** -/
theorem interns_ext (hl : InternsMkF2 st st') : st.NodesBelow2 → st'.NodesBelow2 ∧ Ext st st' := by
  have new : ∀ {s : Store} (v : Node), s.NodesBelow2 → Ext s (ConLecheX86.Link.addNode2 s v) := fun {s} v hb => by
    have hpl := top_le_place s.top v
    refine ⟨fun g ent he => ?_, Nat.le_trans hpl (Nat.le_add_right _ _), rfl, rfl⟩
    have hne : placeU s.top v ≠ g := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos ent.node)) (hb g ent he)) hpl)
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right hne, he]
  induction hl with
  | refl => exact fun hb => ⟨hb, Ext.refl _⟩
  | step hi _ ih =>
    intro hb
    obtain ⟨h1, h2⟩ := ih (hb.intern2 hi)
    refine ⟨h1, Ext.trans ?_ h2⟩
    rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact Ext.refl _
    · exact new _ hb
  | stepC hi _ ih =>
    intro hb
    obtain ⟨h1, h2⟩ := ih (hb.internC2 hi)
    refine ⟨h1, Ext.trans ?_ h2⟩
    rcases internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
    · exact Ext.refl _
    · rw [hitSt_eq]; split
      · exact Ext.refl _
      · exact padTop2_ext _ _
    · exact new _ hb

/-- **What the reader's loop says of DECL's names bits.** -/
def OwnL (st : Store) (d : DeclImg) : Prop := st.NodesBelow2 ∧ OwnW st d

/-- **A line that makes nodes keeps it.** -/
theorem OwnL.line {d : DeclImg} (h : OwnL st d) (hl : InternsMkF2 st st') : OwnL st' d :=
  ⟨(interns_ext hl h.1).1, h.2.grows (interns_ext hl h.1).2⟩

/-- An expression line. -/
theorem OwnL.expr {d : DeclImg} {p p' : Parse.PState} {i : Nat} {r : ConLeche.Frontend.ExprRec} (h : OwnL p.st d) (he : Parse.exprEntryF2 p i r = .ok p') : OwnL p'.st d :=
  h.line (ConLecheX86.Link.Parse.exprEntry_internsMkF2 he)

/-- A name line. -/
theorem OwnL.name {d : DeclImg} {p p' : Parse.PState} {i : Nat} {r : ConLeche.Frontend.NameRec} (h : OwnL p.st d) (he : Parse.nameEntryMkF2 p i r = .ok p') : OwnL p'.st d :=
  h.line (ConLecheX86.Link.Parse.nameEntry_internsMkF2 he)

/-- A level line. -/
theorem OwnL.level {d : DeclImg} {p p' : Parse.PState} {i : Nat} {r : ConLeche.Frontend.LevelRec} (h : OwnL p.st d) (he : Parse.levelEntryF2 p i r = .ok p') : OwnL p'.st d :=
  h.line (ConLecheX86.Link.Parse.levelEntry_internsMkF2 he)

/-- The start of a stream over a store. -/
theorem OwnL.startM {d : DeclImg} {st : Store} {p : Parse.PState} (h : OwnL st d) (he : Parse.startMF2 st = .ok p) : OwnL p.st d :=
  h.line (ConLecheX86.Link.Parse.startM_internsMkF2 he)

/-- No record yet. -/
theorem OwnL.start {d : DeclImg} (hwf : st.WF2) (h : d.n = 0) : OwnL st d := ⟨hwf.nodesBelow2, .empty h⟩

end ConLecheX86.F2.Prove.F1.Masks
