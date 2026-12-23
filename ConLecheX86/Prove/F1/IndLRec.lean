import ConLecheX86.Prove.F1.ObjView

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

/-- **LREC's eight words `lr` and the cells `c` stand for the inductive record `d`.** -/
def IndLRec (lr : List (BitVec 64)) (c : Cells) (d : DeclRec) : Prop :=
  ∃ ts cs rs, d = .ind ts cs rs ∧ lr.length = 8 ∧ lr.getD 0 0#64 = 22#64 ∧ lr.getD 1 0#64 = 0#64 ∧
    (∃ ot, ListIn c.IA.b c.IA.n 20 (lr.getD 2 0#64) (lr.getD 3 0#64) ot ∧ wn lr 3 = ts.length ∧
      ∀ i (hi : i < ts.length), TyBlk c.LA c.IA (ot + 20 * i) ts[i]) ∧
    (∃ oc, ListIn c.IA.b c.IA.n 10 (lr.getD 4 0#64) (lr.getD 5 0#64) oc ∧ wn lr 5 = cs.length ∧
      ∀ i (hi : i < cs.length), CtBlk c.LA c.IA (oc + 10 * i) cs[i]) ∧
    (∃ or, ListIn c.IA.b c.IA.n 15 (lr.getD 6 0#64) (lr.getD 7 0#64) or ∧ wn lr 7 = rs.length ∧
      ∀ i (hi : i < rs.length), RcBlk c.LA c.IA c.RA (or + 15 * i) rs[i])

/-- `IndLRec`'s unfolding (made here, in the defining module; users rewrite with it). -/
theorem IndLRec_def (lr : List (BitVec 64)) (c : Cells) (d : DeclRec) :
    IndLRec lr c d = ∃ ts cs rs, d = .ind ts cs rs ∧ lr.length = 8 ∧ lr.getD 0 0#64 = 22#64 ∧ lr.getD 1 0#64 = 0#64 ∧
    (∃ ot, ListIn c.IA.b c.IA.n 20 (lr.getD 2 0#64) (lr.getD 3 0#64) ot ∧ wn lr 3 = ts.length ∧
      ∀ i (hi : i < ts.length), TyBlk c.LA c.IA (ot + 20 * i) ts[i]) ∧
    (∃ oc, ListIn c.IA.b c.IA.n 10 (lr.getD 4 0#64) (lr.getD 5 0#64) oc ∧ wn lr 5 = cs.length ∧
      ∀ i (hi : i < cs.length), CtBlk c.LA c.IA (oc + 10 * i) cs[i]) ∧
    (∃ or, ListIn c.IA.b c.IA.n 15 (lr.getD 6 0#64) (lr.getD 7 0#64) or ∧ wn lr 7 = rs.length ∧
      ∀ i (hi : i < rs.length), RcBlk c.LA c.IA c.RA (or + 15 * i) rs[i]) := by
  rw [IndLRec]

/-- con-leche's `decodeInductive` gives only inductive records. -/
theorem decodeInductive_ind {v : Json} {d : DeclRec} (h : decodeInductive v = .ok d) :
    ∃ ts cs rs, d = .ind ts cs rs := by
  unfold decodeInductive decodeObject at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨_, _, _, rfl⟩
  · cases h

end ConLecheX86.Prove.F1.Obj
