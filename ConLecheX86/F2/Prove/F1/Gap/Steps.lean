import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.F2.Store.Link2

open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.F2.Prove.F1.IdTail

namespace ConLecheX86.F2.Prove.F1.Gap

theorem renLine_name {m : RenMap} {i : Nat} (h : m.names.free i = true) (r : NameRec) :
    renLine m (.name i r) = some (.name m.names.next (nameIds m.names.word r), ren .name m i) := by
  simp only [renLine, h, ite_true, ren]

theorem renLine_level {m : RenMap} {i : Nat} (h : m.levels.free i = true) (r : LevelRec) :
    renLine m (.level i r) = some (.level m.levels.next (levelIds m.names.word m.levels.word r), ren .level m i) := by
  simp only [renLine, h, ite_true, ren]

theorem renLine_expr {m : RenMap} {i : Nat} (h : m.exprs.free i = true) (r : ExprRec) :
    renLine m (.expr i r) = some (.expr m.exprs.next (exprIds m.names.word m.levels.word m.exprs.word r), ren .expr m i) := by
  simp only [renLine, h, ite_true, ren]

variable {p : PState} {st' : Store} {h : Handle} {j a b u v : Nat}

theorem entry_lsucc (hn : nextId p.levels j = .ok ()) (hu : lk p.levels u = .ok a) (hm : p.st.mkLSucc2 a = some (h, st')) : levelEntryF2 p j (.succ u) = .ok (push .level p st' h) := by
  simp only [levelEntryF2, hn, hu, liftO, hm, bind, Except.bind]; rfl

theorem entry_lmax (hn : nextId p.levels j = .ok ()) (hu : lk p.levels u = .ok a) (hv : lk p.levels v = .ok b) (hm : p.st.mkLMax2 a b = some (h, st')) :
    levelEntryF2 p j (.max u v) = .ok (push .level p st' h) := by
  simp only [levelEntryF2, hn, hu, hv, liftO, hm, bind, Except.bind]; rfl

theorem entry_limax (hn : nextId p.levels j = .ok ()) (hu : lk p.levels u = .ok a) (hv : lk p.levels v = .ok b) (hm : p.st.mkLIMax2 a b = some (h, st')) :
    levelEntryF2 p j (.imax u v) = .ok (push .level p st' h) := by
  simp only [levelEntryF2, hn, hu, hv, liftO, hm, bind, Except.bind]; rfl

theorem entry_lparam (hn : nextId p.levels j = .ok ()) (hu : lk p.names u = .ok a) (hm : p.st.mkLParam2 a = some (h, st')) : levelEntryF2 p j (.param u) = .ok (push .level p st' h) := by
  simp only [levelEntryF2, hn, hu, liftO, hm, bind, Except.bind]; rfl

theorem entry_sort (hn : nextId p.exprs j = .ok ()) (hu : lk p.levels u = .ok a) (hm : p.st.mkSort2 a = some (h, st')) : exprEntryF2 p j (.sort u) = .ok (push .expr p st' h) := by
  simp only [exprEntryF2, exprNodeMkF2, hn, hu, liftO, hm, bind, Except.bind]; rfl

theorem entry_nnum (hn : nextId p.names j = .ok ()) (hu : lk p.names u = .ok a) (hm : p.st.mkNNum2 a v = some (h, st')) : nameEntryMkF2 p j (.num u v) = .ok (push .name p st' h) := by
  simp only [nameEntryMkF2, hn, hu, liftO, hm, bind, Except.bind]; rfl

theorem entry_nstr {x : String} {st1 : Store} {hs : Handle} (hn : nextId p.names j = .ok ()) (hu : lk p.names u = .ok a) (h1 : p.st.internSC2 x = some (hs, st1))
    (hm : st1.mkNStr2 a hs = some (h, st')) : nameEntryMkF2 p j (.str u x) = .ok (push .name p st' h) := by
  simp only [nameEntryMkF2, hn, hu, liftO, h1, hm, bind, Except.bind]; rfl

end ConLecheX86.F2.Prove.F1.Gap
