import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.Apply

theorem exprEntryF2_app {p : PState} {i f a : Nat} {h : Handle} {st' : Store} (hi : i = p.exprs.size)
    (hi32 : i < 2 ^ 32) (hf : f < p.exprs.size) (ha : a < p.exprs.size)
    (hmk : p.st.mkApp2 p.exprs[f] p.exprs[a] = some (h, st')) :
    exprEntryF2 p i (.app f a) = .ok { p with st := st', exprs := p.exprs.push h } := by
  subst hi
  have h32 : p.exprs.size < 2 ^ 32 := hi32
  simp only [exprEntryF2, nextId, exprNodeMkF2, lk, liftO, Array.getElem?_eq_getElem hf,
    Array.getElem?_eq_getElem ha, h32, and_self, ite_true, bind, Except.bind, hmk]
  rfl

end ConLecheX86.F2.Prove.F1.Apply
