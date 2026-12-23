import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLeche.Frontend (LevelRec)

namespace ConLecheX86.F2.Prove.F1.Apply

theorem levelEntry_max {p : PState} {i u v : Nat} {h : Handle} {st' : Store} (hi : i = p.levels.size)
    (hi32 : i < 2 ^ 32) (hu : u < p.levels.size) (hv : v < p.levels.size)
    (hmk : p.st.mkLMax2 p.levels[u] p.levels[v] = some (h, st')) :
    levelEntryF2 p i (.max u v) = .ok { p with st := st', levels := p.levels.push h } := by
  subst hi
  have h32 : p.levels.size < 2 ^ 32 := hi32
  simp only [levelEntryF2, nextId, lk, liftO, Array.getElem?_eq_getElem hu, Array.getElem?_eq_getElem hv, h32,
    and_self, ite_true, bind, Except.bind, hmk]
  rfl

end ConLecheX86.F2.Prove.F1.Apply
