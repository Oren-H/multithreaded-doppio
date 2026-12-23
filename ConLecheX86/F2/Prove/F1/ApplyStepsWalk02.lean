import ConLecheX86.F2.Prove.F1.ApplyBI
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F1.Apply

theorem exprEntryF2_strVal {p : PState} {i : Nat} {x : String} {hs h : Handle} {st1 st2 : Store}
    (hi : i = p.exprs.size) (hi32 : i < 2 ^ 32)
    (hs1 : p.st.internSC2 x = some (hs, st1)) (hmk : st1.mkStrLit2 hs = some (h, st2)) :
    exprEntryF2 p i (.strVal x) = .ok { p with st := st2, exprs := p.exprs.push h } := by
  subst hi
  have h32 : p.exprs.size < 2 ^ 32 := hi32
  simp only [exprEntryF2, nextId, exprNodeMkF2, liftO, h32, and_self, ite_true, bind, Except.bind, hs1, hmk]
  rfl

theorem nameEntryF2_str {p : PState} {i q : Nat} {x : String} {hs h : Handle} {st1 st2 : Store}
    (hi : i = p.names.size) (hi32 : i < 2 ^ 32) (hq : q < p.names.size)
    (hs1 : p.st.internSC2 x = some (hs, st1)) (hmk : st1.mkNStr2 p.names[q] hs = some (h, st2)) :
    nameEntryMkF2 p i (.str q x) = .ok { p with st := st2, names := p.names.push h } := by
  subst hi
  have h32 : p.names.size < 2 ^ 32 := hi32
  simp only [nameEntryMkF2, nextId, lk, liftO, Array.getElem?_eq_getElem hq, h32, and_self, ite_true, bind,
    Except.bind, hs1, hmk]
  rfl

theorem intern_res {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A chunk maker's intern keeps the store's two literal flags (`intern_res` at `internC2`). -/
theorem intern_resC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem LitResOK.intern {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.intern2 v = some (h, st')) : LitResOK st' lr := by
  obtain ⟨e1, e2⟩ := intern_res hi
  unfold LitResOK at hl ⊢
  rw [e1, e2]; exact hl

/-- A chunk maker's intern keeps `LitResOK` (`LitResOK.intern` at `internC2`). -/
theorem LitResOK.internC2 {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.internC2 v = some (h, st')) : LitResOK st' lr := by
  obtain ⟨e1, e2⟩ := intern_resC2 hi
  unfold LitResOK at hl ⊢
  rw [e1, e2]; exact hl

end ConLecheX86.F2.Prove.F1.Apply
