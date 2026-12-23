import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Compose.Bridge.MakerKnotC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.Compose.Bridge.LeafMakersA
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.LeafMakersA

/-- **The knot monad's intern at a context whose store is the reduction state's** (H2: `Ind.internF2` is the
find-first `intern2`): one run of `internF2 v` is `Store.intern2 v` on `σ.store`, the store put back. -/
theorem intern_at {I : IndCtx RState} (hst : ∀ s, I.store s = s.store)
    (hset : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {v : Node} {h : Handle} {st' : Store}
    (hm : σ.store.intern2 v = some (h, st')) :
    (@Ind.internF2 RState I v) σ = .ok (h, { σ with store := st' }) := by
  simp only [Ind.internF2, getStore, setStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, hst, hset, Pure.pure, StateT.pure, Except.pure, Except.bind]
  rw [hm]
  rfl

/-- **The pad-first intern of the knot monad** at a context whose store is the reduction state's. -/
theorem intern_atC2 {I : IndCtx RState} (hst : ∀ s, I.store s = s.store)
    (hset : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {v : Node} {h : Handle} {st' : Store}
    (hm : σ.store.internC2 v = some (h, st')) :
    (@Ind.internMkF2 RState I v) σ = .ok (h, { σ with store := st' }) := by
  simp only [Ind.internMkF2, getStore, setStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, hst, hset, Pure.pure, StateT.pure, Except.pure, Except.bind]
  rw [hm]
  rfl

theorem liveLs_of_internC2 {st st' : Store} {us : List Handle} {h : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.internC2 (.ls us) = some (h, st')) : ConLecheX86.Prove.F11.Leaf.LiveLs st' h := by
  have hview : st'.viewLs? h = some us := by
    simp only [Store.viewLs?, ConLecheX86.F2.Compose.Bridge.node?_of_intern hwf hi]
  exact ConLecheX86.Link.decodeLs_isSome_of_view hwf' hview

variable [XHost]

end ConLecheX86.F2.Compose.Bridge.LeafMakersA
