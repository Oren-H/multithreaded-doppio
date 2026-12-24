import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.View ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.MakerKnot

theorem intern_at {I : IndCtx RState} (hst : ∀ s, I.store s = s.store)
    (hset : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {v : Node} {h : Handle} {st' : Store}
    (hc : v.chunk2 = false) (hm : σ.store.intern2 v = some (h, st')) :
    (@internF2 RState I v) σ = .ok (h, { σ with store := st' }) := by
  simp only [internF2, getStore, setStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, hst, hset, Pure.pure, StateT.pure, Except.pure, Except.bind]
  first
    | (rw [Store.internC2_fixed hc, hm]; rfl)
    | (rw [hm]; rfl)

/-- The block's maker of a variable at a context whose store is the reduction state's. -/
theorem fvar_at {I : IndCtx RState} (hst : ∀ s, I.store s = s.store)
    (hset : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {i : Nat} {ty h : Handle} {st' : Store}
    (hm : σ.store.mkFVar2 i ty = some (h, st')) :
    (@internFVarEF2 RState I i ty) σ = .ok (h, { σ with store := st' }) := by
  simp only [internFVarEF2, getStore, setStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, hst, hset, Pure.pure, StateT.pure, Except.pure, Except.bind]
  rw [hm]; rfl

variable [XHost]

end ConLecheX86.F2.Compose.Bridge.MakerKnot

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
