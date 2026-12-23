import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.M4a.Arms
import ConLecheX86.M4a.QuotGrows
import ConLecheX86.M1.LinkIntern
import ConLecheX86.F2.Store.Store2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer CW)

namespace ConLecheX86.F2.Compose.OuterAll

variable {L2 : ConLecheX86.Model.Lim2}

/-- **A step that only grows the store and keeps the pins.** -/
def PinsSame (σ σ' : St L2) : Prop :=
  Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl

/-- **An install** (`installH`) grows the store and keeps the pins. -/
theorem installH_same {σ σ' : St L2} {c : CInfoH} (hi : installH (CW L2) c σ = .ok ((), σ')) :
    PinsSame σ σ' := by
  simp only [installH, Except.ok.injEq, Prod.mk.injEq, true_and] at hi
  subst hi
  refine ⟨?_, rfl, rfl, rfl⟩
  show Store.Ext σ.core.store (if _ then _ else _)
  split
  · exact (ConLecheX86.Link.setDecl_ext _ _ _).1.trans (ConLecheX86.Link.setLitRes_ext _ _ _).1
  · exact (ConLecheX86.Link.setDecl_ext _ _ _).1

/-- **`quotAtHF2` then `installBasisH`** (the install of a pinned quotient record) grows the store and keeps the
pins. -/
theorem installQuot_same {σ σ' : St L2} {q : QuotKind} {cv : CValH} {c : CInfoH} {st1 : Store}
    (hw : σ.rs.store.WF) (hq : quotAtHF2 σ.rs.store q cv = some (c, st1))
    (hi : installBasisH (CW L2) c { σ with core := (CW L2).withStore σ.core st1 } = .ok ((), σ')) :
    PinsSame σ σ' := by
  have hx1 : Store.Ext σ.rs.store st1 := (ConLecheX86.Link.quotAtH_growsF2 hw hq).ext
  simp only [installBasisH] at hi
  split at hi
  · cases hi
  · obtain ⟨hx2, hp, hv, hl⟩ := installH_same hi
    exact ⟨hx1.trans hx2, hp, hv, hl⟩

variable [XHost]

/-- **A part is kept across every step related by `R`.** -/
def KeepAcross (O : Outer L2) (R : St L2 → St L2 → Prop) : Prop :=
  ∀ (S B : BitVec 64) (σ σ' : St L2) (o : O.O), R σ σ' →
    ∃ o' : O.O, O.grows σ o σ' o' ∧ (O.cells S B σ o ⊢ O.cells S B σ' o')

theorem prod_keep {A B : Outer L2} {R : St L2 → St L2 → Prop} (hA : KeepAcross A R) (hB : KeepAcross B R) :
    KeepAcross (prod A B) R := by
  intro S B' σ σ' o hr
  obtain ⟨o1, g1, e1⟩ := hA S B' σ σ' o.1 hr
  obtain ⟨o2, g2, e2⟩ := hB S B' σ σ' o.2 hr
  exact ⟨(o1, o2), And.intro g1 g2, sepConj_mono e1 e2⟩

end ConLecheX86.F2.Compose.OuterAll
