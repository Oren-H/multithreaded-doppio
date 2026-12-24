import ConLecheX86.Plain.F2.Prove.F1.PsLines2Mem
import ConLecheX86.F2.Prove.F1.PgView

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLeche.Frontend (ExprRec LineRec lineRecord NameRec LevelRec)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

/-- What a line does to a map: nothing, or one entry behind the old ones. -/
def Ext (a b : Array Handle) : Prop := b = a ∨ ∃ h, b = a.push h

theorem Ext.size {a b : Array Handle} (h : Ext a b) : a.size ≤ b.size ∧ b.size ≤ a.size + 1 := by
  rcases h with rfl | ⟨x, rfl⟩
  · omega
  · simp

theorem Ext.get {a b : Array Handle} (h : Ext a b) {i : Nat} (hi : i < a.size) : ∃ hb : i < b.size, b[i] = a[i] := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact ⟨hi, rfl⟩
  · exact ⟨by simp; omega, by rw [Array.getElem_push_lt hi]⟩

theorem ok_of_bind {α β : Type} {x : Except Exit α} {f : α → Except Exit β} {b : β} (h : x.bind f = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem nameEntry_ext {p p' : PState} {i : Nat} {r : NameRec} (h : nameEntryMkF2 p i r = .ok p') :
    Ext p.names p'.names ∧ p'.exprs = p.exprs := by
  cases r with
  | str q s =>
    simp only [nameEntryMkF2, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    exact ⟨Or.inr ⟨_, rfl⟩, rfl⟩
  | num q k =>
    simp only [nameEntryMkF2, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    exact ⟨Or.inr ⟨_, rfl⟩, rfl⟩

theorem levelEntry_same {p p' : PState} {i : Nat} {r : LevelRec} (h : levelEntryF2 p i r = .ok p') :
    p'.names = p.names ∧ p'.exprs = p.exprs := by
  unfold levelEntryF2 at h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  cases r <;> simp only at h <;> obtain ⟨_, -, h⟩ := ok_of_bind h <;>
    first
    | (obtain ⟨⟨hh, st₁⟩, he, h⟩ := ok_of_bind h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, h⟩ := ok_of_bind h; obtain ⟨⟨hh, st₁⟩, he, h⟩ := ok_of_bind h; cases h; exact ⟨rfl, rfl⟩)

theorem exprEntry_ext {p p' : PState} {i : Nat} {r : ExprRec} (h : exprEntryF2 p i r = .ok p') :
    p'.names = p.names ∧ Ext p.exprs p'.exprs := by
  simp only [exprEntryF2, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, Or.inr ⟨_, rfl⟩⟩

/-- **A line adds at most one name and at most one expression, behind the old ones.** -/
theorem lineStep_ext {room : Room} {p p' : PState} {l : List UInt8} (h : lineStep room p l = .ok p') :
    Ext p.names p'.names ∧ Ext p.exprs p'.exprs := by
  unfold lineStep at h
  cases hr : lineRecord l with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    replace h : applyLineMF2 room p r 1 = .ok p' := h
    unfold applyLineMF2 at h
    by_cases hpl : r.placed (1 == 0) = true
    · rw [ite_eq_left hpl] at h
      cases r with
      | header => cases h; exact ⟨Or.inl rfl, Or.inl rfl⟩
      | name i x => exact ⟨(nameEntry_ext h).1, Or.inl (nameEntry_ext h).2⟩
      | level i x => exact ⟨Or.inl (levelEntry_same h).1, Or.inl (levelEntry_same h).2⟩
      | expr i x => exact ⟨Or.inl (exprEntry_ext h).1, (exprEntry_ext h).2⟩
      | decl d =>
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · split at h
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
            subst h
            exact ⟨Or.inl rfl, Or.inl rfl⟩
          · cases h
    · rw [ite_eq_right (by simpa using hpl)] at h
      cases h

/-- Old ids keep their handles in the memory's maps. -/
theorem MapOK.keep {a b : Array Handle} {m m' : MapImg} {n n' cap cap' : Nat} (h : MapOK a m n cap) (h' : MapOK b m' n' cap')
    (he : Ext a b) {i : Nat} (hi : i < a.size) : m'.cells.getD i 0#32 = m.cells.getD i 0#32 := by
  obtain ⟨hb, e⟩ := he.get hi
  apply BitVec.eq_of_toNat_eq
  rw [h'.cell i hb, h.cell i hi, e]

/-- **The reader's state behind a line of the general reader**, but for the names: the tables stay. -/
theorem RdSt.tabs {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} (hLG : LGKeep LG) {room : Room} {p p' : PState} {l : List UInt8}
    {q q' : PImg V (withTab W)} {g : Rd} (hs : lineStep room p l = .ok p') (hq : POK V (withTab W) p q) (hq' : POK V (withTab W) p' q')
    (h : RdSt LG p q.ids g) :
    Tab (NumGood p'.exprs.size (exAt q'.ids)) 12 g.kn g.vn ∧ Tab (NumGood p'.names.size (nmAt q'.ids)) 10 g.km g.vm ∧ Tab (LG p') 10 g.kl g.vl := by
  obtain ⟨hn, he⟩ := lineStep_ext hs
  refine ⟨h.num.mono fun t v n hg => hg.mono he.size.1 fun i hi => ?_, h.nam.mono fun t v n hg => hg.mono hn.size.1 fun i hi => ?_,
    h.lst.mono (hLG (POK.inv hq) hs)⟩
  · exact MapOK.keep hq.1.ex hq'.1.ex he hi
  · exact MapOK.keep hq.1.nm hq'.1.nm hn hi

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
