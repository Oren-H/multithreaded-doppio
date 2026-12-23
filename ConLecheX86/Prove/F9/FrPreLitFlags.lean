import ConLecheX86.M6.BiRun
import ConLecheX86.Prove.F9.FrPreLCells

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F1.PgView (LOK intern_litFlags startM_litFlags)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.FrPreLCells (wiOf lok_wiOf)

namespace ConLecheX86.Prove.F9.FrPreLitFlags

/-- The store `st'` has the two literal flags of `st`. -/
def FK (st st' : Store) : Prop := st'.natRes = st.natRes ∧ st'.strRes = st.strRes

theorem FK.trans {a b c : Store} (h1 : FK a b) (h2 : FK b c) : FK a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem put_ok {r r' : BiSt} {x : Option (Handle × Store)} {f : Handle × Store → BiSt}
    (hf : ∀ p, (f p).st = p.2) (hx : ∀ h st', x = some (h, st') → FK r.st st')
    (h : x.map f = some r') : FK r.st r'.st := by
  cases hx' : x with
  | none => rw [hx'] at h; cases h
  | some p =>
    rw [hx'] at h
    cases h
    obtain ⟨h0, st0⟩ := p
    rw [hf]
    exact hx h0 st0 hx'

theorem bind_ok {α : Type} {r r' : BiSt} {o : Option α} {f : α → Option BiSt}
    (h : (o >>= f) = some r') (hf : ∀ a, f a = some r' → FK r.st r'.st) : FK r.st r'.st := by
  cases ho : o with
  | none => rw [ho] at h; cases h
  | some a => rw [ho] at h; exact hf a h

/-- **The zero literal word stands for a store with both flags false.** -/
theorem litResOK_zero {st : Store} (hn : st.natRes = false) (hs : st.strRes = (false, false)) : LitResOK st 0#64 := by
  have e0 : ConLecheX86.Prove.Store.fld 0#64 0 1 = 0 := by decide
  have e1 : ConLecheX86.Prove.Store.fld 0#64 1 1 = 0 := by decide
  unfold LitResOK
  rw [e0, e1, hn, hs]
  exact ⟨by decide, by decide⟩

end ConLecheX86.Prove.F9.FrPreLitFlags
