import ConLecheX86.F2.Prove.F1.PsLines2Nm
import ConLecheX86.F2.Prove.F1.PgViewC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLeche.Frontend (NameRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PgView (LImg LOKc litResOK_of_flags)
open ConLecheX86.F2.Prove.F1.PgView (liftO_flags intern_litFlags intern2_litFlags lineF lineFc)

variable [XHost]

omit [XHost] in
/-- A name line keeps the declarations and the store's two literal flags, and adds a name. -/
theorem nameEntry_view {p p' : PState} {i : Nat} {r : NameRec} (h : nameEntryMkF2 p i r = .ok p') :
    p'.decls = p.decls ∧ (p'.st.natRes = p.st.natRes ∧ p'.st.strRes = p.st.strRes) ∧ 0 < p'.names.size := by
  cases r with
  | str q s =>
    simp only [nameEntryMkF2, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i x hx
    split at h
    · cases h
    rename_i y hy
    cases h
    have h1 := liftO_flags (o := _) (fun ho => by first | exact intern2_litFlags ho | exact intern_litFlags ho) hx
    have h2 := liftO_flags (o := _) (fun ho => by first | exact intern2_litFlags ho | exact intern_litFlags ho) hy
    exact ⟨rfl, ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩, by simp⟩
  | num q k =>
    simp only [nameEntryMkF2, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i y hy
    cases h
    have h2 := liftO_flags (o := _) (fun ho => by first | exact intern2_litFlags ho | exact intern_litFlags ho) hy
    exact ⟨rfl, h2, by simp⟩

/-- **A name line keeps the reader's view** over a string buffer of `cap` bytes. -/
theorem nameKeep_lineFc (cap : Nat) (pre : Array DeclH) : NameKeep ((lineFc cap).view pre) := by
  intro p p' i r wi ⟨⟨hd, hw⟩, hk⟩ he
  obtain ⟨h1, h2, h3⟩ := nameEntry_view he
  exact ⟨⟨h1 ▸ hd, hw.name he⟩, ⟨litResOK_of_flags hk.lit h2.1 h2.2, hk.lr, hk.areas, hk.sbuf, hk.cap28, hk.xle, hk.ord, hk.lw32, h3, hk.ib0, hk.bb64,
    hk.db64, hk.dcap32⟩⟩

end ConLecheX86.F2.Prove.F1.PsLines2
