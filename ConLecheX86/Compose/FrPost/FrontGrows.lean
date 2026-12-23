import ConLecheX86.M5.Grows
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Prove.View.InitEnvOK
import ConLecheX86.Prove.View.EntryInit
import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.Prove.F9.IfaceWhole

open Kraken.X64

namespace ConLecheX86.Compose.FrPost.Grows

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.Link.Parse.Grow (Inv applyLineM_grows startM_grows)
open ConLecheX86.Link.Kept (Grows DeclRes LitRes)
open ConLecheX86.Prove.F1.Lines

/-! ## The pure line layer grows the store -/

/-! ## The front's four parse steps -/

/-- **`WkOK` at the front's return**, from `WkOK` at `bi_init`'s end: `Grows.ext` and `WkOK.ext`. -/
theorem wkOK_p3 {stN : Store} {p3 : PState} {wk : Wk} (hg : Grows stN p3.st)
    (h : ConLecheX86.Model.WkOK stN wk) : ConLecheX86.Model.WkOK p3.st wk :=
  ConLecheX86.Link.WkOK.ext hg.ext h

/-- **`hOKW` at the front's return**, from `hOKW` at `bi_init`'s end: `Grows.ext` and `hOKW_ext`. -/
theorem hOKW_p3 {stN : Store} {p3 : PState} {fe : EnvV} {hs : List (BitVec 32)}
    (hg : Grows stN p3.st) (h : ConLecheX86.Prove.View.hOKW fe stN hs) :
    ConLecheX86.Prove.View.hOKW fe p3.st hs :=
  ConLecheX86.Prove.View.hOKW_ext h hg.ext

/-- **The nat-literal flag travels with the parse**: `Kept.Grows`'s `natRes` field is that equality. -/
theorem natRes_p3 {stN : Store} {p3 : PState} (hg : Grows stN p3.st) (h : stN.natRes = false) :
    p3.st.natRes = false := by rw [hg.natRes]; exact h

/-- **The string-literal flag travels with the parse**: `Kept.Grows`'s `strRes` field is that equality. -/
theorem strRes_p3 {stN : Store} {p3 : PState} (hg : Grows stN p3.st) (h : stN.strRes = (false, false)) :
    p3.st.strRes = (false, false) := by rw [hg.strRes]; exact h

theorem node?_of_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} {v : Node}
    (hv : st.node? h = some v) : st'.node? h = some v := by
  unfold Store.node? at hv ⊢
  cases he : st.nodes[h]? with
  | none => rw [he] at hv; cases hv
  | some ent => rw [he] at hv; rw [hx.nodes h ent he]; exact hv

/-- **The three node facts of the entry travel with the parse**: `node?_of_ext` at `Kept.Grows`'s `ext` field,
in the shape `wholeRep_entry_of_store` asks for (`hbools`). -/
theorem bools_p3 {stN : Store} {p3 : PState} {wk : Wk} {bt bf : BitVec 64} (hg : Grows stN p3.st)
    (h : ∃ nil : Handle, stN.node? nil = some (.ls []) ∧
      stN.node? bt.toNat = some (.e (.const ((EnvV.ofT EnvT.empty wk).wk.get .boolTrueName) nil)) ∧
      stN.node? bf.toNat = some (.e (.const ((EnvV.ofT EnvT.empty wk).wk.get .boolFalseName) nil))) :
    ∃ nil : Handle, p3.st.node? nil = some (.ls []) ∧
      p3.st.node? bt.toNat = some (.e (.const ((EnvV.ofT EnvT.empty wk).wk.get .boolTrueName) nil)) ∧
      p3.st.node? bf.toNat = some (.e (.const ((EnvV.ofT EnvT.empty wk).wk.get .boolFalseName) nil)) := by
  obtain ⟨nil, h1, h2, h3⟩ := h
  exact ⟨nil, node?_of_ext hg.ext h1, node?_of_ext hg.ext h2, node?_of_ext hg.ext h3⟩

end ConLecheX86.Compose.FrPost.Grows
