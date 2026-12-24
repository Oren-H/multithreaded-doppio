import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Store.AccGrow

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins

/-! ## The store after an intern -/

/-- An intern only grows the store. -/
theorem intern_ext {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern v = some (h, st')) : Store.Ext st st' := by
  rcases ConLecheX86.Link.intern_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact ConLecheX86.Link.addNode_ext hwf v

/-- An intern keeps the declaration words and the two literal flags. -/
theorem intern_decl {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases ConLecheX86.Link.intern_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- `DeclLive` stands when the declaration words stay and the top grows. -/
theorem DeclLive.of_ext {st st' : Store} (hl : DeclLive st) (hd : st'.decl = st.decl) (ht : st.top ≤ st'.top) :
    DeclLive st' := by
  intro h hh
  have hh' : st.declOf h ≠ 0 := by
    unfold Store.declOf at hh ⊢
    rw [hd] at hh
    exact hh
  exact Nat.lt_of_lt_of_le (hl h hh') ht

/-! ## Name nodes -/

theorem node_of_viewN {st : Store} {h : Handle} {w : NodeN} (hv : st.viewN? h = some w) :
    st.node? h = some (.n w) := by
  unfold Store.viewN? at hv
  split at hv
  · rename_i v hn
    cases hv
    exact hn
  · cases hv

theorem viewN_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) :
    ∃ w, st.viewN? h = some w := by
  cases hv : st.viewN? h with
  | none =>
    have h0 : st.decodeN h = none := by rw [Store.decodeN.eq_def, hv]
    rw [h0] at hd
    cases hd
  | some w => exact ⟨w, rfl⟩

/-- A live node of a well-formed store lies inside `[1, top)`. -/
theorem node_span {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) :
    1 ≤ h ∧ h + v.words ≤ st.top := by
  unfold Store.node? at hn
  obtain ⟨ent, hent, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact hwf.span h ent hent

/-- A name that decodes is a live node of at least 3 words: its declaration word lies below the top. -/
theorem name_word_lt {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeN h).isSome = true) :
    h + 2 < st.top := by
  obtain ⟨w, hw⟩ := viewN_of_decodeN hd
  have hs := (node_span hwf (node_of_viewN hw)).2
  have h3 : 3 ≤ (Node.n w).words := by cases w <;> simp [Node.words]
  simp only [Handle] at *
  omega

/-! ## The declaration words -/

/-! ## The handles of the blob's table -/

/-! ## The lifts -/

variable [XHost]

/-- **What an arm holds of the whole store after a maker made a node** (store `st` to `st'`, image `w` to `w'`):
`w'` stands for `st'` (four views, the inline handles), the literal word and the declaration words still stand,
the image grew, its bytes may be accessed at `B` / `S`, the store grew. -/
def WholeNext (st st' : Store) (w w' : WholeImg) (anonH lzH : Handle) (e : Env) (B S : BitVec 64) : Prop :=
  StoreOK st' w' anonH lzH ∧ StoreEnvOK st' w' e ∧ WGrow w w' ∧ WholeAcc B S w' ∧ Store.Ext st st'

end ConLecheX86.Prove.Pins
