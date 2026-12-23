import ConLecheX86.Prove.PinsC16.ReadSpec
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Pins.MkWhole

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins

/-! ## The store after an intern -/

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

theorem TabDec.ext {st st' : Store} {tab : Array HVal} (ht : TabDec st tab) (hx : Store.Ext st st') :
    TabDec st' tab := by
  intro j hj
  have := ht j hj
  revert this
  cases tab[j] with
  | n h => exact ConLecheX86.Link.isSome_decodeN_ext hx
  | l h => exact ConLecheX86.Link.isSome_decodeL_ext hx
  | e h => exact ConLecheX86.Link.isSome_decodeE_ext hx

theorem TabDec.eDec {st : Store} {tab : Array HVal} (ht : TabDec st tab) {r : PRef} {h : Handle}
    (hg : getEH tab r = some h) : (st.decodeE h).isSome = true := by
  cases r with
  | idx i =>
    simp only [ConLecheX86.Model.Pins.getEH] at hg
    split at hg
    · rename_i x hx
      cases hg
      obtain ⟨hi, hx'⟩ := Array.getElem?_eq_some_iff.mp hx
      have := ht i hi
      rw [hx'] at this
      exact this
    · cases hg
  | anon => simp [ConLecheX86.Model.Pins.getEH] at hg
  | lzero => simp [ConLecheX86.Model.Pins.getEH] at hg

theorem TabDec.lDec {st : Store} {tab : Array HVal} {anonH lzH : Handle} (ht : TabDec st tab)
    (hin : ConLecheX86.Link.InlineOK st anonH lzH) {r : PRef} {h : Handle}
    (hg : getLH lzH tab r = some h) : (st.decodeL h).isSome = true := by
  cases r with
  | idx i =>
    simp only [ConLecheX86.Model.Pins.getLH] at hg
    split at hg
    · rename_i x hx
      cases hg
      obtain ⟨hi, hx'⟩ := Array.getElem?_eq_some_iff.mp hx
      have := ht i hi
      rw [hx'] at this
      exact this
    · cases hg
  | anon => simp [ConLecheX86.Model.Pins.getLH] at hg
  | lzero =>
    simp only [ConLecheX86.Model.Pins.getLH, Option.some.injEq] at hg
    subst hg
    rw [hin.lzero]
    rfl

theorem TabDec.nDec {st : Store} {tab : Array HVal} {anonH lzH : Handle} (ht : TabDec st tab)
    (hin : ConLecheX86.Link.InlineOK st anonH lzH) {r : PRef} {h : Handle}
    (hg : getNH anonH tab r = some h) : (st.decodeN h).isSome = true := by
  cases r with
  | idx i =>
    simp only [ConLecheX86.Model.Pins.getNH] at hg
    split at hg
    · rename_i x hx
      cases hg
      obtain ⟨hi, hx'⟩ := Array.getElem?_eq_some_iff.mp hx
      have := ht i hi
      rw [hx'] at this
      exact this
    · cases hg
  | anon =>
    simp only [ConLecheX86.Model.Pins.getNH, Option.some.injEq] at hg
    subst hg
    rw [hin.anon]
    rfl
  | lzero => simp [ConLecheX86.Model.Pins.getNH] at hg

/-! ## The lifts -/

variable [XHost]

end ConLecheX86.Prove.PinsC16
