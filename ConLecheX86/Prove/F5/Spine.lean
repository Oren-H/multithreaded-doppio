import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F5.Spine

/-! ## The code -/

/-! The same code, one definition per block (the loop layer's form). -/

/-! ## The store: a live expression node, its tag byte, the fields of an app node -/

theorem node_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st.node? h = some (.e v) := by
  unfold Store.viewE? at hv
  split at hv
  · rename_i w hw; cases hv; exact hw
  · cases hv

theorem viewE_of_node {st : Store} {h : Handle} {v : NodeE} (hv : st.node? h = some (.e v)) :
    st.viewE? h = some v := by
  unfold Store.viewE?; rw [hv]

/-- A live expression node: its header's tag, its fields, its place in the arena. -/
theorem live_facts {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    fld (img.ws.getD h 0) 0 8 = tagOf (.e v) ∧ FieldsOK img.ws h (.e v) ∧ 1 ≤ h ∧
      h + 2 ≤ img.ws.length ∧ h < 2 ^ 32 := by
  have hn := node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨hH, hF⟩ := hok.arena.node h ent hent
  have h1 := hok.wf.span h ent hent
  have h2 := two_le_words ent.node
  have h3 := hok.wf.top_le
  have h4 := hok.wf.cap_le
  have h5 := hok.arena.len
  rw [hev] at hH hF h2 h1
  refine ⟨hH.tag, hF, h1.1, ?_, ?_⟩ <;> simp only [Handle] at h1 ⊢ <;> omega

theorem tag_app_iff (v : NodeE) : tagOf (.e v) = 5 ↔ ∃ f a, v = .app f a := by
  cases v <;> simp [tagOf]

/-- The children of a live app node: below it, live. -/
theorem app_kids {st : Store} (hwf : st.WF) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    f < h ∧ a < h ∧ (st.viewE? f).isSome ∧ (st.viewE? a).isSome := by
  have hn := node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  split at hE
  · split at hE
    · obtain ⟨F, A, hF, hA, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
      have hf' : (st.decodeE f).isSome := by rw [hF]; rfl
      have ha' : (st.decodeE a).isSome := by rw [hA]; rfl
      obtain ⟨wf, hwf'⟩ := live_of_decodeE hf'
      obtain ⟨wa, hwa'⟩ := live_of_decodeE ha'
      refine ⟨‹_›, ‹_›, ?_, ?_⟩
      · rw [viewE_of_node hwf']; rfl
      · rw [viewE_of_node hwa']; rfl
    · cases hE
  · cases hE

/-! ## The spine readers, one step -/

theorem numArgsS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (n : Nat) : Red.numArgsS st h n = Red.numArgsS st f (n + 1) := by
  rw [Red.numArgsS, hv]; simp only [hf, ite_true]

theorem numArgsS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) (n : Nat) : Red.numArgsS st h n = some n := by
  rw [Red.numArgsS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

theorem appFnS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h) :
    Red.appFnS st h = Red.appFnS st f := by
  rw [Red.appFnS, hv]; simp only [hf, ite_true]

theorem appFnS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : Red.appFnS st h = some h := by
  rw [Red.appFnS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

theorem appArgsAccS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (acc : List Handle) : Red.appArgsAccS st h acc = Red.appArgsAccS st f (a :: acc) := by
  rw [Red.appArgsAccS, hv]; simp only [hf, ite_true]

theorem appArgsAccS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) (acc : List Handle) : Red.appArgsAccS st h acc = some acc := by
  rw [Red.appArgsAccS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

/-! ## Word indices and values in the forms the stepper leaves -/

theorem idx0 {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < 2 ^ 32) : (r * 8#64).toNat / 8 = c := by
  rw [BitVec.toNat_mul, hr, BitVec.toNat_ofNat]; omega

theorem idx1 {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < 2 ^ 32) :
    (r * 8#64 + 8#64).toNat / 8 = c + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, hr, BitVec.toNat_ofNat]; omega

theorem tag_byte (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = ConLecheX86.Prove.Store.fld w 0 8 := by
  simp [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth]

theorem lo32_pack {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (pack f a))).toNat = f := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, pack_toNat hf ha]; omega

/-! ## The count of a spine, by cases -/

theorem numArgsS_shift {st : Store} : ∀ (h n : Nat),
    Red.numArgsS st h n = (Red.numArgsS st h 0).map (· + n) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n
    cases hv : st.viewE? h with
    | none =>
      have e : ∀ m, Red.numArgsS st h m = none := fun m => by rw [Red.numArgsS, hv]
      rw [e, e]; rfl
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [numArgsS_app hv hf, numArgsS_app hv hf, ih f hf (n + 1), ih f hf (0 + 1), Option.map_map]
          congr 1
          funext y
          simp only [Function.comp]
          omega
        · have e : ∀ m, Red.numArgsS st h m = none := fun m => by rw [Red.numArgsS, hv]; simp [hf]
          rw [e, e]; rfl
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [numArgsS_other hv hna, numArgsS_other hv hna]
        simp

theorem numArgsS_cases {st : Store} {h j : Nat} (hj : Red.numArgsS st h 0 = some j) :
    (∃ v, st.viewE? h = some v ∧ (∀ f a, v ≠ .app f a) ∧ j = 0) ∨
    (∃ f a : Nat, st.viewE? h = some (.app f a) ∧ f < h ∧ 1 ≤ j ∧ Red.numArgsS st f 0 = some (j - 1)) := by
  cases hv : st.viewE? h with
  | none => rw [Red.numArgsS, hv] at hj; cases hj
  | some v =>
    by_cases hav : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := hav
      by_cases hf : f < h
      · rw [numArgsS_app hv hf, numArgsS_shift] at hj
        obtain ⟨j', hj', hjj⟩ := Option.map_eq_some_iff.mp hj
        refine Or.inr ⟨f, a, rfl, hf, by omega, ?_⟩
        rw [hj']
        congr 1
        omega
      · rw [Red.numArgsS, hv] at hj
        simp [hf] at hj
    · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
      rw [numArgsS_other hv hna] at hj
      exact Or.inl ⟨v, rfl, hna, (Option.some.inj hj).symm⟩

/-! ## The buffer of `spine_fill`, cell by cell -/

theorem set_mid {α : Type} (l sufm : List α) (y v : α) : (l ++ y :: sufm).set l.length v = l ++ v :: sufm := by
  simp

theorem hi32_pack {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    BitVec.setWidth 32 (pack f a >>> 32) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, pack_toNat hf ha, BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem sub1_toNat {r : BitVec 64} {j : Nat} (hr : r.toNat = j) (h1 : 1 ≤ j) : (r - 1#64).toNat = j - 1 := by
  rw [BitVec.toNat_sub, hr, BitVec.toNat_ofNat]
  have := r.isLt
  omega

/-! ## `spine_len`: the cut table -/

variable [XHost]

/-! ## `spine_fill`: the cut table -/

end ConLecheX86.Prove.F5.Spine
