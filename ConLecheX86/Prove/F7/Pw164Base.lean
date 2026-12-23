import ConLecheX86.Prove.F7.PropPwM
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F7.KZero
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F7.FormerSortLoop
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.PropPw

namespace ConLecheX86.Prove.F7.Pw164

open ConLecheX86.Prove.F7

/-! ## The model value the registers `r8` and `r9` stand for -/

/-- A const node of the store whose name the view finds, with as many level arguments as the found record
has level parameters: what the text keeps in `r8` (the OUTER substitution) and in `r9` (the INNER one). -/
def ConstOK (fe : EnvV) (σ : RState) (lps : List Handle) (us : Handle) (h : Handle) : Prop :=
  ∃ (c : Handle) (ci : CInfoH), 0 < h ∧ h < 2 ^ 32 ∧ σ.store.viewE? h = some (.const c us) ∧
    (∃ v, σ.store.node? c = some (.n v)) ∧ fe.findV σ.store c = some ci ∧ ci.cv.lps = lps ∧
    (∃ vs, σ.store.viewLs? us = some vs ∧ lps.length = vs.length)

/-! ## The substitution list of the class-2 path -/

/-! ## The answer the text returns -/

section Table

variable [XHost] (W : KView)

/-! ## What holds at every cut besides the memory -/

/-! ## The cuts -/

/-! ### The per-cut assertions on the registers -/

variable (nd : Nat) (x : KArgs (KView.withEnv W) HE) (t : MachineData)

/-! ### The table -/

end Table

/-! ## Shared machine facts -/

section Facts

/-- A tag held in `eax` (the cut's form) against a literal: taken. -/
theorem tag_eq_of_rax {v : NodeE} {r : BitVec 64} {c : Nat}
    (hr : BitVec.setWidth 32 r = BitVec.ofNat 32 (tagOf (.e v))) (hc : c < 256)
    (ht : BitVec.setWidth 32 r = BitVec.ofNat 32 c) : tagOf (.e v) = c := by
  rw [hr] at ht
  have h2 := congrArg BitVec.toNat ht
  have hlt : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
  simp only [BitVec.toNat_ofNat] at h2
  omega

/-- A tag held in `eax` against a literal: not taken. -/
theorem tag_ne_of_rax {v : NodeE} {r : BitVec 64} {c : Nat}
    (hr : BitVec.setWidth 32 r = BitVec.ofNat 32 (tagOf (.e v)))
    (ht : (BitVec.setWidth 32 r == BitVec.ofNat 32 c) = false) : tagOf (.e v) ≠ c := by
  intro he
  rw [hr, he] at ht
  simp at ht

theorem zext32 {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := FormerSortLoop.zext32 hv hn

theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h :=
  FormerSortLoop.live_of_decode hd

theorem forall_kids2 {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b :=
  FormerSortLoop.forall_kids2 hwf hv

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  FormerSortLoop.end_any hm he

/-- Every stored node fits the machine's fields (`Store.WF.fits` at a live handle). -/
theorem node_fits {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    (Node.e v).fits = true := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hf := hwf.fits h ent hent
  rw [hev] at hf
  exact hf

/-- The children of a live `lam` node are below it, the body live (`forall_kids2`'s proof for `lam`). -/
theorem lam_kid {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.lam ty b)) :
    ty < h ∧ b < h ∧ LiveE st b := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, -, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_lam_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hty, hbb, live_of_decode (by rw [hb]; rfl)⟩

/-- The body of a live `letE` node is below it and live. -/
theorem let_kid {st : Store} (hwf : st.WF) {h ty w b : Nat} (hv : st.viewE? h = some (.letE ty w b)) :
    b < h ∧ LiveE st b := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, ew, eb, -, -, hb, rfl⟩ := ConLecheX86.Link.opt3_eq_some.1 hE'
  obtain ⟨ty', w', b', hv', -, -, hbb, -, -, -⟩ := ConLecheX86.Link.decodeE_letE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hbb, live_of_decode (by rw [hb]; rfl)⟩

/-- The type of a live `fvar` node is live. -/
theorem fvar_kid {st : Store} (hwf : st.WF) {h ty i : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    LiveE st ty := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  dsimp only at hs
  refine live_of_decode ?_
  rcases hd : st.decodeE ty with _ | et
  · rw [hd] at hs; simp at hs
  · simp [hd]

/-- The type of a live `fvar` node is below it and live (`forall_kids2`'s shape, for the fvar arm). -/
theorem p4_fvar_kid {st : Store} (hwf : st.WF) {h : Handle} {i ty : Nat}
    (hv : st.viewE? h = some (.fvar i ty)) : ty < h ∧ LiveE st ty := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  split at hE
  · rename_i hlt
    obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.1 hE
    exact ⟨hlt, live_of_decode (by rw [he']; rfl)⟩
  · cases hE

/-- Both components of an `opt2` that answers are there. -/
theorem p4_opt2_some {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β} {c : γ}
    (h : opt2 f a b = some c) : a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp_all [opt2]

/-- A handle whose name decodes is a NAME node of the store (`env_find`'s `FindPre`, and `findV_P`'s `hn`). -/
theorem p4_isN_of_decodeN {st : Store} {h : Handle} (hn : (st.decodeN h).isSome) :
    ∃ v, st.node? h = some (.n v) := by
  obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hn
  rw [Store.decodeN.eq_def] at hnm
  split at hnm
  · rename_i hq; exact ⟨_, ConLecheX86.Link.node?_of_viewN hq⟩
  · rename_i hq; exact ⟨_, ConLecheX86.Link.node?_of_viewN hq⟩
  · rename_i hq; exact ⟨_, ConLecheX86.Link.node?_of_viewN hq⟩
  · cases hnm

/-- A handle whose level list decodes reads as a level list (`ConstOK`'s last conjunct). -/
theorem p4_isLs_of_decodeLs {st : Store} {h : Handle} (hn : (st.decodeLs h).isSome) :
    (st.viewLs? h).isSome := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hn
  rw [Store.decodeLs.eq_def] at hl
  split at hl
  · rename_i hq; rw [hq]; rfl
  · cases hl

/-- **The two children of a live `const` node**: its name is a NAME node below it, its level list reads and is
below it too. With `0 < h` (`I < h`) this is everything `ConstOK` asks of the node itself, and the name node is
what the inline prefix find (`ConLecheX86.Prove.Env.findV_P`) and `env_find`'s contract ask for. -/
theorem p4_const_kids {st : Store} (hwf : st.WF) {h I us : Handle}
    (hv : st.viewE? h = some (.const I us)) :
    I < h ∧ us < h ∧ (∃ v, st.node? I = some (.n v)) ∧ (st.viewLs? us).isSome := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [Store.decodeE.eq_def, hv] at hE
  simp only [below] at hE
  obtain ⟨h1, h2⟩ := p4_opt2_some hE
  by_cases hI : I < h
  · by_cases hus : us < h
    · simp only [hI, hus, ite_true] at h1 h2
      exact ⟨hI, hus, p4_isN_of_decodeN h1, p4_isLs_of_decodeLs h2⟩
    · simp only [hus, ite_false, Option.isSome_none] at h2
      exact absurd h2 (by decide)
  · simp only [hI, ite_false, Option.isSome_none] at h1
    exact absurd h1 (by decide)

/-- A live node fits the machine's fields (`Store.WF.fits`): a bvar index is below `2 ^ 16`, an fvar index
below `2 ^ 32`. -/
theorem p4_fits {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    (Node.e v).fits = true := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have h2 := hwf.fits h ent he
  rwa [hn] at h2

/-! ## The tag byte, in the form `cmpb $c, 0(%r15,%r_,8)` leaves it -/

end Facts

/-! ## The returns -/

section Ret

variable [XHost] (W : KView)

end Ret

/-! ## The regions, and the contract from them -/

section Assemble

variable [XHost] (W : KView)

end Assemble

end ConLecheX86.Prove.F7.Pw164
