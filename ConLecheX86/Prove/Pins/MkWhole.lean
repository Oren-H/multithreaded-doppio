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

/-- An intern keeps `LitResOK`. -/
theorem LitResOK.of_intern {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.intern v = some (h, st')) : LitResOK st' lr := by
  obtain ⟨-, hn, hs⟩ := intern_decl hi
  unfold LitResOK at hl ⊢
  rw [hn, hs]
  exact hl

/-- `DeclLive` stands when the declaration words stay and the top grows. -/
theorem DeclLive.of_ext {st st' : Store} (hl : DeclLive st) (hd : st'.decl = st.decl) (ht : st.top ≤ st'.top) :
    DeclLive st' := by
  intro h hh
  have hh' : st.declOf h ≠ 0 := by
    unfold Store.declOf at hh ⊢
    rw [hd] at hh
    exact hh
  exact Nat.lt_of_lt_of_le (hl h hh') ht

/-- An intern keeps `DeclLive` (the declaration words stay, the top grows). -/
theorem DeclLive.of_intern {st st' : Store} {v : Node} {h : Handle} (hl : DeclLive st) (hwf : st.WF)
    (hi : st.intern v = some (h, st')) : DeclLive st' :=
  hl.of_ext (intern_decl hi).1 (intern_ext hwf hi).top

/-- No declaration entry at the top. -/
theorem DeclLive.top_zero {st : Store} (hl : DeclLive st) : st.declOf st.top = 0 :=
  Classical.byContradiction fun h => Nat.lt_irrefl _ (hl _ h)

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

/-- A name that decodes after an add, at a handle other than the added one, decoded before. -/
theorem decodeN_old {st : Store} (hwf : st.WF) {v : Node} {g : Handle} (hg : g ≠ st.top)
    (hd : ((ConLecheX86.Link.addNode st v).decodeN g).isSome = true) : (st.decodeN g).isSome = true := by
  obtain ⟨w, hw⟩ := viewN_of_decodeN hd
  have hn := node_of_viewN hw
  rw [ConLecheX86.Link.addNode_node?, ite_eq_right (fun e => absurd e.symm hg)] at hn
  unfold Store.node? at hn
  obtain ⟨ent, hent, he⟩ := Option.map_eq_some_iff.mp hn
  have hdec := hwf.decodes g ent hent
  rw [he] at hdec
  exact hdec

/-- The added node decodes as a name only if it is one. -/
theorem decodeN_top_name {st : Store} {v : Node}
    (hd : ((ConLecheX86.Link.addNode st v).decodeN st.top).isSome = true) : ∃ p, v = .n p := by
  obtain ⟨w, hw⟩ := viewN_of_decodeN hd
  have hn := node_of_viewN hw
  rw [ConLecheX86.Link.addNode_node?, ite_eq_left rfl] at hn
  exact ⟨w, Option.some.inj hn⟩

/-! ## The declaration words -/

/-- The image of the same store grows: the declaration words stand (they lie below the top). -/
theorem DeclWordOK.of_grow {st : Store} {img img' : StoreImg} (hd : DeclWordOK st img.ws)
    (hok : StoreImgOK st img) (hgr : Grow img img') : DeclWordOK st img'.ws := by
  intro g hg
  have e : img'.ws.getD (g + 2) 0#64 = img.ws.getD (g + 2) 0#64 :=
    hgr.old _ (by rw [hok.top]; exact name_word_lt hok.wf hg)
  rw [e]
  exact hd g hg

/-- **An intern keeps the declaration words**: of a node that is no name; of a name when its declaration word is
fresh (`Fresh0 .. 2`) and the store has no declaration entry at its top. -/
theorem DeclWordOK.of_intern {st st' : Store} {img img' : StoreImg} {v : Node} {h : Handle}
    (hd : DeclWordOK st img.ws) (hok : StoreImgOK st img) (hi : st.intern v = some (h, st'))
    (hgr : Grow img img') (hv : (∀ p, v ≠ .n p) ∨ (Fresh0 img img' h 2 ∧ st.declOf st.top = 0)) :
    DeclWordOK st' img'.ws := by
  have hwf := hok.wf
  rcases ConLecheX86.Link.intern_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact DeclWordOK.of_grow hd hok hgr
  · intro g hg
    by_cases hgt : g = st.top
    · subst hgt
      rcases hv with hv | ⟨hf, hz⟩
      · obtain ⟨p, hp⟩ := decodeN_top_name hg
        exact absurd hp (hv p)
      · have h0 : img'.ws.getD (st.top + 2) 0#64 = 0#64 := hf (by rw [hok.top]; exact Nat.le_refl _)
        rw [h0]
        show (0#64).toNat % 2 ^ 32 = 0 ↔ st.declOf st.top = 0
        simp only [BitVec.toNat_zero, Nat.zero_mod, true_iff]
        exact hz
    · have hg0 := decodeN_old hwf hgt hg
      have e : img'.ws.getD (g + 2) 0#64 = img.ws.getD (g + 2) 0#64 :=
        hgr.old _ (by rw [hok.top]; exact name_word_lt hwf hg0)
      rw [e]
      exact hd g hg0

/-! ## The handles of the blob's table -/

/-! ## The lifts -/

variable [XHost]

/-- **What an arm holds of the whole store after a maker made a node** (store `st` to `st'`, image `w` to `w'`):
`w'` stands for `st'` (four views, the inline handles), the literal word and the declaration words still stand,
the image grew, its bytes may be accessed at `B` / `S`, the store grew. -/
def WholeNext (st st' : Store) (w w' : WholeImg) (anonH lzH : Handle) (e : Env) (B S : BitVec 64) : Prop :=
  StoreOK st' w' anonH lzH ∧ StoreEnvOK st' w' e ∧ WGrow w w' ∧ WholeAcc B S w' ∧ Store.Ext st st'

/-- **A hot-table maker** (`binC`: `st_mk_app`, `st_mk_lam`, `st_mk_pi`), for any interned node that T_GEN does not
hold, no bvar and no name: the post (`StoreImgOK st' img'`, `Grow`) lifted to the whole image `{w with img := img'}`
(T_GEN and the bvar table unchanged). -/
theorem whole_of_hot {st st' : Store} {w : WholeImg} {img' : StoreImg} {anonH lzH : Handle} {e : Env}
    {B S : BitVec 64} {v : Node} {h : Handle} (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc B S w) (hgen : inGen v = false) (hbv : ∀ i, v ≠ .e (.bvar i)) (hn : ∀ p, v ≠ .n p)
    (hi : st.intern v = some (h, st')) (hok' : StoreImgOK st' img') (hgr : Grow w.img img') :
    WholeNext st st' w { w with img := img' } anonH lzH e B S := by
  have hwf := hok.1.wf
  have hX := intern_ext hwf hi
  exact ⟨⟨⟨hok', GenOK.of_intern_nonGen hok.1.gen hwf hgen hi,
      PayloadOK.of_intern_nonGen hok.1.pay hok.1.img hgen hi hgr, hok.1.bv.of_intern hwf hbv hi⟩,
      hok.2.ext hX⟩,
    ⟨LitResOK.of_intern henv.1 hi, DeclWordOK.of_intern henv.2.1 hok.1.img hi hgr (Or.inl hn),
      henv.2.2.of_intern hwf hi⟩,
    hgr, ⟨hacc.1.of_grow hgr, hacc.2.1, hacc.2.2⟩, hX⟩

theorem whole_of_mkApp {st st' : Store} {w : WholeImg} {img' : StoreImg} {anonH lzH : Handle} {e : Env}
    {B S : BitVec 64} {f a h : Handle} (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc B S w) (hi : st.mkApp f a = some (h, st')) (hok' : StoreImgOK st' img')
    (hgr : Grow w.img img') : WholeNext st st' w { w with img := img' } anonH lzH e B S :=
  whole_of_hot hok henv hacc rfl (fun _ e => by cases e) (fun _ e => by cases e) hi hok' hgr

theorem whole_of_mkLam {st st' : Store} {w : WholeImg} {img' : StoreImg} {anonH lzH : Handle} {e : Env}
    {B S : BitVec 64} {ty b h : Handle} (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc B S w) (hi : st.mkLam ty b = some (h, st')) (hok' : StoreImgOK st' img')
    (hgr : Grow w.img img') : WholeNext st st' w { w with img := img' } anonH lzH e B S :=
  whole_of_hot hok henv hacc rfl (fun _ e => by cases e) (fun _ e => by cases e) hi hok' hgr

theorem whole_of_mkPi {st st' : Store} {w : WholeImg} {img' : StoreImg} {anonH lzH : Handle} {e : Env}
    {B S : BitVec 64} {ty b h : Handle} (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc B S w) (hi : st.mkForallE ty b = some (h, st')) (hok' : StoreImgOK st' img')
    (hgr : Grow w.img img') : WholeNext st st' w { w with img := img' } anonH lzH e B S :=
  whole_of_hot hok henv hacc rfl (fun _ e => by cases e) (fun _ e => by cases e) hi hok' hgr

/-- **A T_GEN maker** (`GenMadePost`: the fixed-node makers, `st_mk_let`, `st_mk_proj`, the chunk makers
`st_intern_str`, `st_mk_bignat`, and `st_mk_llist`), for any interned node that is no bvar: the post's facts
lifted to the whole image `⟨img', g', w.bv⟩` (the bvar table unchanged). A name node (`st_mk_nstr`,
`st_mk_nnum`) needs its declaration word fresh (`Fresh0 .. 2`, from the post); that the store has no
declaration entry at its top comes from `DeclLive` (`StoreEnvOK`). -/
theorem whole_of_gen {st st' : Store} {w : WholeImg} {img' : StoreImg} {g' : GenImg} {anonH lzH : Handle}
    {e : Env} {B S : BitVec 64} {v : Node} {h : Handle} (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc B S w) (hbv : ∀ i, v ≠ .e (.bvar i))
    (hn : (∀ p, v ≠ .n p) ∨ Fresh0 w.img img' h 2)
    (hi : st.intern v = some (h, st')) (hok' : StoreImgOK st' img') (hg' : GenOK st' g')
    (hp' : PayloadOK st' img'.ws) (hgr : Grow w.img img') (hb : g'.base = w.g.base) (hlg : g'.lg = w.g.lg) :
    WholeNext st st' w ⟨img', g', w.bv⟩ anonH lzH e B S := by
  have hwf := hok.1.wf
  have hX := intern_ext hwf hi
  have hga : GenAcc g' := by
    unfold GenAcc GenImg.n
    rw [hb, hlg]
    exact hacc.2.1
  exact ⟨⟨⟨hok', hg', hp', hok.1.bv.of_intern hwf hbv hi⟩, hok.2.ext hX⟩,
    ⟨LitResOK.of_intern henv.1 hi,
      DeclWordOK.of_intern henv.2.1 hok.1.img hi hgr (hn.imp id fun hf => ⟨hf, henv.2.2.top_zero⟩),
      henv.2.2.of_intern hwf hi⟩,
    hgr, ⟨hacc.1.of_grow hgr, hga, hacc.2.2⟩, hX⟩

/-- **The level-list maker** (`st_mk_llist`, `GenMadePost` of `internLs`): `whole_of_gen` at a level list. -/
theorem whole_of_llist {st st' : Store} {w : WholeImg} {img' : StoreImg} {g' : GenImg} {anonH lzH : Handle}
    {e : Env} {B S : BitVec 64} {us : List Handle} {h : Handle} (hok : StoreOK st w anonH lzH)
    (henv : StoreEnvOK st w e) (hacc : WholeAcc B S w) (hi : st.internLs us = some (h, st'))
    (hok' : StoreImgOK st' img') (hg' : GenOK st' g') (hp' : PayloadOK st' img'.ws) (hgr : Grow w.img img')
    (hb : g'.base = w.g.base) (hlg : g'.lg = w.g.lg) :
    WholeNext st st' w ⟨img', g', w.bv⟩ anonH lzH e B S :=
  whole_of_gen hok henv hacc (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hi hok' hg' hp' hgr hb hlg

/-- **The bvar maker** (`mkBVarC`): the post lifted to the whole image `⟨img', w.g, bv'⟩` (T_GEN unchanged). -/
theorem whole_of_bvar {st st' : Store} {w : WholeImg} {img' : StoreImg} {bv' : BvarImg} {anonH lzH : Handle}
    {e : Env} {B S : BitVec 64} {i : Nat} {h : Handle} (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc B S w) (hi : st.mkBVar i = some (h, st')) (hok' : StoreImgOK st' img')
    (hbv' : BvarOK st' bv') (hgr : Grow w.img img') (hb : bv'.base = w.bv.base) :
    WholeNext st st' w ⟨img', w.g, bv'⟩ anonH lzH e B S := by
  have hwf := hok.1.wf
  have hX := intern_ext hwf hi
  have hba : BvarAcc bv' := by
    unfold BvarAcc
    rw [hb]
    exact hacc.2.2
  exact ⟨⟨⟨hok', GenOK.of_intern_nonGen hok.1.gen hwf rfl hi,
      PayloadOK.of_intern_nonGen hok.1.pay hok.1.img rfl hi hgr, hbv'⟩, hok.2.ext hX⟩,
    ⟨LitResOK.of_intern henv.1 hi, DeclWordOK.of_intern henv.2.1 hok.1.img hi hgr (Or.inl fun _ e => by cases e),
      henv.2.2.of_intern hwf hi⟩,
    hgr, ⟨hacc.1.of_grow hgr, hacc.2.1, hba⟩, hX⟩

end ConLecheX86.Prove.Pins
