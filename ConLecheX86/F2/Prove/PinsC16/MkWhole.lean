import ConLecheX86.F2.Roots.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Roots.Prove.PinsC16.IdnameLemmas
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.MkWhole

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16
open ConLecheX86.Link

/-! ## The store after an `intern2` -/

/-- `PinsC16.LitResOK.of_intern` at `intern2`. -/
theorem LitResOK.of_intern {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.intern2 v = some (h, st')) : LitResOK st' lr :=
  ConLecheX86.F2.Prove.PinsC16.Idname.litResOK_of_intern hi hl

/-- `PinsC16.DeclLive.of_intern` at `intern2`. -/
theorem DeclLive.of_intern {st st' : Store} {v : Node} {h : Handle} (hl : ConLecheX86.Prove.PinsC16.DeclLive st)
    (hi : st.intern2 v = some (h, st')) : ConLecheX86.Prove.PinsC16.DeclLive st' :=
  ConLecheX86.F2.Prove.PinsC16.Idname.declLive_of_intern hi hl

theorem DeclLive.place_zero {st : Store} (hl : ConLecheX86.Prove.PinsC16.DeclLive st) (v : Node) :
    st.declOf (placeU st.top v) = 0 :=
  Classical.byContradiction fun h => Nat.lt_irrefl _
    (Nat.lt_of_lt_of_le (hl _ h) (top_le_place st.top v))

/-- **An `intern2` keeps the declaration words** (`DeclWordOK2`, unit `h + 4`): of a node that is no name; of a name
when its declaration word is fresh (`Fresh02 .. 2`) and the store has no declaration entry at its place. -/
theorem DeclWordOK.of_intern {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hd : DeclWordOK2 st img.us) (hok : StoreImgOK2 st img) (hi : st.intern2 v = some (h, st'))
    (hgr : Grow2 img img')
    (hv : (∀ p, v ≠ .n p) ∨ (Fresh02 img img' h 2 ∧ st.declOf (placeU st.top v) = 0)) :
    DeclWordOK2 st' img'.us := by
  have hwf := hok.wf
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact DeclWordOK.of_grow hd hok hgr
  · intro g hg
    by_cases hgt : g = placeU st.top v
    · subst hgt
      rcases hv with hv | ⟨hf, hz⟩
      · obtain ⟨p, hp⟩ := decodeN_top_name hg
        exact absurd hp (hv p)
      · have h0 : u64At img'.us (placeU st.top v + 2 * 2) = 0 :=
          hf (by rw [hok.top]; exact top_le_place _ _)
        show (u64At img'.us (placeU st.top v + 4)).toNat % 2 ^ 32 = 0 ↔ st.declOf (placeU st.top v) = 0
        rw [h0]
        exact iff_of_true rfl hz
    · have hg0 := decodeN_old hwf hgt hg
      obtain ⟨w, hw⟩ := ConLecheX86.Prove.PinsC16.viewN_of_decodeN hg0
      have hlt := name_unit_lt_top2 hok.wf2 (ConLecheX86.Prove.PinsC16.node_of_viewN hw)
      have htop := hok.top
      rw [u64At_congr (fun m hm => hgr.old m (by
        (try simp only [ConLecheX86.Model.Handle] at *); omega))]
      exact hd g hg0

theorem decodeN_padTop2 (st : Store) (v : Node) (g : Handle) : (st.padTop2 v).decodeN g = st.decodeN g := by
  induction g using Nat.strongRecOn with
  | _ g ih =>
    rw [Store.decodeN.eq_def (st.padTop2 v) g, Store.decodeN.eq_def st g]
    have e1 : (st.padTop2 v).viewN? g = st.viewN? g := rfl
    have e2 : ∀ y, (st.padTop2 v).decodeS y = st.decodeS y := fun _ => rfl
    rw [e1]
    simp only [e2]
    cases st.viewN? g with
    | none => rfl
    | some n =>
      cases n with
      | anonymous => rfl
      | str p x =>
        dsimp only
        by_cases hp : p < g
        · simp only [hp, ↓reduceDIte, ih p hp]
        · simp only [hp, ↓reduceDIte]
      | num p k =>
        dsimp only
        by_cases hp : p < g
        · simp only [hp, ↓reduceDIte, ih p hp]
        · simp only [hp, ↓reduceDIte]

/-- A chunk hit's state (`hitSt`: the store or its pad step) keeps every name's decode. -/
theorem decodeN_hitSt (st : Store) (v : Node) (g : Handle) : (st.hitSt v).decodeN g = st.decodeN g := by
  rw [Store.hitSt_eq]
  split
  · rfl
  · exact decodeN_padTop2 st v g

/-- The declaration words stand across a chunk hit's state and an image that grew. -/
theorem DeclWordOK.of_hitSt {st : Store} {img img' : StoreImg2} {v : Node}
    (hd : DeclWordOK2 st img.us) (hok : StoreImgOK2 st img) (hgr : Grow2 img img') :
    DeclWordOK2 (st.hitSt v) img'.us := by
  intro g hg
  rw [decodeN_hitSt] at hg
  exact DeclWordOK.of_grow hd hok hgr g hg

/-! ## The lifts -/

variable [XHost]

/-- **What an arm holds of the whole store after a maker made a node** (store `st` to `st'`, image `w` to `w'`):
`w'` stands for `st'` (four views, the inline handles), the literal word and the declaration words still stand,
the image grew, its units may be accessed at `B` / `S`, the store grew. -/
def WholeNext (st st' : Store) (w w' : WholeImg2) (anonH lzH : Handle) (e : ConLecheX86.Prove.PinsC16.Env)
    (B S : BitVec 64) : Prop :=
  ConLecheX86.F2.Prove.Pins.StoreOK st' w' anonH lzH ∧ StoreEnvOK st' w' e ∧ WGrow2 w w' ∧ WholeAcc2 B S w' ∧
    Store.Ext st st'

/-- Two makers in a row. -/
theorem WholeNext.trans {st st1 st2 : Store} {w w1 w2 : WholeImg2} {anonH lzH : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {B S : BitVec 64} (h1 : WholeNext st st1 w w1 anonH lzH e B S)
    (h2 : WholeNext st1 st2 w1 w2 anonH lzH e B S) : WholeNext st st2 w w2 anonH lzH e B S :=
  ⟨h2.1, h2.2.1, WGrow2.trans h1.2.2.1 h2.2.2.1, h2.2.2.2.1, Store.Ext.trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- **A hot-table maker** (`st_mk_app`, `st_mk_lam`, `st_mk_pi`: `StoreImgOK2 st' img'`, `Grow2`), for any node
`intern2` makes that T_GEN does not hold, no bvar and no name: the post lifted to the whole image
`{w with img := img'}` (T_GEN and the bvar table unchanged). -/
theorem whole_of_hot {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {anonH lzH : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {B S : BitVec 64} {v : Node} {h : Handle}
    (hok : ConLecheX86.F2.Prove.Pins.StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc2 B S w) (hgen : inGen v = false) (hbv : ∀ i, v ≠ .e (.bvar i)) (hn : ∀ p, v ≠ .n p)
    (hi : st.intern2 v = some (h, st')) (hok' : StoreImgOK2 st' img') (hgr : Grow2 w.img img') :
    WholeNext st st' w { w with img := img' } anonH lzH e B S := by
  have hwf := hok.1.wf
  have hX := intern_ext hwf hi
  exact ⟨⟨⟨hok', GenOKx.of_intern2_nonGen hok.1.gen hwf hgen hi,
      PayloadOK2.of_intern_nonGen hok.1.pay hok.1.img hgen hi hgr, hok.1.bv.of_intern2 hwf hbv hi⟩,
      hok.2.ext hX⟩,
    ⟨LitResOK.of_intern henv.1 hi, DeclWordOK.of_intern henv.2.1 hok.1.img hi hgr (Or.inl hn),
      DeclLive.of_intern henv.2.2 hi⟩,
    hgr, ⟨hacc.1.of_grow hgr, hacc.2.1, hacc.2.2⟩, hX⟩

theorem whole_of_mkApp {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {anonH lzH : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {B S : BitVec 64} {f a h : Handle}
    (hok : ConLecheX86.F2.Prove.Pins.StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc2 B S w) (hi : st.mkApp2 f a = some (h, st')) (hok' : StoreImgOK2 st' img')
    (hgr : Grow2 w.img img') : WholeNext st st' w { w with img := img' } anonH lzH e B S :=
  whole_of_hot (v := .e (.app f a)) hok henv hacc rfl (fun _ e => by cases e) (fun _ e => by cases e) hi hok' hgr

theorem whole_of_mkLam {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {anonH lzH : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {B S : BitVec 64} {ty b h : Handle}
    (hok : ConLecheX86.F2.Prove.Pins.StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc2 B S w) (hi : st.mkLam2 ty b = some (h, st')) (hok' : StoreImgOK2 st' img')
    (hgr : Grow2 w.img img') : WholeNext st st' w { w with img := img' } anonH lzH e B S :=
  whole_of_hot (v := .e (.lam ty b)) hok henv hacc rfl (fun _ e => by cases e) (fun _ e => by cases e) hi hok' hgr

theorem whole_of_mkPi {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {anonH lzH : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {B S : BitVec 64} {ty b h : Handle}
    (hok : ConLecheX86.F2.Prove.Pins.StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc2 B S w) (hi : st.mkForallE2 ty b = some (h, st')) (hok' : StoreImgOK2 st' img')
    (hgr : Grow2 w.img img') : WholeNext st st' w { w with img := img' } anonH lzH e B S :=
  whole_of_hot (v := .e (.forallE ty b)) hok henv hacc rfl (fun _ e => by cases e) (fun _ e => by cases e) hi
    hok' hgr

/-- **A T_GEN maker** (`GenMadePost2` of an `intern2`: `st_mk_sort`, `st_mk_const`, `st_mk_fvar`, `st_mk_let`,
`st_mk_proj`, the level and name makers), for any node `intern2` makes that is no bvar: the post's facts lifted to
the whole image `⟨img', g', w.bv⟩` (the bvar table unchanged). A name node (`st_mk_nstr`, `st_mk_nnum`) needs its
declaration word fresh (`Fresh02 .. 2`, from the post); that the store has no declaration entry at its place comes
from `DeclLive` (`StoreEnvOK`). -/
theorem whole_of_gen {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {g' : GenImg} {anonH lzH : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {B S : BitVec 64} {v : Node} {h : Handle}
    (hok : ConLecheX86.F2.Prove.Pins.StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc2 B S w) (hbv : ∀ i, v ≠ .e (.bvar i)) (hn : (∀ p, v ≠ .n p) ∨ Fresh02 w.img img' h 2)
    (hi : st.intern2 v = some (h, st')) (hok' : StoreImgOK2 st' img') (hg' : GenOKx st' g')
    (hp' : PayloadOK2 st' img'.us) (hgr : Grow2 w.img img') (hb : g'.base = w.g.base) (hlg : g'.lg = w.g.lg) :
    WholeNext st st' w ⟨img', g', w.bv⟩ anonH lzH e B S := by
  have hwf := hok.1.wf
  have hX := intern_ext hwf hi
  have hga : GenAcc g' := by
    unfold GenAcc GenImg.n
    rw [hb, hlg]
    exact hacc.2.1
  exact ⟨⟨⟨hok', hg', hp', hok.1.bv.of_intern2 hwf hbv hi⟩, hok.2.ext hX⟩,
    ⟨LitResOK.of_intern henv.1 hi,
      DeclWordOK.of_intern henv.2.1 hok.1.img hi hgr (hn.imp id fun hf => ⟨hf, DeclLive.place_zero henv.2.2 v⟩),
      DeclLive.of_intern henv.2.2 hi⟩,
    hgr, ⟨hacc.1.of_grow hgr, hga, hacc.2.2⟩, hX⟩

theorem whole_of_genC2 {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {g' : GenImg} {anonH lzH : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {B S : BitVec 64} {v : Node} {h : Handle}
    (hok : ConLecheX86.F2.Prove.Pins.StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc2 B S w) (hbv : ∀ i, v ≠ .e (.bvar i)) (hn : (∀ p, v ≠ .n p) ∨ Fresh02 w.img img' h 2)
    (hi : st.internC2 v = some (h, st')) (hok' : StoreImgOK2 st' img') (hg' : GenOKx st' g')
    (hp' : PayloadOK2 st' img'.us) (hgr : Grow2 w.img img') (hb : g'.base = w.g.base) (hlg : g'.lg = w.g.lg) :
    WholeNext st st' w ⟨img', g', w.bv⟩ anonH lzH e B S := by
  have hga : GenAcc g' := by
    unfold GenAcc GenImg.n
    rw [hb, hlg]
    exact hacc.2.1
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨hh, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨hm, -⟩
  ·
    exact ⟨⟨⟨hok', hg', hp', hok.1.bv⟩, hok.2⟩,
      ⟨henv.1, DeclWordOK.of_grow henv.2.1 hok.1.img hgr, henv.2.2⟩,
      hgr, ⟨hacc.1.of_grow hgr, hga, hacc.2.2⟩, Store.Ext.refl _⟩
  ·
    have hX : Store.Ext st (st.hitSt v) := ConLecheX86.Model.Store.hitSt_ext st v
    exact ⟨⟨⟨hok', hg', hp', ⟨hok.1.bv.len, hok.1.bv.sound, hok.1.bv.complete⟩⟩, hok.2.ext hX⟩,
      ⟨ConLecheX86.F2.Prove.PinsC16.Idname.litResOK_of_internC2 hi henv.1,
        DeclWordOK.of_hitSt henv.2.1 hok.1.img hgr,
        ConLecheX86.F2.Prove.PinsC16.Idname.declLive_of_internC2 hi henv.2.2⟩,
      hgr, ⟨hacc.1.of_grow hgr, hga, hacc.2.2⟩, hX⟩
  ·
    rw [ConLecheX86.Model.Store.internC2_miss hm] at hi
    exact whole_of_gen hok henv hacc hbv hn hi hok' hg' hp' hgr hb hlg

/-- **The level-list maker**:
`whole_of_genC2` at a level list. -/
theorem whole_of_llist {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {g' : GenImg} {anonH lzH : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {B S : BitVec 64} {us : List Handle} {h : Handle}
    (hok : ConLecheX86.F2.Prove.Pins.StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc2 B S w) (hi : st.internLsC2 us = some (h, st'))
    (hok' : StoreImgOK2 st' img') (hg' : GenOKx st' g') (hp' : PayloadOK2 st' img'.us) (hgr : Grow2 w.img img')
    (hb : g'.base = w.g.base) (hlg : g'.lg = w.g.lg) :
    WholeNext st st' w ⟨img', g', w.bv⟩ anonH lzH e B S :=
  whole_of_genC2 (v := .ls us) hok henv hacc (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hi hok' hg' hp'
    hgr hb hlg

/-- **The bvar maker**: the post lifted to the whole image `⟨img', w.g, bv'⟩` (T_GEN unchanged). -/
theorem whole_of_bvar {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {bv' : BvarImg} {anonH lzH : Handle}
    {e : ConLecheX86.Prove.PinsC16.Env} {B S : BitVec 64} {i : Nat} {h : Handle}
    (hok : ConLecheX86.F2.Prove.Pins.StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc2 B S w) (hi : st.mkBVar2 i = some (h, st')) (hok' : StoreImgOK2 st' img')
    (hbv' : BvarOK st' bv') (hgr : Grow2 w.img img') (hb : bv'.base = w.bv.base) :
    WholeNext st st' w ⟨img', w.g, bv'⟩ anonH lzH e B S := by
  have hwf := hok.1.wf
  have hX := intern_ext hwf hi
  have hba : BvarAcc bv' := by
    unfold BvarAcc
    rw [hb]
    exact hacc.2.2
  exact ⟨⟨⟨hok', GenOKx.of_intern2_nonGen hok.1.gen hwf rfl hi,
      PayloadOK2.of_intern_nonGen hok.1.pay hok.1.img rfl hi hgr, hbv'⟩, hok.2.ext hX⟩,
    ⟨LitResOK.of_intern henv.1 hi,
      DeclWordOK.of_intern henv.2.1 hok.1.img hi hgr (Or.inl fun _ e => by cases e),
      DeclLive.of_intern henv.2.2 hi⟩,
    hgr, ⟨hacc.1.of_grow hgr, hacc.2.1, hba⟩, hX⟩

end ConLecheX86.F2.Prove.PinsC16
