import ConLecheX86.F2.Prove.F1.MaskNames
import ConLecheX86.F2.Prove.F1.MaskLive
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PsLines2Tab

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdImg MapImg MapOK)
open ConLecheX86.F2.Prove.F1.Apply (ImgOK)
open ConLecheX86.F2.Prove.F1.Masks

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-! ## A mask of an expression -/

/-- **`k` covers the level names of `h`.** -/
abbrev MCov (m : IdImg) (st : Store) (k : BitVec 32) (h : Handle) : Prop := Covers m.tab k (NamesOf st h)

variable {m m' : IdImg} {st st' : Store} {k k' : BitVec 32} {h : Handle} {p p' : PState} {img img' : StoreImg2}

theorem MCov.left (hc : MCov m st k h) (k' : BitVec 32) : MCov m st (k ||| k') h := Covers.or_left hc k'

theorem MCov.right (hc : MCov m st k h) (k' : BitVec 32) : MCov m st (k' ||| k) h := Covers.or_right hc k'

/-- What the text takes for the mask of the expression `i`: its mask, and "not known" (bit 31) from the end of the list on. -/
abbrev maskAt (m : IdImg) (i : Nat) : BitVec 32 := lmask m.exm i

/-- What it takes for the mask of the last expression, where the next number is what it compares. -/
def maskPrev (m : IdImg) : BitVec 32 := if m.ne < m.xl then m.exm.getD (m.ne - 1) 0#32 else beyond

/-- A node's handle is not 0. -/
theorem node_ne (hok : StoreImgOK2 st img) {v : Node} (hn : st.node? h = some v) : h ≠ 0 := by
  obtain ⟨ent, he, -⟩ := node?_eq_some hn
  have h1 := (hok.wf2.span _ ent he).1
  rintro rfl
  exact absurd h1 (by decide)

theorem ne_of_toNat {c : BitVec 32} {n : Handle} (h : c.toNat = n) (hn : n ≠ 0) : c ≠ 0#32 := fun e => hn (by rw [← h, e]; rfl)

/-- An expression's handle is not 0. -/
theorem expr_ne (hok : ImgOK p img m) {i : Nat} (hi : i < p.exprs.size) : m.ex.cells.getD i 0#32 ≠ 0#32 := by
  obtain ⟨w, hw, -⟩ := node_e (hok.exDec _ (Array.getElem_mem hi))
  exact ne_of_toNat (hok.ex.cell i hi) (node_ne hok.st hw)

/-- **THE LOAD of an operand's mask**: it covers the expression of that id. -/
theorem mcov_at (hok : ImgOK p img m) {i : Nat} (hi : i < p.exprs.size) : MCov m p.st (maskAt m i) (m.ex.cells.getD i 0#32).toNat :=
  hok.masks.ex.lmask (expr_ne hok hi)

/-- **The list of the expressions' masks** has as many words as the word at 4048 says, and that is at most `2 ^ 28`. -/
theorem xlen2 (hok : ImgOK p img m) : m.exm.length = m.xl ∧ m.xl ≤ 2 ^ 28 := hok.masks.len

theorem maskAt_lt (hok : ImgOK p img m) {i : Nat} (hi : i < m.xl) : maskAt m i = m.exm.getD i 0#32 := by
  rw [maskAt, lmask, hok.masks.xlen, ite_eq_left hi]

theorem maskAt_ge (hok : ImgOK p img m) {i : Nat} (hi : m.xl ≤ i) : maskAt m i = 2147483648#32 := by
  rw [maskAt, lmask, hok.masks.xlen, ite_eq_right (Nat.not_lt.mpr hi)]; rfl

/-- **THE LOAD of the last expression's mask.** -/
theorem mcov_prev (hok : ImgOK p img m) (hp : 0 < p.exprs.size) : MCov m p.st (maskPrev m) (m.ex.cells.getD (p.exprs.size - 1) 0#32).toNat := by
  have hs := hok.ex.size
  unfold maskPrev
  split
  · rename_i h
    have h1 := mcov_at hok (i := p.exprs.size - 1) (by omega)
    rw [maskAt_lt hok (by omega)] at h1
    rw [hs]; exact h1
  · exact .beyond _ _

theorem maskPrev_lt (h : m.ne < m.xl) : maskPrev m = m.exm.getD (m.ne - 1) 0#32 := by rw [maskPrev, ite_eq_left h]

theorem maskPrev_ge (h : m.xl ≤ m.ne) : maskPrev m = 2147483648#32 := by rw [maskPrev, ite_eq_right (Nat.not_lt.mpr h)]; rfl

/-! ## The masks of the levels -/

/-- A level's handle is not 0. -/
theorem level_ne (hok : ImgOK p img m) {i : Nat} (hi : i < p.levels.size) : m.lv.cells.getD i 0#32 ≠ 0#32 := by
  obtain ⟨w, hw, -⟩ := node_l (hok.lvDec _ (Array.getElem_mem hi))
  exact ne_of_toNat (hok.lv.cell i hi) (node_ne hok.st hw)

/-- **THE LOAD of a level's mask**, with the text's test for an id from `2 ^ 17` on: it covers the level of that id. -/
theorem lcov_at (hok : ImgOK p img m) {i : Nat} (hi : i < p.levels.size) : Covers m.tab (lmask m.lvm i) (NamesOf p.st (m.lv.cells.getD i 0#32).toNat) :=
  hok.masks.lv.lmask (level_ne hok hi)

theorem lmask_lt (hok : ImgOK p img m) {i : Nat} (hi : i < 2 ^ 17) : lmask m.lvm i = m.lvm.getD i 0#32 := by
  rw [lmask, hok.masks.llen, ite_eq_left hi]

theorem lmask_ge (hok : ImgOK p img m) {i : Nat} (hi : 2 ^ 17 ≤ i) : lmask m.lvm i = 2147483648#32 := by
  rw [lmask, hok.masks.llen, ite_eq_right (Nat.not_lt.mpr hi)]; rfl

/-! ## The made node -/

theorem mcov_app {f a : Handle} (hwf : st.WF) (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome) (hi : st.mkApp2 f a = some (h, st')) (h1 : MCov m st k f) (h2 : MCov m st k a) :
    MCov m st' k h := by
  have := covers_app hwf hf ha hi h1 h2
  rwa [BitVec.or_self] at this

theorem mcov_lam {t b : Handle} (hwf : st.WF) (ht : (st.decodeE t).isSome) (hb : (st.decodeE b).isSome) (hi : st.mkLam2 t b = some (h, st')) (h1 : MCov m st k t) (h2 : MCov m st k b) :
    MCov m st' k h := by
  have := covers_lam hwf ht hb hi h1 h2
  rwa [BitVec.or_self] at this

theorem mcov_pi {t b : Handle} (hwf : st.WF) (ht : (st.decodeE t).isSome) (hb : (st.decodeE b).isSome) (hi : st.mkForallE2 t b = some (h, st')) (h1 : MCov m st k t) (h2 : MCov m st k b) :
    MCov m st' k h := by
  have := covers_pi hwf ht hb hi h1 h2
  rwa [BitVec.or_self] at this

theorem mcov_const {c us : Handle} (hwf : st.WF) (hc : (st.decodeN c).isSome) (hu : (st.decodeLs us).isSome) (hi : st.mkConst2 c us = some (h, st')) (h1 : Covers m.tab k (NamesOf st us)) :
    MCov m st' k h := covers_const hwf hc hu hi h1

/-- **The reader's masks behind a line that made an expression**: the word `k` is written at the id that is due, the handle `v` beside it. -/
theorem masks_made (hok : ImgOK p img m) (hX : Store.Ext p.st st') {v : BitVec 32} (hc : MCov m st' k v.toNat) :
    MasksOK m.tab st' (m.ex.cells.set m.ne v) m.lv.cells (m.exm.set m.ne k) m.lvm m.xl :=
  (hok.masks.grow hok.masks.tab (.refl _) hok.st.wf hX (.mapE hok.ex hok.exDec) (.mapL hok.lv hok.lvDec)).expr v k fun _ => hc

/-- Behind a line that made no level and no expression. -/
theorem masks_grow (hok : ImgOK p img m) (hX : Store.Ext p.st st') : MasksOK m.tab st' m.ex.cells m.lv.cells m.exm m.lvm m.xl :=
  hok.masks.grow hok.masks.tab (.refl _) hok.st.wf hX (.mapE hok.ex hok.exDec) (.mapL hok.lv hok.lvDec)

end ConLecheX86.F2.Prove.F1.PsLines2
