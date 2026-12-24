module

public import ConLecheX86.M1.LinkLit
public import ConLecheX86.M2.ResOK

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## Expression nodes with a level, a level list or a type inside -/

theorem grows_mkSort {st st' : Store} {u h : Handle} {lu : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hi : st.mkSort u = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.sort lu) :=
  have h3 := mkSort_spec hwf hu hi
  ⟨h3.1, Kept.intern_grows (v := .e (.sort u)) hwf
    (by simp only [KidsOK, hu, Option.isSome_some]) hi, h3.2.2⟩

theorem grows_mkConst {st st' : Store} {n us h : Handle} {nn : Name} {lus : List Level}
    (hwf : st.WF) (hn : st.decodeN n = some nn) (hus : st.decodeLs us = some lus)
    (hi : st.mkConst n us = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.const nn lus) :=
  have h3 := mkConst_spec hwf hn hus hi
  ⟨h3.1, Kept.intern_grows (v := .e (.const n us)) hwf
    (by simp only [KidsOK, hn, hus, Option.isSome_some, and_self]) hi, h3.2.2⟩

theorem grows_mkFVar {st st' : Store} {idx : Nat} {ty h : Handle} {et : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hi : st.internE (.fvar idx ty) = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.fvar (numIn st.ctx h idx) et) :=
  have h3 := internFVar_spec hwf ht hi
  ⟨h3.1, Kept.intern_grows (v := .e (.fvar idx ty)) hwf
    (by simp only [KidsOK, ht, Option.isSome_some]) hi, h3.2.2⟩

theorem grows_mkNatLit {st st' : Store} {v h : Nat} (hwf : st.WF)
    (hi : st.mkNatLit v = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.lit (.natVal v)) :=
  have h3 := mkNatLit_spec hwf hi
  ⟨h3.1, Kept.intern_grows (v := .e (.natLit v)) hwf trivial hi, h3.2.2⟩

theorem grows_mkStrLit {st st' : Store} {sh h : Handle} {x : String} (hwf : st.WF)
    (hs : st.decodeS sh = some x) (hi : st.mkStrLit sh = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.lit (.strVal x)) :=
  have h3 := mkStrLit_spec hwf hs hi
  ⟨h3.1, Kept.intern_grows (v := .e (.strLit sh)) hwf (kidsOK_strLit hwf hs) hi, h3.2.2⟩

/-! ## Level nodes -/

theorem grows_mkLZero {st st' : Store} {h : Handle} (hwf : st.WF)
    (hi : st.mkLZero = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeL h = some .zero :=
  have h3 := mkLZero_spec hwf hi
  ⟨h3.1, Kept.intern_grows (v := .l .zero) hwf trivial hi, h3.2.2⟩

theorem grows_mkLSucc {st st' : Store} {u h : Handle} {lu : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hi : st.mkLSucc u = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeL h = some (.succ lu) :=
  have h3 := mkLSucc_spec hwf hu hi
  ⟨h3.1, Kept.intern_grows (v := .l (.succ u)) hwf
    (by simp only [KidsOK, hu, Option.isSome_some]) hi, h3.2.2⟩

theorem grows_mkLMax {st st' : Store} {u v h : Handle} {lu lv : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hv : st.decodeL v = some lv)
    (hi : st.mkLMax u v = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeL h = some (.max lu lv) :=
  have h3 := mkLMax_spec hwf hu hv hi
  ⟨h3.1, Kept.intern_grows (v := .l (.max u v)) hwf
    (by simp only [KidsOK, hu, hv, Option.isSome_some, and_self]) hi, h3.2.2⟩

theorem grows_mkLIMax {st st' : Store} {u v h : Handle} {lu lv : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hv : st.decodeL v = some lv)
    (hi : st.mkLIMax u v = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeL h = some (.imax lu lv) :=
  have h3 := mkLIMax_spec hwf hu hv hi
  ⟨h3.1, Kept.intern_grows (v := .l (.imax u v)) hwf
    (by simp only [KidsOK, hu, hv, Option.isSome_some, and_self]) hi, h3.2.2⟩

theorem grows_mkLParam {st st' : Store} {n h : Handle} {nn : Name} (hwf : st.WF)
    (hn : st.decodeN n = some nn) (hi : st.mkLParam n = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeL h = some (.param nn) :=
  have h3 := mkLParam_spec hwf hn hi
  ⟨h3.1, Kept.intern_grows (v := .l (.param n)) hwf
    (by simp only [KidsOK, hn, Option.isSome_some]) hi, h3.2.2⟩

/-! ## The level-list node -/

theorem grows_internLs {st st' : Store} {hs : List Handle} {h : Handle} {lus : List Level}
    (hwf : st.WF) (hd : st.decodeLList hs = some lus) (hi : st.internLs hs = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeLs h = some lus := by
  have hk : st.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome st hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  have h3 := internLs_spec hwf hd hi
  exact ⟨h3.1, Kept.intern_grows (v := .ls hs) hwf hk hi, h3.2.2⟩

end ConLecheX86.Link
