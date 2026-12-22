module

public import ConLecheX86.M2.ResOK

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

theorem grows_mkBVar {st st' : Store} {i h : Nat} (hwf : st.WF)
    (hi : st.internE (.bvar i) = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.bvar i) :=
  have h3 := mkBVar_spec hwf hi
  ⟨h3.1, Kept.intern_grows (v := .e (.bvar i)) hwf trivial hi, h3.2.2⟩

theorem grows_mkApp {st st' : Store} {f a h : Handle} {ef ea : Expr} (hwf : st.WF)
    (hf : st.decodeE f = some ef) (ha : st.decodeE a = some ea)
    (hi : st.internE (.app f a) = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.app ef ea) :=
  have h3 := mkApp_spec hwf hf ha hi
  ⟨h3.1, Kept.intern_grows hwf (by simp only [KidsOK, hf, ha, Option.isSome_some, and_self]) hi,
    h3.2.2⟩

theorem grows_mkLam {st st' : Store} {ty b h : Handle} {et eb : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hb : st.decodeE b = some eb)
    (hi : st.internE (.lam ty b) = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.lam et eb) :=
  have h3 := mkLam_spec hwf ht hb hi
  ⟨h3.1, Kept.intern_grows hwf (by simp only [KidsOK, ht, hb, Option.isSome_some, and_self]) hi,
    h3.2.2⟩

theorem grows_mkForallE {st st' : Store} {ty b h : Handle} {et eb : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hb : st.decodeE b = some eb)
    (hi : st.internE (.forallE ty b) = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.forallE et eb) :=
  have h3 := mkForallE_spec hwf ht hb hi
  ⟨h3.1, Kept.intern_grows hwf (by simp only [KidsOK, ht, hb, Option.isSome_some, and_self]) hi,
    h3.2.2⟩

theorem grows_mkLetE {st st' : Store} {ty v b h : Handle} {et ev eb : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hv : st.decodeE v = some ev) (hb : st.decodeE b = some eb)
    (hi : st.internE (.letE ty v b) = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.letE et ev eb) :=
  have h3 := mkLetE_spec hwf ht hv hb hi
  ⟨h3.1, Kept.intern_grows hwf
    (by simp only [KidsOK, ht, hv, hb, Option.isSome_some, and_self]) hi, h3.2.2⟩

theorem grows_mkProj {st st' : Store} {sn e h : Handle} {i : Nat} {nn : Name} {ee : Expr}
    (hwf : st.WF) (hn : st.decodeN sn = some nn) (he : st.decodeE e = some ee)
    (hi : st.internE (.proj sn i e) = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.proj nn i ee) :=
  have h3 := mkProj_spec hwf hn he hi
  ⟨h3.1, Kept.intern_grows hwf (by simp only [KidsOK, hn, he, Option.isSome_some, and_self]) hi,
    h3.2.2⟩

end ConLecheX86.Link
