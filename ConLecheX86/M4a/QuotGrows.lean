module

public import ConLecheX86.M4a.PinnedLink
public import ConLecheX86.M1.LinkLit
public import ConLecheX86.M2.ResOK
public import ConLecheX86.M3a.WalkGrowLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace QuotG

/-! ## The makers grow the store (those `WalkGrowLink` does not cover) -/

theorem grows_mkFVar {st st' : Store} {idx : Nat} {ty h : Handle} {et : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hi : st.mkFVar idx ty = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.fvar idx et) :=
  have h3 := mkFVar_spec hwf ht hi
  ⟨h3.1, Kept.intern_grows (v := .e (.fvar idx ty)) hwf
    (by simp only [KidsOK, ht, Option.isSome_some]) hi, h3.2.2⟩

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

theorem grows_mkByteLit {st st' : Store} {bh h : Handle} {b : ByteArray} (hwf : st.WF)
    (hb : st.decodeB bh = some b) (hi : st.mkByteLit bh = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some (.lit (.byteArrayVal b)) :=
  have h3 := mkByteLit_spec hwf hb hi
  ⟨h3.1, Kept.intern_grows (v := .e (.strLit (bh + byteMark))) hwf (kidsOK_byteLit hb) hi, h3.2.2⟩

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

theorem grows_internLs {st st' : Store} {hs : List Handle} {h : Handle} {lus : List Level}
    (hwf : st.WF) (hd : st.decodeLList hs = some lus) (hi : st.internLs hs = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeLs h = some lus := by
  have hk : st.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome st hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  have h3 := internLs_spec hwf hd hi
  exact ⟨h3.1, Kept.intern_grows (v := .ls hs) hwf hk hi, h3.2.2⟩

theorem grows_mkNAnon {st st' : Store} {h : Handle} (hwf : st.WF)
    (hi : st.mkNAnon = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some .anonymous :=
  have h3 := mkNAnon_spec hwf hi
  ⟨h3.1, Kept.intern_grows (v := .n .anonymous) hwf trivial hi, h3.2.2⟩

theorem grows_mkNStr {st st' : Store} {p x h : Handle} {np : Name} {sx : String} (hwf : st.WF)
    (hp : st.decodeN p = some np) (hx : st.decodeS x = some sx)
    (hi : st.mkNStr p x = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some (.str np sx) :=
  have h3 := mkNStr_spec hwf hp hx hi
  ⟨h3.1, Kept.intern_grows (v := .n (.str p x)) hwf
    (by simp only [KidsOK, hp, hx, Option.isSome_some, and_self]) hi, h3.2.2⟩

theorem grows_mkNNum {st st' : Store} {p h : Handle} {k : Nat} {np : Name} (hwf : st.WF)
    (hp : st.decodeN p = some np) (hi : st.mkNNum p k = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some (.num np k) :=
  have h3 := mkNNum_spec hwf hp hi
  ⟨h3.1, Kept.intern_grows (v := .n (.num p k)) hwf
    (by simp only [KidsOK, hp, Option.isSome_some]) hi, h3.2.2⟩

theorem grows_internS {st st' : Store} {x : String} {h : Handle} (hwf : st.WF)
    (hi : st.internS x = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeS h = some x :=
  have h3 := internS_spec hwf hi
  ⟨h3.1, Kept.intern_grows (v := .s x) hwf trivial hi, h3.2.2⟩

theorem grows_internB {st st' : Store} {b : ByteArray} {h : Handle} (hwf : st.WF)
    (hi : st.internB b = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeB h = some b :=
  have h3 := internB_spec hwf hi
  ⟨h3.1, Kept.intern_grows (v := bytesNode b) hwf (kidsOK_bytes st b) hi, h3.2.2⟩

/-! ## The tree interns grow the store (the `*_spec` of `PinnedLink`, with `Kept.Grows` for `Ext`) -/

/-- The generic list intern. -/
theorem internListT_grows {α β : Type} {f : Store → α → Option (β × Store)} {dec : Store → β → Option α}
    (hf : ∀ {st st' : Store} {a : α} {b : β}, st.WF → f st a = some (b, st') →
      st'.WF ∧ Kept.Grows st st' ∧ dec st' b = some a)
    (hmono : ∀ {st st' : Store} {b : β} {a : α}, Ext st st' → dec st b = some a → dec st' b = some a) :
    ∀ {l : List α} {st st' : Store} {bs : List β}, st.WF → internListT f st l = some (bs, st') →
      st'.WF ∧ Kept.Grows st st' ∧ bs.mapM (dec st') = some l
  | [], st, st', bs, hw, hi => by
    simp only [internListT, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨hw, Kept.Grows.refl _, rfl⟩
  | a :: l, st, st', bs, hw, hi => by
    simp only [internListT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨b, st₁, h1, bs', st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := hf hw h1
    obtain ⟨w2, x2, d2⟩ := internListT_grows hf hmono w1 h2
    exact ⟨w2, x1.trans x2, mapM_cons_some.mpr ⟨a, l, hmono x2.ext d1, d2, rfl⟩⟩

theorem internNameT_grows : ∀ (n : Name) {st st' : Store} {h : Handle}, st.WF →
    internNameT st n = some (h, st') → st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some n
  | .anonymous, st, st', h, hw, hi => by
    simp only [internNameT] at hi
    exact grows_mkNAnon hw hi
  | .str p s, st, st', h, hw, hi => by
    simp only [internNameT, obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, sh, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_grows p hw h1
    obtain ⟨w2, x2, d2⟩ := grows_internS w1 h2
    obtain ⟨w3, x3, d3⟩ := grows_mkNStr w2 (decodeN_ext x2.ext d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | .num p k, st, st', h, hw, hi => by
    simp only [internNameT, obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_grows p hw h1
    obtain ⟨w2, x2, d2⟩ := grows_mkNNum w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩

theorem internLevelT_grows : ∀ (u : Level) {st st' : Store} {h : Handle}, st.WF →
    internLevelT st u = some (h, st') → st'.WF ∧ Kept.Grows st st' ∧ st'.decodeL h = some u
  | .zero, st, st', h, hw, hi => by
    simp only [internLevelT] at hi
    exact grows_mkLZero hw hi
  | .succ u, st, st', h, hw, hi => by
    simp only [internLevelT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_grows u hw h1
    obtain ⟨w2, x2, d2⟩ := grows_mkLSucc w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩
  | .max u v, st, st', h, hw, hi => by
    simp only [internLevelT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_grows u hw h1
    obtain ⟨w2, x2, d2⟩ := internLevelT_grows v w1 h2
    obtain ⟨w3, x3, d3⟩ := grows_mkLMax w2 (decodeL_ext x2.ext d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | .imax u v, st, st', h, hw, hi => by
    simp only [internLevelT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_grows u hw h1
    obtain ⟨w2, x2, d2⟩ := internLevelT_grows v w1 h2
    obtain ⟨w3, x3, d3⟩ := grows_mkLIMax w2 (decodeL_ext x2.ext d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | .param n, st, st', h, hw, hi => by
    simp only [internLevelT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_grows n hw h1
    obtain ⟨w2, x2, d2⟩ := grows_mkLParam w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩

theorem internLsT_grows {st st' : Store} {us : List Level} {h : Handle} (hw : st.WF)
    (hi : internLsT st us = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeLs h = some us := by
  simp only [internLsT, obind_eq_some, Prod.exists] at hi
  obtain ⟨hs, st₁, h1, h2⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internListT_grows (dec := fun st h => st.decodeL h)
    (fun hw hi => internLevelT_grows _ hw hi) (fun hx hd => decodeL_ext hx hd) hw h1
  obtain ⟨w2, x2, d2⟩ := grows_internLs w1 (decodeLList_of_mapM d1) h2
  exact ⟨w2, x1.trans x2, d2⟩

theorem internExprT_grows : ∀ (e : Expr) {st st' : Store} {h : Handle}, st.WF →
    internExprT st e = some (h, st') → st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE h = some e
  | .bvar i, st, st', h, hw, hi => by
    simp only [internExprT] at hi
    exact grows_mkBVar hw hi
  | .fvar i t, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_grows t hw h1
    obtain ⟨w2, x2, d2⟩ := grows_mkFVar w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩
  | .sort u, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_grows u hw h1
    obtain ⟨w2, x2, d2⟩ := grows_mkSort w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩
  | .const n us, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_grows n hw h1
    obtain ⟨w2, x2, d2⟩ := internLsT_grows w1 h2
    obtain ⟨w3, x3, d3⟩ := grows_mkConst w2 (decodeN_ext x2.ext d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | .app f y, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_grows f hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_grows y w1 h2
    obtain ⟨w3, x3, d3⟩ := grows_mkApp w2 (decodeE_ext x2.ext d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | .lam t y, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_grows t hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_grows y w1 h2
    obtain ⟨w3, x3, d3⟩ := grows_mkLam w2 (decodeE_ext x2.ext d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | .forallE t y, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_grows t hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_grows y w1 h2
    obtain ⟨w3, x3, d3⟩ := grows_mkForallE w2 (decodeE_ext x2.ext d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | .letE t y z, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, c, st₃, h3, h4⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_grows t hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_grows y w1 h2
    obtain ⟨w3, x3, d3⟩ := internExprT_grows z w2 h3
    obtain ⟨w4, x4, d4⟩ :=
      grows_mkLetE w3 (decodeE_ext x3.ext (decodeE_ext x2.ext d1)) (decodeE_ext x3.ext d2) d3 h4
    exact ⟨w4, ((x1.trans x2).trans x3).trans x4, d4⟩
  | .lit (.natVal v), st, st', h, hw, hi => by
    simp only [internExprT] at hi
    exact grows_mkNatLit hw hi
  | .lit (.strVal s), st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := grows_internS hw h1
    obtain ⟨w2, x2, d2⟩ := grows_mkStrLit w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩
  | .lit (.byteArrayVal b), st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := grows_internB hw h1
    obtain ⟨w2, x2, d2⟩ := grows_mkByteLit w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩
  | .proj n i e, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_grows n hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_grows e w1 h2
    obtain ⟨w3, x3, d3⟩ := grows_mkProj w2 (decodeN_ext x2.ext d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩

theorem internNamesT_grows {st st' : Store} {ns : List Name} {hs : List Handle} (hw : st.WF)
    (hi : internListT internNameT st ns = some (hs, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decNs hs = some ns :=
  internListT_grows (dec := fun st h => st.decodeN h) (fun hw hi => internNameT_grows _ hw hi)
    (fun hx hd => decodeN_ext hx hd) hw hi

theorem internCVT_grows {st st' : Store} {cv : ConstantVal} {c : CValH} (hw : st.WF)
    (hi : internCVT st cv = some (c, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decCV c = some cv := by
  simp only [internCVT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨n, st₁, h1, ps, st₂, h2, t, st₃, h3, rfl, rfl⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internNameT_grows _ hw h1
  obtain ⟨w2, x2, d2⟩ := internNamesT_grows w1 h2
  obtain ⟨w3, x3, d3⟩ := internExprT_grows _ w2 h3
  exact ⟨w3, (x1.trans x2).trans x3,
    decCV_iff.mpr ⟨decodeN_ext x3.ext (decodeN_ext x2.ext d1), decNs_ext x3.ext d2, d3⟩⟩

theorem internFireT_grows {st st' : Store} {F : RecRuleFire} {f : RecRuleFireH} (hw : st.WF)
    (hi : internFireT st F = some (f, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decFire f = some F := by
  cases F with
  | plain =>
    simp only [internFireT, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨hw, Kept.Grows.refl _, rfl⟩
  | nested lv ps =>
    simp only [internFireT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internListT_grows (dec := fun st h => st.decodeL h)
      (fun hw hi => internLevelT_grows _ hw hi) (fun hx hd => decodeL_ext hx hd) hw h1
    obtain ⟨w2, x2, d2⟩ := internListT_grows (dec := fun st h => st.decodeE h)
      (fun hw hi => internExprT_grows _ hw hi) (fun hx hd => decodeE_ext hx hd) w1 h2
    refine ⟨w2, x1.trans x2, ?_⟩
    have e1 : st₂.decLs a = some lv := decLs_ext x2.ext d1
    have e2 : st₂.decEs b = some ps := d2
    simp [Store.decFire, e1, e2]
  | levels lv =>
    simp only [internFireT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internListT_grows (dec := fun st h => st.decodeL h)
      (fun hw hi => internLevelT_grows _ hw hi) (fun hx hd => decodeL_ext hx hd) hw h1
    refine ⟨w1, x1, ?_⟩
    have e1 : st₁.decLs a = some lv := d1
    simp [Store.decFire, e1]

theorem internRuleT_grows {st st' : Store} {R : RecRule} {r : RecRuleH} (hw : st.WF)
    (hi : internRuleT st R = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decRule r = some R := by
  simp only [internRuleT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨c, st₁, h1, f, st₂, h2, x, st₃, h3, rfl, rfl⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internNameT_grows _ hw h1
  obtain ⟨w2, x2, d2⟩ := internFireT_grows w1 h2
  obtain ⟨w3, x3, d3⟩ := internExprT_grows _ w2 h3
  refine ⟨w3, (x1.trans x2).trans x3, ?_⟩
  simp [Store.decRule, decodeN_ext x3.ext (decodeN_ext x2.ext d1), decFire_ext x3.ext d2, d3]

theorem internCapsT_grows {st st' : Store} {C : IndCaps} {c : IndCapsH} (hw : st.WF)
    (hi : internCapsT st C = some (c, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decCaps c = some C := by
  simp only [internCapsT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internNamesT_grows hw h1
  obtain ⟨w2, x2, d2⟩ := internNamesT_grows w1 h2
  refine ⟨w2, x1.trans x2, ?_⟩
  simp [Store.decCaps, decNs_ext x2.ext d1, d2]

/-- **`internCIT` grows the store**: under `WF`, an accepted intern of a constant record keeps `WF`, grows
the store (`Kept.Grows`), and the returned record decodes to the input record. -/
theorem internCIT_grows {st st' : Store} {ci : ConstantInfo} {c : CInfoH} (hw : st.WF)
    (hi : internCIT st ci = some (c, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decCI c = some ci := by
  cases ci with
  | axiomInfo v =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_grows hw h1
    exact ⟨w1, x1, by simp [Store.decCI, d1]⟩
  | defnInfo v x hh =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_grows hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_grows _ w1 h2
    exact ⟨w2, x1.trans x2, by simp [Store.decCI, decCV_ext x2.ext d1, d2]⟩
  | thmInfo v =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_grows hw h1
    exact ⟨w1, x1, by simp [Store.decCI, d1]⟩
  | indInfo v k =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_grows hw h1
    obtain ⟨w2, x2, d2⟩ := internCapsT_grows w1 h2
    exact ⟨w2, x1.trans x2, by simp [Store.decCI, decCV_ext x2.ext d1, d2]⟩
  | ctorInfo v nP nF T =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_grows hw h1
    obtain ⟨w2, x2, d2⟩ := internNameT_grows _ w1 h2
    exact ⟨w2, x1.trans x2, by simp [Store.decCI, decCV_ext x2.ext d1, d2]⟩
  | recInfo v mI rP isK rs =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_grows hw h1
    obtain ⟨w2, x2, d2⟩ := internListT_grows (dec := fun st r => st.decRule r)
      (fun hw hi => internRuleT_grows hw hi) (fun hx hd => decRule_ext hx hd) w1 h2
    have e2 : b.mapM st₂.decRule = some rs := d2
    exact ⟨w2, x1.trans x2, by simp [Store.decCI, decCV_ext x2.ext d1, e2]⟩

end QuotG

/-- **`quotAtH` grows the store**: under `WF`, an accepted `quotAtH` grows the store (`Kept.Grows`: the node
map grows, the name words and the literal bits are unchanged, the R bits stay sound). -/
theorem quotAtH_grows {st st' : Store} {k : QuotKind} {cv : CValH} {c : CInfoH} (hw : st.WF)
    (hq : quotAtH st k cv = some (c, st')) : Kept.Grows st st' := by
  simp only [quotAtH, obind_eq_some] at hq
  obtain ⟨_, _, _, _, hi⟩ := hq
  exact (QuotG.internCIT_grows hw hi).2.1

end ConLecheX86.Link
