import ConLecheX86.M4a.PinnedLink
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Link2WF2

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Link (obind_eq_some mapM_cons_some mapM_nil_some decCV_iff decodeLList_of_mapM quotLiftedH_eq
  decodeN_ext decodeL_ext decodeE_ext decNs_ext decLs_ext decFire_ext decRule_ext decCV_ext)

theorem internListT_spec {α β : Type} {f : Store → α → Option (β × Store)} {dec : Store → β → Option α}
    (hf : ∀ {st st' : Store} {a : α} {b : β}, st.WF2 → f st a = some (b, st') →
      st'.WF2 ∧ Ext st st' ∧ dec st' b = some a)
    (hmono : ∀ {st st' : Store} {b : β} {a : α}, Ext st st' → dec st b = some a → dec st' b = some a) :
    ∀ {l : List α} {st st' : Store} {bs : List β}, st.WF2 → internListT f st l = some (bs, st') →
      st'.WF2 ∧ Ext st st' ∧ bs.mapM (dec st') = some l
  | [], st, st', bs, hw, hi => by
    simp only [internListT, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨hw, Ext.refl _, rfl⟩
  | a :: l, st, st', bs, hw, hi => by
    simp only [internListT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨b, st₁, h1, bs', st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := hf hw h1
    obtain ⟨w2, x2, d2⟩ := internListT_spec hf hmono w1 h2
    exact ⟨w2, Ext.trans x1 x2, mapM_cons_some.mpr ⟨a, l, hmono x2 d1, d2, rfl⟩⟩

/-- **LINK `internNameTF2`.** -/
theorem internNameT_spec : ∀ (n : Name) {st st' : Store} {h : Handle}, st.WF2 →
    internNameTF2 st n = some (h, st') → st'.WF2 ∧ Ext st st' ∧ st'.decodeN h = some n
  | .anonymous, st, st', h, hw, hi => by
    simp only [internNameTF2] at hi
    exact ConLecheX86.Link.mkNAnon2_spec_WF2 hw hi
  | .str p s, st, st', h, hw, hi => by
    simp only [internNameTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, sh, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec p hw h1
    obtain ⟨w2, x2, d2⟩ := ConLecheX86.Link.internS2_spec_WF2 w1 h2
    obtain ⟨w3, x3, d3⟩ := ConLecheX86.Link.mkNStr2_spec_WF2 w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .num p k, st, st', h, hw, hi => by
    simp only [internNameTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec p hw h1
    obtain ⟨w2, x2, d2⟩ := ConLecheX86.Link.mkNNum2_spec_WF2 w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩

/-- **LINK `internLevelTF2`.** -/
theorem internLevelT_spec : ∀ (u : Level) {st st' : Store} {h : Handle}, st.WF2 →
    internLevelTF2 st u = some (h, st') → st'.WF2 ∧ Ext st st' ∧ st'.decodeL h = some u
  | .zero, st, st', h, hw, hi => by
    simp only [internLevelTF2] at hi
    exact ConLecheX86.Link.mkLZero2_spec_WF2 hw hi
  | .succ u, st, st', h, hw, hi => by
    simp only [internLevelTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_spec u hw h1
    obtain ⟨w2, x2, d2⟩ := ConLecheX86.Link.mkLSucc2_spec_WF2 w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .max u v, st, st', h, hw, hi => by
    simp only [internLevelTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_spec u hw h1
    obtain ⟨w2, x2, d2⟩ := internLevelT_spec v w1 h2
    obtain ⟨w3, x3, d3⟩ := ConLecheX86.Link.mkLMax2_spec_WF2 w2 (decodeL_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .imax u v, st, st', h, hw, hi => by
    simp only [internLevelTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_spec u hw h1
    obtain ⟨w2, x2, d2⟩ := internLevelT_spec v w1 h2
    obtain ⟨w3, x3, d3⟩ := ConLecheX86.Link.mkLIMax2_spec_WF2 w2 (decodeL_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .param n, st, st', h, hw, hi => by
    simp only [internLevelTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec n hw h1
    obtain ⟨w2, x2, d2⟩ := ConLecheX86.Link.mkLParam2_spec_WF2 w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩

/-- **LINK `internLsTF2`.** -/
theorem internLsT_spec {st st' : Store} {us : List Level} {h : Handle} (hw : st.WF2)
    (hi : internLsTF2 st us = some (h, st')) : st'.WF2 ∧ Ext st st' ∧ st'.decodeLs h = some us := by
  simp only [internLsTF2, obind_eq_some, Prod.exists] at hi
  obtain ⟨hs, st₁, h1, h2⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internListT_spec (dec := fun st h => st.decodeL h)
    (fun hw hi => internLevelT_spec _ hw hi) (fun hx hd => decodeL_ext hx hd) hw h1
  obtain ⟨w2, x2, d2⟩ := ConLecheX86.Link.internLs2_spec_WF2 w1 (decodeLList_of_mapM d1) h2
  exact ⟨w2, Ext.trans x1 x2, d2⟩

/-- **LINK `internExprTF2`**: under `WF2`, an accepted tree intern keeps `WF2`, only grows the store, and the
returned handle decodes to the input term. -/
theorem internExprT_spec : ∀ (e : Expr) {st st' : Store} {h : Handle}, st.WF2 →
    internExprTF2 st e = some (h, st') → st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some e
  | .bvar i, st, st', h, hw, hi => by
    simp only [internExprTF2] at hi
    exact ConLecheX86.Link.mkBVar2_spec_WF2 hw hi
  | .fvar i t, st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec t hw h1
    obtain ⟨w2, x2, d2⟩ := ConLecheX86.Link.mkFVar2_spec_WF2 w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .sort u, st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_spec u hw h1
    obtain ⟨w2, x2, d2⟩ := ConLecheX86.Link.mkSort2_spec_WF2 w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .const n us, st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec n hw h1
    obtain ⟨w2, x2, d2⟩ := internLsT_spec w1 h2
    obtain ⟨w3, x3, d3⟩ := ConLecheX86.Link.mkConst2_spec_WF2 w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .app f y, st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec f hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec y w1 h2
    obtain ⟨w3, x3, d3⟩ := ConLecheX86.Link.mkApp2_spec_WF2 w2 (decodeE_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .lam t y, st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec t hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec y w1 h2
    obtain ⟨w3, x3, d3⟩ := ConLecheX86.Link.mkLam2_spec_WF2 w2 (decodeE_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .forallE t y, st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec t hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec y w1 h2
    obtain ⟨w3, x3, d3⟩ := ConLecheX86.Link.mkForallE2_spec_WF2 w2 (decodeE_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .letE t y z, st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, c, st₃, h3, h4⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec t hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec y w1 h2
    obtain ⟨w3, x3, d3⟩ := internExprT_spec z w2 h3
    obtain ⟨w4, x4, d4⟩ :=
      ConLecheX86.Link.mkLetE2_spec_WF2 w3 (decodeE_ext x3 (decodeE_ext x2 d1)) (decodeE_ext x3 d2) d3 h4
    exact ⟨w4, Ext.trans (Ext.trans (Ext.trans x1 x2) x3) x4, d4⟩
  | .lit (.natVal v), st, st', h, hw, hi => by
    simp only [internExprTF2] at hi
    exact ConLecheX86.Link.mkNatLit2_spec_WF2 hw hi
  | .lit (.strVal s), st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := ConLecheX86.Link.internS2_spec_WF2 hw h1
    obtain ⟨w2, x2, d2⟩ := ConLecheX86.Link.mkStrLit2_spec_WF2 w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .lit (.byteArrayVal s), st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := ConLecheX86.Link.internB2_spec_WF2 hw h1
    obtain ⟨w2, x2, d2⟩ := ConLecheX86.Link.mkByteLit2_spec_WF2 w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .proj n i e, st, st', h, hw, hi => by
    simp only [internExprTF2, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec n hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec e w1 h2
    obtain ⟨w3, x3, d3⟩ := ConLecheX86.Link.mkProj2_spec_WF2 w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩

theorem internNamesT_spec {st st' : Store} {ns : List Name} {hs : List Handle} (hw : st.WF2)
    (hi : internListT internNameTF2 st ns = some (hs, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decNs hs = some ns :=
  internListT_spec (dec := fun st h => st.decodeN h) (fun hw hi => internNameT_spec _ hw hi)
    (fun hx hd => decodeN_ext hx hd) hw hi

theorem internCVT_spec {st st' : Store} {cv : ConstantVal} {c : CValH} (hw : st.WF2)
    (hi : internCVTF2 st cv = some (c, st')) : st'.WF2 ∧ Ext st st' ∧ st'.decCV c = some cv := by
  simp only [internCVTF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨n, st₁, h1, ps, st₂, h2, t, st₃, h3, rfl, rfl⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internNameT_spec _ hw h1
  obtain ⟨w2, x2, d2⟩ := internNamesT_spec w1 h2
  obtain ⟨w3, x3, d3⟩ := internExprT_spec _ w2 h3
  exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3,
    decCV_iff.mpr ⟨decodeN_ext x3 (decodeN_ext x2 d1), decNs_ext x3 d2, d3⟩⟩

theorem internFireT_spec {st st' : Store} {F : RecRuleFire} {f : RecRuleFireH} (hw : st.WF2)
    (hi : internFireTF2 st F = some (f, st')) : st'.WF2 ∧ Ext st st' ∧ st'.decFire f = some F := by
  cases F with
  | plain =>
    simp only [internFireTF2, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨hw, Ext.refl _, rfl⟩
  | nested lv ps =>
    simp only [internFireTF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internListT_spec (dec := fun st h => st.decodeL h)
      (fun hw hi => internLevelT_spec _ hw hi) (fun hx hd => decodeL_ext hx hd) hw h1
    obtain ⟨w2, x2, d2⟩ := internListT_spec (dec := fun st h => st.decodeE h)
      (fun hw hi => internExprT_spec _ hw hi) (fun hx hd => decodeE_ext hx hd) w1 h2
    refine ⟨w2, Ext.trans x1 x2, ?_⟩
    have e1 : st₂.decLs a = some lv := decLs_ext x2 d1
    have e2 : st₂.decEs b = some ps := d2
    simp [Store.decFire, e1, e2]
  | levels lv =>
    simp only [internFireTF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internListT_spec (dec := fun st h => st.decodeL h)
      (fun hw hi => internLevelT_spec _ hw hi) (fun hx hd => decodeL_ext hx hd) hw h1
    refine ⟨w1, x1, ?_⟩
    have e1 : st₁.decLs a = some lv := d1
    simp [Store.decFire, e1]

theorem internRuleT_spec {st st' : Store} {R : RecRule} {r : RecRuleH} (hw : st.WF2)
    (hi : internRuleTF2 st R = some (r, st')) : st'.WF2 ∧ Ext st st' ∧ st'.decRule r = some R := by
  simp only [internRuleTF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨c, st₁, h1, f, st₂, h2, x, st₃, h3, rfl, rfl⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internNameT_spec _ hw h1
  obtain ⟨w2, x2, d2⟩ := internFireT_spec w1 h2
  obtain ⟨w3, x3, d3⟩ := internExprT_spec _ w2 h3
  refine ⟨w3, Ext.trans (Ext.trans x1 x2) x3, ?_⟩
  simp [Store.decRule, decodeN_ext x3 (decodeN_ext x2 d1), decFire_ext x3 d2, d3]

theorem internCapsT_spec {st st' : Store} {C : IndCaps} {c : IndCapsH} (hw : st.WF2)
    (hi : internCapsTF2 st C = some (c, st')) : st'.WF2 ∧ Ext st st' ∧ st'.decCaps c = some C := by
  simp only [internCapsTF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internNamesT_spec hw h1
  obtain ⟨w2, x2, d2⟩ := internNamesT_spec w1 h2
  refine ⟨w2, Ext.trans x1 x2, ?_⟩
  simp [Store.decCaps, decNs_ext x2 d1, d2]

/-- **LINK `internCITF2`**: under `WF2`, an accepted intern of a constant record keeps `WF2`, only grows the
store, and the returned record decodes to the input record. -/
theorem internCIT_spec {st st' : Store} {ci : ConstantInfo} {c : CInfoH} (hw : st.WF2)
    (hi : internCITF2 st ci = some (c, st')) : st'.WF2 ∧ Ext st st' ∧ st'.decCI c = some ci := by
  cases ci with
  | axiomInfo v =>
    simp only [internCITF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    exact ⟨w1, x1, by simp [Store.decCI, d1]⟩
  | defnInfo v x hh =>
    simp only [internCITF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec _ w1 h2
    exact ⟨w2, Ext.trans x1 x2, by simp [Store.decCI, decCV_ext x2 d1, d2]⟩
  | thmInfo v =>
    simp only [internCITF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    exact ⟨w1, x1, by simp [Store.decCI, d1]⟩
  | indInfo v k =>
    simp only [internCITF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    obtain ⟨w2, x2, d2⟩ := internCapsT_spec w1 h2
    exact ⟨w2, Ext.trans x1 x2, by simp [Store.decCI, decCV_ext x2 d1, d2]⟩
  | ctorInfo v nP nF T =>
    simp only [internCITF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    obtain ⟨w2, x2, d2⟩ := internNameT_spec _ w1 h2
    exact ⟨w2, Ext.trans x1 x2, by simp [Store.decCI, decCV_ext x2 d1, d2]⟩
  | recInfo v mI rP isK rs =>
    simp only [internCITF2, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    obtain ⟨w2, x2, d2⟩ := internListT_spec (dec := fun st r => st.decRule r)
      (fun hw hi => internRuleT_spec hw hi) (fun hx hd => decRule_ext hx hd) w1 h2
    have e2 : b.mapM st₂.decRule = some rs := d2
    exact ⟨w2, Ext.trans x1 x2, by simp [Store.decCI, decCV_ext x2 d1, e2]⟩

end ConLecheX86.F2.Link
