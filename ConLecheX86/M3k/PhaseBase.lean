-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M3k.Spec
public import ConLecheX86.M2.ExtKeep
import ConLecheX86.M1.LinkHC

public section

namespace ConLecheX86.Model

open ConLeche ConLecheX86.Link

/-- A list is known by its images when an element is. -/
private theorem mapM_inj {α β : Type} {f : α → Option β} (hf : ∀ {a b : α} {y : β}, f a = some y → f b = some y → a = b) :
    ∀ {L M : List α} {ys : List β}, L.mapM f = some ys → M.mapM f = some ys → L = M
  | [], [], _, _, _ => rfl
  | [], b :: M, ys, h1, h2 => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h1
    subst h1
    simp [List.mapM_cons, Option.bind_eq_some_iff] at h2
  | a :: L, [], ys, h1, h2 => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h2
    subst h2
    simp [List.mapM_cons, Option.bind_eq_some_iff] at h1
  | a :: L, b :: M, ys, h1, h2 => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
    obtain ⟨y1, e1, l1, e2, rfl⟩ := h1
    obtain ⟨y2, e3, l2, e4, h⟩ := h2
    injection h with h3 h4
    subst h3 h4
    rw [hf e1 e3, mapM_inj hf e2 e4]

namespace Store

variable {st : Store}

theorem decCV_inj (hwf : st.WF) {a b : CValH} {v : ConstantVal} (h1 : st.decCV a = some v) (h2 : st.decCV b = some v) : a = b := by
  obtain ⟨n1, l1, t1⟩ := a
  obtain ⟨n2, l2, t2⟩ := b
  simp only [decCV, decNs, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
  obtain ⟨_, a1, _, a2, _, a3, rfl⟩ := h1
  obtain ⟨_, b1, _, b2, _, b3, h⟩ := h2
  injection h with e1 e2 e3
  subst e1 e2 e3
  rw [decodeN_inj hwf a1 b1, mapM_inj (decodeN_inj hwf) a2 b2, decodeE_inj hwf a3 b3]

theorem decCaps_inj (hwf : st.WF) {a b : IndCapsH} {v : IndCaps} (h1 : st.decCaps a = some v) (h2 : st.decCaps b = some v) : a = b := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := a
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := b
  simp only [decCaps, decNs, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
  obtain ⟨_, a1, _, a2, rfl⟩ := h1
  obtain ⟨_, b1, _, b2, h⟩ := h2
  injection h with e1 e2 e3 e4 e5 e6 e7
  subst e1 e2 e3 e4 e5 e6 e7
  rw [mapM_inj (decodeN_inj hwf) a1 b1, mapM_inj (decodeN_inj hwf) a2 b2]

theorem decFire_inj (hwf : st.WF) {a b : RecRuleFireH} {v : RecRuleFire} (h1 : st.decFire a = some v) (h2 : st.decFire b = some v) : a = b := by
  cases a <;> cases b <;>
    simp only [decFire, decLs, decEs, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
  · rfl
  · subst h1; obtain ⟨_, -, _, -, h⟩ := h2; exact nomatch h
  · subst h1; obtain ⟨_, -, h⟩ := h2; exact nomatch h
  · subst h2; obtain ⟨_, -, _, -, h⟩ := h1; exact nomatch h
  · obtain ⟨_, a1, _, a2, rfl⟩ := h1
    obtain ⟨_, b1, _, b2, h⟩ := h2
    injection h with e1 e2
    subst e1 e2
    rw [mapM_inj (decodeL_inj hwf) a1 b1, mapM_inj (decodeE_inj hwf) a2 b2]
  · obtain ⟨_, a1, _, a2, rfl⟩ := h1
    obtain ⟨_, b1, h⟩ := h2
    exact nomatch h
  · subst h2; obtain ⟨_, -, h⟩ := h1; exact nomatch h
  · obtain ⟨_, a1, rfl⟩ := h1
    obtain ⟨_, b1, _, b2, h⟩ := h2
    exact nomatch h
  · obtain ⟨_, a1, rfl⟩ := h1
    obtain ⟨_, b1, h⟩ := h2
    injection h with e1
    subst e1
    rw [mapM_inj (decodeL_inj hwf) a1 b1]

theorem decRule_inj (hwf : st.WF) {a b : RecRuleH} {v : RecRule} (h1 : st.decRule a = some v) (h2 : st.decRule b = some v) : a = b := by
  obtain ⟨p1, p2, p3, p4⟩ := a
  obtain ⟨q1, q2, q3, q4⟩ := b
  simp only [decRule, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
  obtain ⟨_, a1, _, a2, _, a3, rfl⟩ := h1
  obtain ⟨_, b1, _, b2, _, b3, h⟩ := h2
  injection h with e1 e2 e3 e4
  subst e1 e2 e3 e4
  rw [decodeN_inj hwf a1 b1, decFire_inj hwf a2 b2, decodeE_inj hwf a3 b3]

/-- **A constant's record is known by what it decodes to.** -/
theorem decCI_inj (hwf : st.WF) {a b : CInfoH} {ci : ConstantInfo} (h1 : st.decCI a = some ci) (h2 : st.decCI b = some ci) : a = b := by
  cases a <;> simp only [decCI, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1
  · obtain ⟨_, a1, rfl⟩ := h1
    cases b <;> simp only [decCI, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, and_false, exists_false] at h2
    obtain ⟨_, b1, h⟩ := h2
    injection h with e1
    subst e1
    rw [decCV_inj hwf a1 b1]
  · obtain ⟨_, a1, _, a2, rfl⟩ := h1
    cases b <;> simp only [decCI, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, and_false, exists_false] at h2
    obtain ⟨_, b1, _, b2, h⟩ := h2
    injection h with e1 e2 e3
    subst e1 e2 e3
    rw [decCV_inj hwf a1 b1, decodeE_inj hwf a2 b2]
  · obtain ⟨_, a1, rfl⟩ := h1
    cases b <;> simp only [decCI, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, and_false, exists_false] at h2
    obtain ⟨_, b1, h⟩ := h2
    injection h with e1
    subst e1
    rw [decCV_inj hwf a1 b1]
  · obtain ⟨_, a1, _, a2, rfl⟩ := h1
    cases b <;> simp only [decCI, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, and_false, exists_false] at h2
    obtain ⟨_, b1, _, b2, h⟩ := h2
    injection h with e1 e2
    subst e1 e2
    rw [decCV_inj hwf a1 b1, decCaps_inj hwf a2 b2]
  · obtain ⟨_, a1, _, a2, rfl⟩ := h1
    cases b <;> simp only [decCI, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, and_false, exists_false] at h2
    obtain ⟨_, b1, _, b2, h⟩ := h2
    injection h with e1 e2 e3 e4
    subst e1 e2 e3 e4
    rw [decCV_inj hwf a1 b1, decodeN_inj hwf a2 b2]
  · obtain ⟨_, a1, _, a2, rfl⟩ := h1
    cases b <;> simp only [decCI, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, and_false, exists_false] at h2
    obtain ⟨_, b1, _, b2, h⟩ := h2
    injection h with e1 e2 e3 e4 e5
    subst e1 e2 e3 e4 e5
    rw [decCV_inj hwf a1 b1, mapM_inj (decRule_inj hwf) a2 b2]

end Store

/-- **A name of the table is found in the view as the table's record**, when the view's environment keeps the prefix's constants. -/
theorem base_findV {P env : Env} {fe : EnvV} {st : Store} (hwf : st.WF) (hb : EnvOK st fe.base P) (hv : EnvOKV st fe env)
    (hext : ∀ N ci, P.find? N = some ci → env.find? N = some ci) {n : Handle} {c : CInfoH} (h : fe.base.findH st n = some c) :
    fe.findV st n = some c := by
  have h0 : st.declOf n ≠ 0 := fun h0 => by unfold EnvT.findH at h; rw [h0] at h; exact nomatch h
  obtain ⟨N, c1, hN, h1, hd⟩ := hb.word n h0
  rw [h] at h1
  obtain rfl := Option.some.inj h1
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hd
  have hP := hb.find n N hN
  rw [h, Option.bind_some, hci] at hP
  have hE := hv.find n N hN
  rw [hext N ci hP.symm] at hE
  obtain ⟨c', h2, h3⟩ := Option.bind_eq_some_iff.mp hE
  rw [h2, Store.decCI_inj hwf h3 hci]

/-- The same with what the invariant itself keeps of the environment. -/
theorem link_of_kok {P env : Env} {fe : EnvV} {σ : RState} (hk : KOKL P env fe σ) {n : Handle} {c : CInfoH}
    (h : fe.base.findH σ.store n = some c) : fe.findV σ.store n = some c :=
  base_findV hk.wf hk.base hk.view hk.tabC.keep h

end ConLecheX86.Model
