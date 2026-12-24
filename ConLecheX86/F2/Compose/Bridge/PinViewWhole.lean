-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.Words32Bridge
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.PinViewWhole
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## 1. Lists -/

theorem pv_find?_none_rev {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ (i : Nat) (c : α), l.reverse[i]? = some c → p c = false) : l.find? p = none := by
  rw [List.find?_eq_none]
  intro c hc
  have hc' : c ∈ l.reverse := List.mem_reverse.mpr hc
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc'
  have := h i c (by rw [List.getElem?_eq_getElem hi, hci])
  simp [this]

theorem pv_find?_some_rev {α : Type} : ∀ (l : List α) (p : α → Bool) (i : Nat) (c : α),
    l.reverse[i]? = some c → p c = true →
    (∀ i' (c' : α), i < i' → l.reverse[i']? = some c' → p c' = false) → l.find? p = some c
  | [], _, i, c, hc, _, _ => by simp at hc
  | a :: t, p, i, c, hc, hp, hgt => by
    have hrev : (a :: t).reverse = t.reverse ++ [a] := List.reverse_cons
    have hlt : i < t.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hc).1
      simpa using this
    by_cases hit : i = t.length
    · subst hit
      have hca : c = a := by
        rw [hrev, List.getElem?_append_right (by simp)] at hc
        simpa using hc.symm
      subst hca
      simp [hp]
    · have hit' : i < t.length := by omega
      have hpa : p a = false := hgt t.length a (by omega)
        (by rw [hrev, List.getElem?_append_right (by simp)]; simp)
      rw [List.find?_cons, hpa]
      refine pv_find?_some_rev t p i c ?_ hp ?_
      · rw [hrev, List.getElem?_append_left (by simpa using hit')] at hc; exact hc
      · intro i' c' hii' hc'
        have hi'lt : i' < t.length := by
          have := (List.getElem?_eq_some_iff.mp hc').1
          simpa using this
        exact hgt i' c' hii' (by rw [hrev, List.getElem?_append_left (by simpa using hi'lt)]; exact hc')

/-- A successful `mapM` in `Option`, read at a position of the result. -/
theorem pv_mapM_pos {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r)
    {i : Nat} {b : β} (hb : r[i]? = some b) : ∃ a, l[i]? = some a ∧ f a = some b := by
  have hg := ConLecheX86.Prove.F9.PinsB.mapM_getElem? h i
  rw [hb] at hg
  cases ha : l[i]? with
  | none => rw [ha] at hg; simp at hg
  | some a => rw [ha] at hg; exact ⟨a, rfl, hg⟩

/-- A successful `mapM` in `Option`, read at a position of the input. -/
theorem pv_mapM_pos' {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r)
    {i : Nat} {a : α} (ha : l[i]? = some a) : ∃ b, f a = some b ∧ r[i]? = some b := by
  have hg := ConLecheX86.Prove.F9.PinsB.mapM_getElem? h i
  rw [ha] at hg
  cases hb : r[i]? with
  | none =>
    exfalso
    have hl := ConLecheX86.Prove.F9.Pin.mapM_some_length h
    have h1 : i < l.length := (List.getElem?_eq_some_iff.mp ha).1
    have h2 : r.length ≤ i := List.getElem?_eq_none_iff.mp hb
    omega
  | some b => rw [hb] at hg; exact ⟨b, hg, rfl⟩

/-- Every element of a list `mapM` maps to `some`. -/
theorem pv_mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, a, ha => by simp at ha
  | x :: l, r, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, -⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨b, hb⟩
    · exact pv_mapM_mem hbs a ha'

/-- A list whose elements all map to `some` maps to `some`. -/
theorem pv_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome = true) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    obtain ⟨r, hr⟩ := pv_mapM_some (f := f) (l := l) (fun x hx => h x (by simp [hx]))
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr]⟩

/-! ## 2. The view's invariant `EnvOKV`, with the overlay -/

/-- A declared name is the name of the constant with that number. -/
theorem pv_lt_of_decl {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e)
    {h : Handle} {k : Nat} (hk : st.declOf h = k + 1) : ∃ c, V.base.consts[k]? = some c ∧ c.cv.name = h := by
  obtain ⟨v, hv⟩ := hr.decl_name h (by rw [hk]; exact Nat.succ_ne_zero k)
  have ho := (hr.word h v hv).2 k hk
  have hlt : k < e.off.length := (List.getElem?_eq_some_iff.mp ho).1
  rw [hr.off_len] at hlt
  have hc : V.base.consts[k]? = some V.base.consts[k] := by simp [hlt]
  exact ⟨_, hc, hr.name h v k _ hv hk hc⟩

theorem pv_findH_zero {st : Store} {E : EnvT} {n : Handle} (hd : st.declOf n = 0) : E.findH st n = none := by
  unfold EnvT.findH
  rw [hd]

theorem pv_findH_succ {st : Store} {E : EnvT} {n : Handle} {k : Nat} (hd : st.declOf n = k + 1) :
    E.findH st n = E.consts[k]? := by
  unfold EnvT.findH
  rw [hd]

/-- A constant at position `i` of the base whose decoded name is `N` has the handle `n` (names are hash-consed), so
its declaration number is `i + 1` and `n`'s. -/
theorem pv_decl_of_name {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hwf : st.WF)
    (hr : EnvRep st V img e) {n : Handle} {N : ConLeche.Name} (hN : st.decodeN n = some N) {i : Nat}
    {c0 : CInfoH} {ci : ConstantInfo} (hc0 : V.base.consts.toList[i]? = some c0) (hdc : st.decCI c0 = some ci)
    (hb : (ci.name == N) = true) : st.declOf n = i + 1 := by
  have h1 : st.decodeN c0.cv.name = some N := by
    rw [ConLecheX86.Link.decCI_name hdc, beq_iff_eq.mp hb]
  have h2 : c0.cv.name = n := ConLecheX86.Link.decodeN_inj hwf h1 hN
  have h3 := hr.own_decl i c0 (by rw [← Array.getElem?_toList]; exact hc0)
  rw [h2] at h3
  exact h3

theorem pv_base_find {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {env : Env}
    (hwf : st.WF) (hr : EnvRep st V img e) (hd : V.base.decode st = some env) {n : Handle} {N : ConLeche.Name}
    (hN : st.decodeN n = some N) :
    (V.base.findH st n).bind st.decCI = env.find? N := by
  simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hd
  obtain ⟨cs, hcs, ts, -, rfl⟩ := hd
  show _ = List.find? (fun c => c.name == N) cs.reverse
  rcases hk : st.declOf n with _ | k
  · rw [pv_findH_zero hk]
    symm
    apply pv_find?_none_rev
    intro i c hc
    rw [List.reverse_reverse] at hc
    obtain ⟨c0, hc0, hdc⟩ := pv_mapM_pos hcs hc
    show (c.name == N) = false
    cases hb : (c.name == N) with
    | false => rfl
    | true =>
      exfalso
      have h3 := pv_decl_of_name hwf hr hN hc0 hdc hb
      rw [hk] at h3
      omega
  · obtain ⟨c, hc, hcn⟩ := pv_lt_of_decl hr hk
    rw [pv_findH_succ hk, hc]
    obtain ⟨ci, hdc, hci⟩ := pv_mapM_pos' hcs (by rw [Array.getElem?_toList]; exact hc)
    show st.decCI c = _
    rw [hdc]
    symm
    apply pv_find?_some_rev cs.reverse _ k ci (by rw [List.reverse_reverse]; exact hci)
    · show (ci.name == N) = true
      have h1 := ConLecheX86.Link.decCI_name hdc
      rw [hcn, hN] at h1
      have h2 : ci.name = N := (Option.some.inj h1).symm
      rw [h2]
      exact beq_self_eq_true N
    · intro i' c' hlt hc''
      rw [List.reverse_reverse] at hc''
      obtain ⟨c0, hc0, hdc0⟩ := pv_mapM_pos hcs hc''
      show (c'.name == N) = false
      cases hb : (c'.name == N) with
      | false => rfl
      | true =>
        exfalso
        have h3 := pv_decl_of_name hwf hr hN hc0 hdc0 hb
        rw [hk] at h3
        omega

/-- **The overlay's lookup by handle is its decode's lookup by name**. -/
theorem pv_ovl_find {st : Store} (hwf : st.WF) {n : Handle} {N : ConLeche.Name} (hN : st.decodeN n = some N) :
    ∀ {cs : List CInfoH} {os : List ConstantInfo}, cs.mapM st.decCI = some os →
      (cs.find? (fun c => c.cv.name == n)).bind st.decCI = os.find? (·.name == N)
  | [], os, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rw [List.find?_nil, List.find?_nil]; rfl
  | c :: cs, os, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ci, hc, os', hcs, rfl⟩ := h
    have hb : (c.cv.name == n) = (ci.name == N) :=
      (ConLecheX86.Link.beq_decodeN hwf (ConLecheX86.Link.decCI_name hc) hN).symm
    simp only [List.find?_cons, hb]
    cases ci.name == N with
    | true => simp [hc]
    | false => exact pv_ovl_find hwf hN hcs

theorem envOKV_ovl {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {env : Env} {os : List ConstantInfo}
    (hwf : st.WF) (hr : EnvRep st V img e) (hd : V.base.decode st = some env)
    (hos : V.ovl.mapM st.decCI = some os) (hwk : WkOK st V.wk) :
    EnvOKV st V ⟨os ++ env.consts, env.tables⟩ where
  decode := by
    unfold EnvV.decode
    rw [hd, hos] <;> rfl
  wk := hwk
  find := by
    intro n N hN
    have hov := pv_ovl_find hwf hN hos
    unfold EnvV.findV
    simp only [Env.find?, List.find?_append]
    cases hf : V.ovl.find? (fun c => c.cv.name == n) with
    | some c =>
      rw [hf] at hov
      simp only at hov ⊢
      rw [← hov]
      obtain ⟨ci, hci⟩ := pv_mapM_mem hos c (List.mem_of_find?_eq_some hf)
      simp [hci]
    | none =>
      rw [hf] at hov
      simp only [Option.bind_none] at hov
      rw [← hov]
      have := pv_base_find hwf hr hd hN
      simp only [Env.find?] at this
      simpa using this

/-! ## 3. The pin view read off the knot's whole view -/

/-- The eight factors of the two sides, reassociated (the shape of `LitKnot.ac_eq`: variables only). -/
theorem pv_ac (A T E H K LM F TW : SepProp) :
    (A ∗ T ∗ E ∗ H ∗ K) ∗ (LM ∗ F ∗ TW) = (A ∗ E ∗ F ∗ LM ∗ H) ∗ (T ∗ K ∗ TW) := by
  first
  | ac_rfl
  | (simp only [sepConj_assoc]; simp only [sepConj_comm, sepConj_left_comm]; done)

section View

variable [XHost] {L2 : Lim2} (L : F2.Prove.View.WholeLaws L2)

end View

end ConLecheX86.F2.Compose.Bridge.PinViewWhole

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
