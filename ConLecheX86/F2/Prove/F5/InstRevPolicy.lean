import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Prove.F5.InstRevPolicy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5

open ConLeche
open_if_ns ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Link
open_if_ns ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## Validity of a memo, and the relation between two walk answers -/

/-- A walk answer read as handle and store (the memo dropped). -/
abbrev hsOf (o : Option (Handle × WS)) : Option (Handle × Store) := o.map (fun x => (x.1, x.2.st))

def MValid (args : Array Handle) (n k : Nat) (s : WS) : Prop :=
  ∀ h c r, s.memo[(h, c)]? = some r → ∀ st₂ : Store, st₂.WF → Ext s.st st₂ → StableAt args n k h c st₂ r

theorem MValid.empty (args : Array Handle) (n k : Nat) (st : Store) : MValid args n k { st := st } := by
  intro h c r he; simp at he

/-- A valid memo stays valid when the store grows, for every state with
the same memo. -/
theorem MValid.of_le {args : Array Handle} {n k : Nat} {s t : WS} (hm : MValid args n k s)
    (hmem : t.memo = s.memo) (hx : Ext s.st t.st) : MValid args n k t := by
  intro h c r he st₂ hwf₂ hx₂
  rw [hmem] at he
  exact hm h c r he st₂ hwf₂ (Ext.trans hx hx₂)

/-- The step `o` gives the handle and the store of the memo-free step `l`, and its memo stays valid. -/
def PolOK (args : Array Handle) (n k : Nat) (o l : Option (Handle × WS)) : Prop :=
  hsOf o = hsOf l ∧ ∀ r s', o = some (r, s') → MValid args n k s'

theorem PolOK.none_eq {args : Array Handle} {n k : Nat} {o l : Option (Handle × WS)} (h : PolOK args n k o l)
    (ho : o = none) : l = none := by
  have h1 := h.1
  rw [ho] at h1
  cases l with
  | none => rfl
  | some q => exact nomatch h1

theorem PolOK.some_eq {args : Array Handle} {n k : Nat} {o l : Option (Handle × WS)} (h : PolOK args n k o l)
    {r : Handle} {s₁ : WS} (ho : o = some (r, s₁)) :
    ∃ t₁, l = some (r, t₁) ∧ t₁.st = s₁.st ∧ MValid args n k s₁ := by
  have h1 := h.1
  rw [ho] at h1
  cases l with
  | none => exact nomatch h1
  | some q =>
    obtain ⟨r', t₁⟩ := q
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, hst⟩ := h1
    exact ⟨t₁, rfl, hst.symm, h.2 _ _ ho⟩

theorem PolOK.nn {args : Array Handle} {n k : Nat} : PolOK args n k none none :=
  ⟨rfl, fun _ _ he => nomatch he⟩

theorem PolOK.leaf {args : Array Handle} {n k : Nat} {s t : WS} (hm : MValid args n k s) (hts : t.st = s.st)
    (x : Handle) : PolOK args n k (some (x, s)) (some (x, t)) :=
  ⟨by simp [hts], fun r s' he => by cases he; exact hm⟩

/-- Two interns of the same node on the same store. -/
theorem PolOK.intern {args : Array Handle} {n k : Nat} {s t : WS} (hm : MValid args n k s) (hwf : s.st.WF)
    (hts : t.st = s.st) (v : NodeE) : PolOK args n k (s.internF2 v) (t.internF2 v) := by
  refine ⟨?_, fun r s' he => ?_⟩
  · unfold WS.internF2
    rw [hts]
    split <;> simp_all
  · obtain ⟨st', hin, rfl⟩ := WS.intern_eqF2 he
    exact hm.of_le rfl (intern_node_2w (v := .e v) hwf hin).2

/-- Sequencing: a first step related, and the continuations related on related answers. -/
theorem PolOK.bind {args : Array Handle} {n k₁ k : Nat} {o l : Option (Handle × WS)}
    {F G : Handle → WS → Option (Handle × WS)} (h1 : PolOK args n k₁ o l)
    (h2 : ∀ r s₁ t₁, o = some (r, s₁) → t₁.st = s₁.st → MValid args n k₁ s₁ → PolOK args n k (F r s₁) (G r t₁)) :
    PolOK args n k (match (generalizing := false) o with | none => none | some (r, s) => F r s)
      (match (generalizing := false) l with | none => none | some (r, s) => G r s) := by
  cases ho : o with
  | none => rw [h1.none_eq ho]; exact PolOK.nn
  | some q =>
    obtain ⟨r, s₁⟩ := q
    obtain ⟨t₁, hl, hst, hm⟩ := h1.some_eq ho
    rw [hl]
    exact h2 r s₁ t₁ ho hst hm

/-! ## The walk -/

/-- The claim at `(k, h)`: from a state with a valid memo, the walk with policy `p` gives the handle and the
store of the memo-free walk from every state on the same store, and leaves a valid memo. -/
def GoPolAt (p : MemoPolicy) (As : Array Expr) (args : Array Handle) (n k : Nat) (h : Handle) : Prop :=
  ∀ (d : Nat) (s : WS) (E : Expr), s.st.WF → ArgsDec s.st args As →
    s.st.decodeE h = some E → MValid args n k s →
    ∀ t : WS, t.st = s.st → PolOK args n k (instRevGoF2 p args n k h d s) (instRevGoF2 memoNever args n k h d t)

theorem enter_pol {p : MemoPolicy} {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : GoPolAt p As args n k c) {d : Nat} {s : WS} {C : Expr} (hwf : s.st.WF)
    (ha : ArgsDec s.st args As) (hc : s.st.decodeE c = some C) (hm : MValid args n k s) {t : WS}
    (hts : t.st = s.st) :
    PolOK args n k (instRevEnterF2 p args n k c d s) (instRevEnterF2 memoNever args n k c d t) := by
  rw [instRevEnterF2, instRevEnterF2, hts]
  by_cases hcut : lbrCut s.st c d = true
  · rw [if_pos hcut, if_pos hcut]; exact PolOK.leaf hm hts c
  · rw [if_neg hcut, if_neg hcut]
    exact hgo d s C hwf ha hc hm t hts

/-- A binder's body: through `enter` below the saturation, as it is from there on. -/
theorem body_pol {p : MemoPolicy} {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : GoPolAt p As args n k c) {d : Nat} {s : WS} {C : Expr} (hwf : s.st.WF)
    (ha : ArgsDec s.st args As) (hc : s.st.decodeE c = some C) (hm : MValid args n k s) {t : WS}
    (hts : t.st = s.st) :
    PolOK args n k (if d < satLbr then instRevEnterF2 p args n k c (d + 1) s else some (c, s))
      (if d < satLbr then instRevEnterF2 memoNever args n k c (d + 1) t else some (c, t)) := by
  by_cases hdl : d < satLbr
  · rw [if_pos hdl, if_pos hdl]; exact enter_pol hgo hwf ha hc hm hts
  · rw [if_neg hdl, if_neg hdl]; exact PolOK.leaf hm hts c

/-- The facts of a `p`-step of `enter`, read off the memo-free step. -/
theorem enter_facts {p : MemoPolicy} {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : GoPolAt p As args n k c) (hsp : GoSpecAtF2 memoNever As args n k c) {d : Nat} {s : WS} {C : Expr}
    (hwf : s.st.WF) (ha : ArgsDec s.st args As) (hc : s.st.decodeE c = some C)
    (hm : MValid args n k s) {r : Handle} {s₁ : WS} (h1 : instRevEnterF2 p args n k c d s = some (r, s₁)) :
    s₁.st.WF ∧ Kept.Grows s.st s₁.st ∧ ArgsDec s₁.st args As ∧
      s₁.st.decodeE r = some (C.instantiateList (vsOf As n k) d) := by
  obtain ⟨t₁, hl, hst, -⟩ := (enter_pol hgo hwf ha hc hm (t := { st := s.st }) rfl).some_eq h1
  obtain ⟨hi₁, hx₁, hr⟩ := enter_specF2 (s := { st := s.st }) hsp ⟨hwf, ha, MemoOK.empty _ _⟩ hc hl
  obtain ⟨hwf', hargs', -⟩ := hi₁
  rw [hst] at hwf' hargs' hx₁ hr
  exact ⟨hwf', hx₁, hargs', hr⟩

/-- The facts of a `p`-step of a binder's body. -/
theorem body_facts {p : MemoPolicy} {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : GoPolAt p As args n k c) (hsp : GoSpecAtF2 memoNever As args n k c) {d : Nat} {s : WS} {C : Expr}
    (hwf : s.st.WF) (ha : ArgsDec s.st args As) (hc : s.st.decodeE c = some C)
    (hm : MValid args n k s) {r : Handle} {s₁ : WS}
    (h1 : (if d < satLbr then instRevEnterF2 p args n k c (d + 1) s else some (c, s)) = some (r, s₁)) :
    s₁.st.WF ∧ Kept.Grows s.st s₁.st ∧ ArgsDec s₁.st args As ∧
      s₁.st.decodeE r = some (C.instantiateList (vsOf As n k) (d + 1)) := by
  obtain ⟨t₁, hl, hst, -⟩ := (body_pol hgo hwf ha hc hm (t := { st := s.st }) rfl).some_eq h1
  obtain ⟨hi₁, hx₁, hr⟩ := body_specF2 (s := { st := s.st }) hsp ⟨hwf, ha, MemoOK.empty _ _⟩ hc hl
  obtain ⟨hwf', hargs', -⟩ := hi₁
  rw [hst] at hwf' hargs' hx₁ hr
  exact ⟨hwf', hx₁, hargs', hr⟩

/-- The facts of a `p`-step of the walk, read off the memo-free step. -/
theorem go_facts {p : MemoPolicy} {As : Array Expr} {args : Array Handle} {n k : Nat} {h : Handle}
    (hn : n ≤ args.size) (hkn : k ≤ n) (hgo : GoPolAt p As args n k h) {d : Nat} {s : WS} {E : Expr}
    (hwf : s.st.WF) (ha : ArgsDec s.st args As)
    (hd : s.st.decodeE h = some E) (hm : MValid args n k s) {r : Handle} {s₁ : WS}
    (h1 : instRevGoF2 p args n k h d s = some (r, s₁)) :
    s₁.st.WF ∧ Kept.Grows s.st s₁.st ∧ ArgsDec s₁.st args As := by
  obtain ⟨t₁, hl, hst, -⟩ := (hgo d s E hwf ha hd hm { st := s.st } rfl).some_eq h1
  obtain ⟨hi₁, hx₁, -⟩ := instRevGo_specF2 (useMemo := memoNever) hn k hkn h d { st := s.st } E r t₁
    ⟨hwf, ha, MemoOK.empty _ _⟩ hd hl
  obtain ⟨hwf', hargs', -⟩ := hi₁
  rw [hst] at hwf' hargs' hx₁
  exact ⟨hwf', hx₁, hargs'⟩

/-- The memo step: a hit is the memo-free answer (validity); a miss records a valid entry
(`instRevGo_stable`). -/
theorem memo_step (p : MemoPolicy) {As : Array Expr} {args : Array Handle} {n k : Nat} (hn : n ≤ args.size)
    (hkn : k ≤ n) {h : Handle} {d : Nat} {s : WS} {E : Expr} {body : WS → Option (Handle × WS)}
    (hwf : s.st.WF) (ha : ArgsDec s.st args As)
    (hd : s.st.decodeE h = some E) (hm : MValid args n k s)
    (hb : ∀ t : WS, t.st = s.st → PolOK args n k (body s) (instRevGoF2 memoNever args n k h d t))
    (t : WS) (hts : t.st = s.st) :
    PolOK args n k (withMemo p h d s body) (instRevGoF2 memoNever args n k h d t) := by
  have hbt := hb t hts
  have hb0 := hb { st := s.st } rfl
  have h0t : hsOf (instRevGoF2 memoNever args n k h d t) = hsOf (instRevGoF2 memoNever args n k h d { st := s.st }) := by
    rw [← hbt.1, hb0.1]
  unfold withMemo
  split
  · cases hmem : s.memo[(h, d)]? with
    | some r =>
      have hs : StableAt args n k h d s.st r := hm h d r hmem s.st hwf (Ext.refl _)
      refine ⟨?_, fun r' s' he => by cases he; exact hm⟩
      rw [h0t]; unfold StableAt at hs; rw [hs]; rfl
    | none =>
      cases hbs : body s with
      | none => exact ⟨by rw [hbt.1.symm, hbs], fun _ _ he => nomatch he⟩
      | some q =>
        obtain ⟨r, s₁⟩ := q
        have h1 : hsOf (instRevGoF2 memoNever args n k h d t) = some (r, s₁.st) := by rw [← hbt.1, hbs]; rfl
        refine ⟨by rw [h1]; rfl, fun r' s' he => ?_⟩
        cases he
        obtain ⟨w, hw, hwst, -⟩ := hb0.some_eq hbs
        have hstab := instRevGo_stable hn k hkn h d { st := s.st } E r w ⟨hwf, ha, MemoOK.empty _ _⟩
          hd hw
        intro h' c' r' hk
        simp only [WS.record, Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i heq
          simp only [beq_iff_eq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          cases hk
          intro st₂ hwf₂ hx₂
          exact hstab { st := st₂ } hwf₂ (by rw [hwst]; exact hx₂)
        · exact (hbt.2 r s₁ hbs) h' c' r' hk
  · exact hbt

theorem go_pol (p : MemoPolicy) {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) :
    ∀ k, k ≤ n → ∀ h, GoPolAt p As args n k h := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro hkn h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s E hwf ha hd hm t hts
  have hnA : n ≤ As.size := ha.1 ▸ hn
  have hsp : ∀ c, GoSpecAtF2 memoNever As args n k c := instRevGo_specF2 hn k hkn
  cases E with
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, hA⟩ := decodeE_app_inv hd
    rw [instRevGoF2]
    simp only [hv, dif_pos hfl, dif_pos hal]
    refine memo_step p hn hkn hwf ha hd hm ?_ t hts
    intro t hts
    rw [instRevGoF2]
    simp only [hts, hv, dif_pos hfl, dif_pos hal, withMemo_never]
    refine PolOK.bind (enter_pol (ihh f hfl) hwf ha hf hm hts) ?_
    intro f' s₁ t₁ h1 hst₁ hm₁
    obtain ⟨hwf₁, hx₁, ha₁, -⟩ := enter_facts (ihh f hfl) (hsp f) hwf ha hf hm h1
    refine PolOK.bind (enter_pol (ihh a hal) hwf₁ ha₁ (decodeE_ext hx₁.ext hA) hm₁ hst₁) ?_
    intro a' s₂ t₂ h2 hst₂ hm₂
    obtain ⟨hwf₂, -, -, -⟩ := enter_facts (ihh a hal) (hsp a) hwf₁ ha₁ (decodeE_ext hx₁.ext hA) hm₁ h2
    exact PolOK.intern hm₂ hwf₂ hst₂ _
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    rw [instRevGoF2, instRevGoF2]
    simp only [hts, hv]
    by_cases hb : i < d
    · rw [if_pos hb, if_pos hb]
      exact PolOK.leaf hm hts h
    rw [if_neg hb, if_neg hb]
    by_cases hj : i - d < k
    · have hlt : i - d < n ∧ n ≤ args.size := ⟨by omega, hn⟩
      simp only [dif_pos hj, dif_pos hlt]
      have hw := ha.2 (n - 1 - (i - d)) (by omega) (by omega)
      split
      · exact PolOK.leaf hm hts _
      · rename_i hc
        have hgoj := ihk (i - d) hj (by omega) (args[n - 1 - (i - d)]'(by omega))
        have hre := hgoj d { s with memo := {} } _ hwf ha hw (MValid.empty _ _ _ _)
          { s with memo := {} } rfl
        refine PolOK.bind hre ?_
        intro r s₁ t₁ h1 hst₁ _
        obtain ⟨-, hx₁, -⟩ := go_facts (s := { s with memo := {} }) hn (by omega) hgoj hwf ha hw
          (MValid.empty _ _ _ _) h1
        exact ⟨by simp [hst₁], fun r' s' he => by cases he; exact hm.of_le rfl hx₁.ext⟩
    · simp only [dif_neg hj]
      exact PolOK.intern hm hwf hts _
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    rw [instRevGoF2, instRevGoF2]
    simp only [hts, hv]
    exact PolOK.leaf hm hts h
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    rw [instRevGoF2, instRevGoF2]
    simp only [hts, hv]
    exact PolOK.leaf hm hts h
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    rw [instRevGoF2, instRevGoF2]
    simp only [hts, hv]
    exact PolOK.leaf hm hts h
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      rw [instRevGoF2, instRevGoF2]
      simp only [hts, hv]
      exact PolOK.leaf hm hts h
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      rw [instRevGoF2, instRevGoF2]
      simp only [hts, hv]
      exact PolOK.leaf hm hts h
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      rw [instRevGoF2, instRevGoF2]
      simp only [hts, hv]
      exact PolOK.leaf hm hts h
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    rw [instRevGoF2]
    simp only [hv, dif_pos htl, dif_pos hbl]
    refine memo_step p hn hkn hwf ha hd hm ?_ t hts
    intro t hts
    rw [instRevGoF2]
    simp only [hts, hv, dif_pos htl, dif_pos hbl, withMemo_never]
    refine PolOK.bind (enter_pol (ihh ty htl) hwf ha ht hm hts) ?_
    intro ty' s₁ t₁ h1 hst₁ hm₁
    obtain ⟨hwf₁, hx₁, ha₁, -⟩ := enter_facts (ihh ty htl) (hsp ty) hwf ha ht hm h1
    refine PolOK.bind (body_pol (ihh b hbl) hwf₁ ha₁ (decodeE_ext hx₁.ext hb) hm₁ hst₁) ?_
    intro b' s₂ t₂ h2 hst₂ hm₂
    obtain ⟨hwf₂, -, -, -⟩ := body_facts (ihh b hbl) (hsp b) hwf₁ ha₁ (decodeE_ext hx₁.ext hb) hm₁ h2
    exact PolOK.intern hm₂ hwf₂ hst₂ _
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    rw [instRevGoF2]
    simp only [hv, dif_pos htl, dif_pos hbl]
    refine memo_step p hn hkn hwf ha hd hm ?_ t hts
    intro t hts
    rw [instRevGoF2]
    simp only [hts, hv, dif_pos htl, dif_pos hbl, withMemo_never]
    refine PolOK.bind (enter_pol (ihh ty htl) hwf ha ht hm hts) ?_
    intro ty' s₁ t₁ h1 hst₁ hm₁
    obtain ⟨hwf₁, hx₁, ha₁, -⟩ := enter_facts (ihh ty htl) (hsp ty) hwf ha ht hm h1
    refine PolOK.bind (body_pol (ihh b hbl) hwf₁ ha₁ (decodeE_ext hx₁.ext hb) hm₁ hst₁) ?_
    intro b' s₂ t₂ h2 hst₂ hm₂
    obtain ⟨hwf₂, -, -, -⟩ := body_facts (ihh b hbl) (hsp b) hwf₁ ha₁ (decodeE_ext hx₁.ext hb) hm₁ h2
    exact PolOK.intern hm₂ hwf₂ hst₂ _
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    rw [instRevGoF2]
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl]
    refine memo_step p hn hkn hwf ha hd hm ?_ t hts
    intro t hts
    rw [instRevGoF2]
    simp only [hts, hv, dif_pos htl, dif_pos hxl, dif_pos hbl, withMemo_never]
    refine PolOK.bind (enter_pol (ihh ty htl) hwf ha ht hm hts) ?_
    intro ty' s₁ t₁ h1 hst₁ hm₁
    obtain ⟨hwf₁, hx₁, ha₁, -⟩ := enter_facts (ihh ty htl) (hsp ty) hwf ha ht hm h1
    refine PolOK.bind (enter_pol (ihh x hxl) hwf₁ ha₁ (decodeE_ext hx₁.ext hx) hm₁ hst₁) ?_
    intro x' s₂ t₂ h2 hst₂ hm₂
    obtain ⟨hwf₂, hx₂, ha₂, -⟩ := enter_facts (ihh x hxl) (hsp x) hwf₁ ha₁ (decodeE_ext hx₁.ext hx) hm₁ h2
    have hb₂ := decodeE_ext (Kept.Grows.trans hx₁ hx₂).ext hb
    refine PolOK.bind (body_pol (ihh b hbl) hwf₂ ha₂ hb₂ hm₂ hst₂) ?_
    intro b' s₃ t₃ h3 hst₃ hm₃
    obtain ⟨hwf₃, -, -, -⟩ := body_facts (ihh b hbl) (hsp b) hwf₂ ha₂ hb₂ hm₂ h3
    exact PolOK.intern hm₃ hwf₃ hst₃ _
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, -, he⟩ := decodeE_proj_inv hd
    rw [instRevGoF2]
    simp only [hv, dif_pos hel]
    refine memo_step p hn hkn hwf ha hd hm ?_ t hts
    intro t hts
    rw [instRevGoF2]
    simp only [hts, hv, dif_pos hel, withMemo_never]
    refine PolOK.bind (enter_pol (ihh eh hel) hwf ha he hm hts) ?_
    intro e' s₁ t₁ h1 hst₁ hm₁
    obtain ⟨hwf₁, -, -, -⟩ := enter_facts (ihh eh hel) (hsp eh) hwf ha he hm h1
    exact PolOK.intern hm₁ hwf₁ hst₁ _

/-! ## The results -/

/-- **The top level does not depend on the memo policy** (`instRevRangeW` starts its walk with an empty memo,
which is valid): `instRevRangeW p = instRevRangeW memoNever`, handle AND store, for every policy `p`, from a
well-formed store where the argument handles decode. -/
theorem instRevRangeW_policy (p : MemoPolicy) {st : Store} {e : Handle} {args : Array Handle}
    {As : Array Expr} {s n d : Nat} (hwf : st.WF) (ha : ArgsDec st args As) :
    instRevRangeWF2 p st e args s n d = instRevRangeWF2 memoNever st e args s n d := by
  unfold instRevRangeWF2
  simp only
  by_cases h0 : min n args.size - s = 0
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0]
  by_cases hcut : lbrCut st e d = true
  · rw [if_pos hcut, if_pos hcut]
  rw [if_neg hcut, if_neg hcut]
  by_cases hdl : d < satLbr
  · rw [if_pos hdl, if_pos hdl]
    cases hE : st.decodeE e with
    | none =>
      have hv : st.viewE? e = none := by
        cases hv : st.viewE? e with
        | none => rfl
        | some v =>
          have := decodeE_isSome_of_view hwf hv
          rw [hE] at this
          exact absurd this (by simp)
      rw [instRevGoF2, instRevGoF2]
      simp only [hv]
    | some E =>
      have h1 := (go_pol p (Nat.min_le_right n args.size) (min n args.size - s) (Nat.sub_le _ _) e d { st := st }
        E hwf ha hE (MValid.empty _ _ _ _) { st := st } rfl).1
      generalize instRevGoF2 p args (min n args.size) (min n args.size - s) e d { st := st } = P at h1 ⊢
      generalize instRevGoF2 memoNever args (min n args.size) (min n args.size - s) e d { st := st } = Q at h1 ⊢
      rcases P with _ | ⟨r, w⟩ <;> rcases Q with _ | ⟨r', w'⟩ <;> simp_all
  · rw [if_neg hdl, if_neg hdl]

end ConLecheX86.F2.Prove.F5.InstRevPolicy
