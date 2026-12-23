import ConLecheX86.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkInternAux

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ]

/-- `omega` after `Handle` is unfolded to `Nat` (omega does not see through the abbreviation). -/
macro "cgomega" : tactic => `(tactic| ((try dsimp only [ConLecheX86.Model.Handle] at *) <;> omega))

theorem cgm_entry_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v := by
  unfold Store.viewE? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    simp only [hn, Option.map_some] at hv
    refine ⟨ent, rfl, ?_⟩
    revert hv
    cases ent.node <;> simp

theorem cgm_node_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st.node? h = some (.e v) := by
  obtain ⟨ent, he, hn⟩ := cgm_entry_of_viewE hv
  unfold Store.node?; rw [he]; simp [hn]

theorem cgm_words_e_ge (v : NodeE) : 3 ≤ (Node.e v).words := by
  cases v <;> simp only [Node.words] <;> (try split) <;> omega

theorem cgm_viewE_of_decodeE {st : Store} {c : Handle} (hd : (st.decodeE c).isSome) : (st.viewE? c).isSome := by
  rw [Store.decodeE.eq_def] at hd
  cases hc : st.viewE? c with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

theorem cgm_opt2_isSome_iff {α β γ : Type} (f : α → β → γ) (a : Option α) (b : Option β) :
    (opt2 f a b).isSome ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp [opt2]

theorem cgm_viewE_child {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    {c : Handle} (hc : c ∈ (Node.e v).kids) (hce : (st.viewE? c).isSome) : c + 3 ≤ h := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hce
  obtain ⟨entc, hec, hnc⟩ := cgm_entry_of_viewE hw
  obtain ⟨ent, he, hn⟩ := cgm_entry_of_viewE hv
  have hlt : c < h := hwf.kids_lt (cgm_node_of_viewE hv) c hc
  have ha := hwf.apart c entc h ent hec he hlt
  rw [hnc] at ha
  exact Nat.le_trans (Nat.add_le_add_left (cgm_words_e_ge w) c) ha

theorem cgm_echild2 {st : Store} (hwf : st.WF) {h f a : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hk : v = .app f a ∨ v = .lam f a ∨ v = .forallE f a) :
    (st.viewE? f).isSome ∧ (st.viewE? a).isSome ∧ f + 3 ≤ h ∧ a + 3 ≤ h := by
  have hd := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd
  have hfa : (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
    rcases hk with rfl | rfl | rfl <;> exact (cgm_opt2_isSome_iff _ _ _).1 hd
  have hf := cgm_viewE_of_decodeE hfa.1
  have ha := cgm_viewE_of_decodeE hfa.2
  have hmf : f ∈ (Node.e v).kids := by rcases hk with rfl | rfl | rfl <;> simp [Node.kids]
  have hma : a ∈ (Node.e v).kids := by rcases hk with rfl | rfl | rfl <;> simp [Node.kids]
  exact ⟨hf, ha, cgm_viewE_child hwf hv hmf hf, cgm_viewE_child hwf hv hma ha⟩

theorem cgm_lt_cap {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    1 ≤ h ∧ h + (Node.e v).words ≤ st.cap := by
  obtain ⟨ent, he, hn⟩ := cgm_entry_of_viewE hv
  obtain ⟨h1, h2⟩ := hwf.span h ent he
  rw [hn] at h2
  exact ⟨h1, Nat.le_trans h2 hwf.top_le⟩

theorem cgm_kid_lt {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    {c : Handle} (hc : c ∈ (Node.e v).kids) : c < 2 ^ 32 := by
  have hlt : (c : Nat) < (h : Nat) := hwf.kids_lt (cgm_node_of_viewE hv) c hc
  obtain ⟨-, h2⟩ := cgm_lt_cap hwf hv
  have h3 : st.cap ≤ 2 ^ 32 := hwf.cap_le
  have h4 := cgm_words_e_ge v
  have h5 : (h : Nat) + 3 ≤ st.cap := Nat.le_trans (Nat.add_le_add_left h4 h) h2
  cgomega

open ConLecheX86.Link.Ind.Facts

theorem cgAppFnP_app {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) :
    cgAppFnP st h = cgAppFnP st f := by
  have hlt : f < h := by
    have := (cgm_echild2 hwf hv (Or.inl rfl)).2.2.1
    cgomega
  rw [cgAppFnP]; simp [hv, hlt]

theorem cgAppFnP_not_app {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : cgAppFnP st h = h := by
  rw [cgAppFnP, hv]
  cases v <;> simp_all

theorem cgAppFnP_node {st : Store} (hwf : st.WF) {h : Handle} (hv : (st.viewE? h).isSome) :
    (st.viewE? (cgAppFnP st h)).isSome := by
  induction h using Nat.strongRecOn with
  | _ h ih =>
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hv
    by_cases happ : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := happ
      rw [cgAppFnP_app hwf hv']
      obtain ⟨h1, -, h3, -⟩ := cgm_echild2 hwf hv' (Or.inl rfl)
      exact ih f (by cgomega) h1
    · rw [cgAppFnP_not_app hv' (fun f a he => happ ⟨f, a, he⟩)]
      exact hv

theorem cgStripP_node {st : Store} (hwf : st.WF) {n : Nat} {h b : Handle} (hv : (st.viewE? h).isSome)
    (hb : cgStripP st n h = some b) : (st.viewE? b).isSome := by
  induction n generalizing h with
  | zero => simp only [cgStripP, Option.some.injEq] at hb; subst hb; exact hv
  | succ n ih =>
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hv
    simp only [cgStripP, hv'] at hb
    cases v with
    | forallE ty b' => exact ih (cgm_echild2 hwf hv' (Or.inr (Or.inr rfl))).2.1 hb
    | _ => simp at hb

omit [IndCtx σ] in
theorem cgm_bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s1 : σ} {a : α}
    (h : x s = .ok (a, s1)) : (x >>= f) s = f a s1 := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

theorem cgm_strip_aux : ∀ (n : Nat) {s s' : σ} {h : Handle} {r : Option (List Handle × Handle)},
    (stripPis n h : AM σ _) s = .ok (r, s') →
    s' = s ∧ bodyOr0 r = (cgStripP (IndCtx.store s) n h).getD 0
  | 0, s, s', h, r, hr => by
    simp only [Ind.stripPis] at hr
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok hr
    exact ⟨rfl, rfl⟩
  | k + 1, s, s', h, r, hr => by
    simp only [Ind.stripPis] at hr
    obtain ⟨t, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨hs1, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h1
    subst s1
    by_cases ht : ExprOpsAux.tagV v = .forallE
    · obtain ⟨ty, b, rfl⟩ := ExprOpsAux.tagV_forallE ht
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
      rw [ExprOpsAux.viewBind_apply, hv] at h3
      cases h3
      obtain ⟨o2, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
      obtain ⟨hs3, ih⟩ := cgm_strip_aux k h5
      subst s3
      have hc : cgStripP (IndCtx.store s) (k + 1) h = cgStripP (IndCtx.store s) k b := by
        simp only [cgStripP, hv]
      cases o2 with
      | none =>
        obtain ⟨rfl, hs'⟩ := ExprOpsAux.pure_ok h6
        exact ⟨hs', by rw [hc, ← ih]⟩
      | some p =>
        obtain ⟨rfl, hs'⟩ := ExprOpsAux.pure_ok h6
        exact ⟨hs', by rw [hc, ← ih]; rfl⟩
    · rw [ite_eq_right (by simpa using ht)] at h2
      obtain ⟨rfl, hs'⟩ := ExprOpsAux.pure_ok h2
      refine ⟨hs', ?_⟩
      simp only [cgStripP, hv]
      cases v <;> simp_all [ExprOpsAux.tagV, bodyOr0]

theorem cg_strip_body {s s' : σ} {n : Nat} {h : Handle} {r : Option (List Handle × Handle)}
    (hwf : (IndCtx.store s).WF) (hv : ((IndCtx.store s).viewE? h).isSome)
    (hr : (stripPis n h : AM σ _) s = .ok (r, s')) :
    bodyOr0 r = (cgStripP (IndCtx.store s) n h).getD 0 :=
  (cgm_strip_aux n hr).2

theorem cg_findIdx_some {l : List Nat} {n i : Nat} (hi : i < l.length) (hpre : ∀ i', i' < i → l.getD i' 0 ≠ n)
    (heq : l.getD i 0 = n) : l.findIdx? (· == n) = some i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.findIdx?_cons]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at heq
      simp [heq]
    | succ i =>
      have ha : a ≠ n := by have := hpre 0 (by omega); simpa using this
      have := ih (i := i) (by simp at hi; omega) (fun i' hi' => by have := hpre (i' + 1) (by omega); simpa using this)
        (by simpa using heq)
      simp [ha, this]

theorem cg_findIdx_none {l : List Nat} {n : Nat} (hall : ∀ i', i' < l.length → l.getD i' 0 ≠ n) :
    l.findIdx? (· == n) = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findIdx?_cons]
    have ha : a ≠ n := by have := hall 0 (by simp); simpa using this
    have := ih (fun i' hi' => by have := hall (i' + 1) (by simp; omega); simpa using this)
    simp [ha, this]

/-! ## The block's constructors against the BLOCK words -/

open ConLecheX86.Prove.F1.Decl

/-- A CTOR member's constructor triple as `blockSplitCtors` lists it. -/
def cgm_ctorOf : CInfoH → CValH × Nat × Nat
  | .ctorInfo cv nP nF _ => (cv, nP, nF)
  | _ => default

theorem cgm_splitRecs : ∀ l : List CInfoH, (∀ i (hi : i < l.length), ciKind l[i] = 3) →
    ∃ rs, blockSplitRecs l = some rs
  | [], _ => ⟨[], rfl⟩
  | m :: l, h => by
    have h0 := h 0 (by simp)
    obtain ⟨rs, hrs⟩ := cgm_splitRecs l (fun i hi => by
      have := h (i + 1) (by simp; omega); simpa using this)
    cases m <;> simp [ciKind] at h0
    simp only [blockSplitRecs, hrs]
    exact ⟨_, rfl⟩

theorem cgm_splitCtors : ∀ (l : List CInfoH) (c : Nat),
    (∀ i (hi : i < l.length), ciKind l[i] = if i < c then 2 else 3) →
    ∃ rs, blockSplitCtors l = some ((l.take c).map cgm_ctorOf, rs)
  | [], c, _ => ⟨[], by simp [blockSplitCtors, blockSplitRecs]⟩
  | m :: l, 0, h => by
    obtain ⟨rs, hrs⟩ := cgm_splitRecs (m :: l) (fun i hi => by simpa using h i hi)
    have h0 := h 0 (by simp)
    cases m <;> simp [ciKind] at h0
    exact ⟨rs, by simp only [blockSplitCtors, hrs, List.take_zero, List.map_nil]⟩
  | m :: l, c + 1, h => by
    have h0 := h 0 (by simp)
    obtain ⟨rs, hrs⟩ := cgm_splitCtors l c (fun i hi => by
      have := h (i + 1) (by simp; omega); simpa using this)
    cases m <;> simp [ciKind] at h0
    exact ⟨rs, by simp [blockSplitCtors, hrs, cgm_ctorOf]⟩

theorem cgm_split : ∀ (l : List CInfoH) (t c : Nat),
    (∀ i (hi : i < l.length), ciKind l[i] = if i < t then 1 else if i < t + c then 2 else 3) →
    ∃ ts rs, blockSplit l = some (ts, ((l.drop t).take c).map cgm_ctorOf, rs)
  | [], t, c, _ => ⟨[], [], by cases t <;> simp [blockSplit, blockSplitCtors, blockSplitRecs]⟩
  | m :: l, 0, c, h => by
    obtain ⟨rs, hrs⟩ := cgm_splitCtors (m :: l) c (fun i hi => by simpa using h i hi)
    have h0 := h 0 (by simp)
    cases m <;> simp [ciKind] at h0 <;>
      first
        | (exfalso; split at h0 <;> omega)
        | exact ⟨[], rs, by simp [blockSplit, hrs]⟩
  | m :: l, t + 1, c, h => by
    have h0 := h 0 (by simp)
    obtain ⟨ts, rs, hrs⟩ := cgm_split l t c (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]
      by_cases h1 : i < t
      · simp [h1]
      · by_cases h2 : i < t + c
        · simp [h1, h2]; omega
        · simp [h1, h2]; omega)
    cases m <;> simp [ciKind] at h0
    simp only [blockSplit, hrs]
    exact ⟨_, rs, rfl⟩

theorem cgm_ciWords {c : CInfoH} (h : ciKind c ≠ 3) : ciWords c = 4 := by
  cases c <;> simp_all [ciKind, ciWords]

theorem cgm_memberAt {ws : List (BitVec 64)} {top : Nat} : ∀ (l : List CInfoH) (p i : Nat) (hi : i < l.length),
    MembersAt ws top p l → (∀ i' (h' : i' < i), ciWords (l[i']'(by omega)) = 4) →
    MemberAt ws top (p + 4 * i) l[i]
  | [], _, _, hi, _, _ => by simp at hi
  | m :: l, p, 0, _, hm, _ => by simpa using hm.1
  | m :: l, p, i + 1, hi, hm, hw => by
    have h0 : ciWords m = 4 := by simpa using hw 0 (by omega)
    have hm2 := hm.2
    rw [h0] at hm2
    have := cgm_memberAt l (p + 4) i (by simp at hi; omega) hm2 (fun i' h' => by
      simpa using hw (i' + 1) (by omega))
    rw [show p + 4 * (i + 1) = p + 4 + 4 * i by omega]
    simpa using this

theorem cgm_membersWords_ge : ∀ l : List CInfoH, 4 * l.length ≤ membersWords l
  | [] => by simp [membersWords]
  | m :: l => by
    have := cgm_membersWords_ge l
    have : 4 ≤ ciWords m := by cases m <;> simp [ciWords]
    simp only [membersWords, List.length_cons]; omega

/-! ## The model's answer -/

theorem cgm_tagOf_run {s : σ} {h : Handle} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (Ind.tagOf h : AM σ ETag) s = .ok (ExprOpsAux.tagV v, s) := by
  rw [ExprOpsAux.tagOf_apply, hv]

theorem cgm_viewConst_apply (h : Handle) (s : σ) :
    (viewConst h : AM σ (Option (Handle × Handle))) s =
      .ok (match (IndCtx.store s).viewE? h with | some (.const n us) => some (n, us) | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with | some (.const n us) => pure (some (n, us)) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem cgm_stripPis_total : ∀ (n : Nat) {s : σ} {h : Handle}, (IndCtx.store s).WF →
    ((IndCtx.store s).viewE? h).isSome →
    ∃ r, (stripPis n h : AM σ _) s = .ok (r, s) ∧ r.map Prod.snd = cgStripP (IndCtx.store s) n h
  | 0, s, h, _, _ => ⟨some ([], h), rfl, rfl⟩
  | n + 1, s, h, hwf, hv => by
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hv
    simp only [Ind.stripPis]
    rw [cgm_bind_run (cgm_tagOf_run hv')]
    by_cases hf : ∃ ty b, v = .forallE ty b
    · obtain ⟨ty, b, rfl⟩ := hf
      rw [show (ExprOpsAux.tagV (NodeE.forallE ty b) == ETag.forallE) = true from rfl, if_pos rfl,
        cgm_bind_run (ExprOpsAux.viewBind_apply h s)]
      simp only [hv']
      have hb := (cgm_echild2 hwf hv' (Or.inr (Or.inr rfl))).2.1
      obtain ⟨r, hr, hm⟩ := cgm_stripPis_total n hwf hb
      rw [cgm_bind_run hr]
      cases r with
      | none => exact ⟨none, rfl, by simp only [cgStripP, hv', ← hm] <;> rfl⟩
      | some p => exact ⟨some (ty :: p.1, p.2), rfl, by simp only [cgStripP, hv', ← hm] <;> rfl⟩
    · have hne : (ExprOpsAux.tagV v == ETag.forallE) = false := by
        cases v <;> simp_all [ExprOpsAux.tagV]
      rw [hne, if_neg (by simp)]
      refine ⟨none, rfl, ?_⟩
      simp only [cgStripP, hv']
      cases v <;> simp_all

theorem cgm_getAppFn_run : ∀ (fuel : Nat) {s : σ} {h : Handle}, (IndCtx.store s).WF →
    ((IndCtx.store s).viewE? h).isSome → h < 3 * fuel →
    (Ind.getAppFn fuel h : AM σ Handle) s = .ok (cgAppFnP (IndCtx.store s) h, s)
  | 0, _, _, _, _, hlt => by simp at hlt
  | fuel + 1, s, h, hwf, hv, hlt => by
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hv
    simp only [Ind.getAppFn]
    rw [cgm_bind_run (cgm_tagOf_run hv')]
    by_cases happ : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := happ
      rw [show (ExprOpsAux.tagV (NodeE.app f a) == ETag.app) = true from rfl, if_pos rfl,
        cgm_bind_run (ExprOpsAux.viewApp_apply h s)]
      simp only [hv']
      obtain ⟨h1, -, h3, -⟩ := cgm_echild2 hwf hv' (Or.inl rfl)
      rw [cgm_getAppFn_run fuel hwf h1 (by cgomega), cgAppFnP_app hwf hv']
    · have hne : (ExprOpsAux.tagV v == ETag.app) = false := by
        cases v <;> simp_all [ExprOpsAux.tagV]
      rw [hne, if_neg (by simp), cgAppFnP_not_app hv' (fun f a he => happ ⟨f, a, he⟩)]
      rfl

theorem cgm_memberIdx_run {s : σ} {names : List Handle} {lvls e : Handle}
    (hv : ((IndCtx.store s).viewE? e).isSome) :
    (memberIdxAt? names lvls e : AM σ (Option Nat)) s = .ok (cgMemberIdxP (IndCtx.store s) names lvls e, s) := by
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hv
  simp only [memberIdxAt?]
  rw [cgm_bind_run (cgm_tagOf_run hv')]
  by_cases hc : ∃ n us, v = .const n us
  · obtain ⟨n, us, rfl⟩ := hc
    rw [show (ExprOpsAux.tagV (NodeE.const n us) == ETag.const) = true from rfl, if_pos rfl,
      cgm_bind_run (cgm_viewConst_apply e s)]
    simp only [hv', cgMemberIdxP]
    split <;> rfl
  · have hne : (ExprOpsAux.tagV v == ETag.const) = false := by
      cases v <;> simp_all [ExprOpsAux.tagV]
    rw [hne, if_neg (by simp)]
    simp only [cgMemberIdxP, hv']
    cases v <;> simp_all <;> rfl

theorem cgm_ctorMember_run {s : σ} {names : List Handle} {lvls : Handle} {nP : Nat} {c : CValH × Nat}
    (hwf : (IndCtx.store s).WF) (hv : ((IndCtx.store s).viewE? c.1.type).isSome) :
    (ctorMember? names lvls nP c : AM σ (Option Nat)) s = .ok (cgMemberP (IndCtx.store s) names lvls nP c, s) := by
  obtain ⟨r, hr, hm⟩ := cgm_stripPis_total (nP + c.2) hwf hv
  simp only [ctorMember?]
  rw [cgm_bind_run hr]
  cases r with
  | none =>
    simp only [cgMemberP, ← hm, Option.map_none]
    rfl
  | some q =>
    simp only [cgMemberP, ← hm, Option.map_some]
    have hq := cgStripP_node hwf hv hm.symm
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hq
    have hcap := (cgm_lt_cap hwf hw).2
    have hwords := cgm_words_e_ge w
    have hcl := hwf.cap_le
    rw [cgm_bind_run (cgm_getAppFn_run coreWalkFuel hwf hq (by simp only [coreWalkFuel]; cgomega))]
    exact cgm_memberIdx_run (cgAppFnP_node hwf hq)

omit [IndCtx σ] in
theorem cgm_filterAuxM_run {α : Type} {p : α → AM σ Bool} {q : α → Bool} {s : σ} :
    ∀ (l acc : List α), (∀ c ∈ l, p c s = .ok (q c, s)) →
      List.filterAuxM p l acc s = .ok ((l.filter q).reverse ++ acc, s)
  | [], acc, _ => by simp only [List.filterAuxM, List.filter_nil, List.reverse_nil, List.nil_append]; rfl
  | a :: l, acc, h => by
    simp only [List.filterAuxM]
    rw [cgm_bind_run (h a (by simp)), cgm_filterAuxM_run l _ (fun c hc => h c (by simp [hc]))]
    cases hq : q a <;> simp [hq]

omit [IndCtx σ] in
theorem cgm_filterM_run {α : Type} {p : α → AM σ Bool} {q : α → Bool} {s : σ} (l : List α)
    (h : ∀ c ∈ l, p c s = .ok (q c, s)) : l.filterM p s = .ok (l.filter q, s) := by
  unfold List.filterM
  rw [cgm_bind_run (cgm_filterAuxM_run l [] h)]
  simp only [List.append_nil, List.reverse_reverse]
  rfl

omit [IndCtx σ] in
theorem cgm_mapM_run {α β : Type} {f : α → AM σ β} {g : α → β} {s : σ} :
    ∀ (l : List α), (∀ a ∈ l, f a s = .ok (g a, s)) → l.mapM f s = .ok (l.map g, s)
  | [], _ => by rw [List.mapM_nil]; rfl
  | a :: l, h => by
    rw [List.mapM_cons, cgm_bind_run (h a (by simp)), cgm_bind_run (cgm_mapM_run l (fun c hc => h c (by simp [hc])))]
    rfl

/-! ## Counting the groups -/

end ConLecheX86.Prove.F11.Blk
