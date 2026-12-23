import ConLecheX86.Hand.Lp.Mask
import ConLecheX86.Hand.Lp.Used
import ConLecheX86.M4a.WalksLink
import ConLecheX86.M1.LinkRestrict

open Kraken.X64

namespace ConLecheX86.Hand.Lp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-! ## 1. The names used below a handle -/

/-- The level-parameter name handles the walk `lpGoL` reads below the LEVEL handle `h`. -/
def usedL (st : Store) (h : Handle) : Option (List Handle) :=
  if !st.hasLP h then some []
  else
    match st.viewL? h with
    | some .zero => some []
    | some (.succ u) => if _hu : u < h then usedL st u else none
    | some (.max u v) =>
      if _hu : u < h then if _hv : v < h then opt2 (· ++ ·) (usedL st u) (usedL st v)
      else none else none
    | some (.imax u v) =>
      if _hu : u < h then if _hv : v < h then opt2 (· ++ ·) (usedL st u) (usedL st v)
      else none else none
    | some (.param n) => some [n]
    | none => none
termination_by h

/-- The names `lpGoLL` reads below a list of LEVEL handles. -/
def usedLL (st : Store) : List Handle → Option (List Handle)
  | [] => some []
  | u :: us => opt2 (· ++ ·) (usedL st u) (usedLL st us)

/-- The names `lpGoLs` reads below the LEVEL-LIST handle `h`. -/
def usedLs (st : Store) (h : Handle) : Option (List Handle) :=
  if !st.hasLP h then some []
  else
    match st.viewLs? h with
    | some us => usedLL st us
    | none => none

/-- The level-parameter name handles the walk `lpGoE` reads below the EXPRESSION handle `h`. -/
def usedE (st : Store) (h : Handle) : Option (List Handle) :=
  if !st.hasLP h then some []
  else
    match st.viewE? h with
    | some (.bvar _) => some []
    | some (.fvar _ ty) => if _hty : ty < h then usedE st ty else none
    | some (.sort u) => usedL st u
    | some (.const _ us) => usedLs st us
    | some (.app f a) =>
      if _hf : f < h then if _ha : a < h then opt2 (· ++ ·) (usedE st f) (usedE st a)
      else none else none
    | some (.lam ty b) =>
      if _hty : ty < h then if _hb : b < h then opt2 (· ++ ·) (usedE st ty) (usedE st b)
      else none else none
    | some (.forallE ty b) =>
      if _hty : ty < h then if _hb : b < h then opt2 (· ++ ·) (usedE st ty) (usedE st b)
      else none else none
    | some (.letE ty v b) =>
      if _hty : ty < h then if _hv : v < h then if _hb : b < h then
        opt2 (· ++ ·) (usedE st ty) (opt2 (· ++ ·) (usedE st v) (usedE st b))
      else none else none else none
    | some (.natLit _) => some []
    | some (.strLit _) => some []
    | some (.proj _ _ e) => if _he : e < h then usedE st e else none
    | none => none
termination_by h

/-! ### Views and the cutoff -/

section Views

variable {st : Store} {h : Handle}

theorem usedE_view {N : List Handle} (hlp : st.hasLP h = true) (hN : usedE st h = some N) :
    ∃ v, st.viewE? h = some v := by
  rw [usedE] at hN
  simp only [hlp, Bool.not_true, Bool.false_eq_true, ite_false] at hN
  cases hv : st.viewE? h with
  | none => rw [hv] at hN; simp at hN
  | some v => exact ⟨v, rfl⟩

theorem usedL_view {N : List Handle} (hlp : st.hasLP h = true) (hN : usedL st h = some N) :
    ∃ v, st.viewL? h = some v := by
  rw [usedL] at hN
  simp only [hlp, Bool.not_true, Bool.false_eq_true, ite_false] at hN
  cases hv : st.viewL? h with
  | none => rw [hv] at hN; simp at hN
  | some v => exact ⟨v, rfl⟩

theorem usedLs_view {N : List Handle} (hlp : st.hasLP h = true) (hN : usedLs st h = some N) :
    ∃ v, st.viewLs? h = some v := by
  unfold usedLs at hN
  simp only [hlp, Bool.not_true, Bool.false_eq_true, ite_false] at hN
  cases hv : st.viewLs? h with
  | none => rw [hv] at hN; simp at hN
  | some v => exact ⟨v, rfl⟩

end Views

/-! ## 2. The walk answers the subset test of its used names (no hypothesis on the store) -/

/-- What a visited handle satisfies: at each kind, its used names are all in `ps`. -/
def Good (st : Store) (ps : List Handle) (x : Handle) : Prop :=
  (∀ N, usedE st x = some N → N.all (ps.contains ·) = true) ∧
  (∀ N, usedL st x = some N → N.all (ps.contains ·) = true) ∧
  (∀ N, usedLs st x = some N → N.all (ps.contains ·) = true)

/-- The visited-set invariant of the level-parameter walk. -/
def VisOK (st : Store) (ps : List Handle) (vis : HSet) : Prop :=
  ∀ x, vis.contains x = true → Good st ps x

theorem VisOK.empty (st : Store) (ps : List Handle) : VisOK st ps {} := by
  intro x hx; simp at hx

theorem VisOK.insert {st : Store} {ps : List Handle} {vis : HSet} {x : Handle} (hv : VisOK st ps vis)
    (hg : Good st ps x) : VisOK st ps (vis.insert x) := by
  intro y hy
  rw [Std.HashSet.contains_insert] at hy
  rcases Bool.or_eq_true_iff.mp hy with hy | hy
  · have : x = y := by simpa using hy
    subst this; exact hg
  · exact hv y hy

section GoodOf

variable {st : Store} {ps : List Handle} {x : Handle} {N : List Handle}

theorem Good.ofE (hN : usedE st x = some N) (hlp : st.hasLP x = true)
    (hall : N.all (ps.contains ·) = true) : Good st ps x := by
  obtain ⟨v, hv⟩ := usedE_view hlp hN
  refine ⟨fun N' h' => ?_, fun N' h' => ?_, fun N' h' => ?_⟩
  · rw [hN] at h'; cases h'; exact hall
  · obtain ⟨w, hw⟩ := usedL_view hlp h'; exact (viewE_viewL hv hw).elim
  · obtain ⟨w, hw⟩ := usedLs_view hlp h'; exact (viewE_viewLs hv hw).elim

theorem Good.ofL (hN : usedL st x = some N) (hlp : st.hasLP x = true)
    (hall : N.all (ps.contains ·) = true) : Good st ps x := by
  obtain ⟨v, hv⟩ := usedL_view hlp hN
  refine ⟨fun N' h' => ?_, fun N' h' => ?_, fun N' h' => ?_⟩
  · obtain ⟨w, hw⟩ := usedE_view hlp h'; exact (viewE_viewL hw hv).elim
  · rw [hN] at h'; cases h'; exact hall
  · obtain ⟨w, hw⟩ := usedLs_view hlp h'; exact (viewL_viewLs hv hw).elim

theorem Good.ofLs (hN : usedLs st x = some N) (hlp : st.hasLP x = true)
    (hall : N.all (ps.contains ·) = true) : Good st ps x := by
  obtain ⟨v, hv⟩ := usedLs_view hlp hN
  refine ⟨fun N' h' => ?_, fun N' h' => ?_, fun N' h' => ?_⟩
  · obtain ⟨w, hw⟩ := usedE_view hlp h'; exact (viewE_viewLs hw hv).elim
  · obtain ⟨w, hw⟩ := usedL_view hlp h'; exact (viewL_viewLs hw hv).elim
  · rw [hN] at h'; cases h'; exact hall

end GoodOf

/-- Sequencing, forward: a first part that answers `p` and a rest that answers `q` answer `p && q`. -/
theorem seqW_ex {σ : Type} {Inv : σ → Prop} {r : Option (Bool × σ)} {k : σ → Option (Bool × σ)}
    {p q : Bool} (hr : ∃ s, r = some (p, s) ∧ Inv s)
    (hk : ∀ s, Inv s → p = true → ∃ s', k s = some (q, s') ∧ Inv s') :
    ∃ s', seqW r k = some (p && q, s') ∧ Inv s' := by
  obtain ⟨s, rfl, hs⟩ := hr
  cases p with
  | false => exact ⟨s, rfl, hs⟩
  | true =>
    simp only [seqW, Bool.true_and]
    exact hk s hs rfl

theorem lpGoL_used {st : Store} {ps : List Handle} :
    ∀ (h : Handle) (N : List Handle) (vis : HSet), usedL st h = some N → VisOK st ps vis →
      ∃ vis', lpGoL st ps h vis = some (N.all (ps.contains ·), vis') ∧ VisOK st ps vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro N vis hN hvis
  have hN0 := hN
  rw [usedL] at hN
  rw [lpGoL]
  by_cases hlp : st.hasLP h = false
  · simp only [hlp, Bool.not_false, ite_true, Option.some.injEq] at hN ⊢
    subst hN; exact ⟨vis, by simp, hvis⟩
  have hlp' : st.hasLP h = true := by simpa using hlp
  simp only [hlp', Bool.not_true, Bool.false_eq_true, ite_false] at hN ⊢
  by_cases hc : vis.contains h = true
  · simp only [hc, ite_true]
    exact ⟨vis, by rw [(hvis h hc).2.1 N hN0], hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false]
  cases hv : st.viewL? h with
  | none => rw [hv] at hN; simp at hN
  | some v =>
    rw [hv] at hN
    cases v with
    | zero =>
      simp only [Option.some.injEq] at hN
      subst hN; exact ⟨vis, by simp, hvis⟩
    | succ a =>
      by_cases ha : a < h
      · simp only [ha, dite_true] at hN ⊢
        have := seqW_ex (Inv := VisOK st ps) (q := true) (ih a ha N vis hN hvis)
          (fun s hs hp => ⟨_, rfl, hs.insert (Good.ofL hN0 hlp' hp)⟩)
        simpa using this
      · simp [ha] at hN
    | max a c =>
      by_cases ha : a < h
      · by_cases hc' : c < h
        · simp only [ha, hc', dite_true, wk_opt2_eq_some] at hN ⊢
          obtain ⟨A, C, hA, hC, rfl⟩ := hN
          have := seqW_ex (Inv := VisOK st ps) (ih a ha A vis hA hvis)
            (fun s hs hp => seqW_ex (q := true) (ih c hc' C s hC hs)
              (fun s' hs' hq => ⟨_, rfl, hs'.insert (Good.ofL hN0 hlp'
                (by simp only [List.all_append, hp, hq, Bool.and_self]))⟩))
          simpa [List.all_append] using this
        · simp [ha, hc'] at hN
      · simp [ha] at hN
    | imax a c =>
      by_cases ha : a < h
      · by_cases hc' : c < h
        · simp only [ha, hc', dite_true, wk_opt2_eq_some] at hN ⊢
          obtain ⟨A, C, hA, hC, rfl⟩ := hN
          have := seqW_ex (Inv := VisOK st ps) (ih a ha A vis hA hvis)
            (fun s hs hp => seqW_ex (q := true) (ih c hc' C s hC hs)
              (fun s' hs' hq => ⟨_, rfl, hs'.insert (Good.ofL hN0 hlp'
                (by simp only [List.all_append, hp, hq, Bool.and_self]))⟩))
          simpa [List.all_append] using this
        · simp [ha, hc'] at hN
      · simp [ha] at hN
    | param n =>
      simp only [Option.some.injEq] at hN
      subst hN
      by_cases hpc : ps.contains n = true
      · have hm : n ∈ ps := List.contains_iff_mem.mp hpc
        exact ⟨vis.insert h, by simp [hm], hvis.insert (Good.ofL hN0 hlp' (by simp [hm]))⟩
      · have hm : n ∉ ps := fun h => hpc (List.contains_iff_mem.mpr h)
        exact ⟨vis, by simp [hm], hvis⟩

theorem lpGoLL_used {st : Store} {ps : List Handle} :
    ∀ (us N : List Handle) (vis : HSet), usedLL st us = some N → VisOK st ps vis →
      ∃ vis', lpGoLL st ps us vis = some (N.all (ps.contains ·), vis') ∧ VisOK st ps vis'
  | [], N, vis, hN, hvis => by
    simp only [usedLL, Option.some.injEq] at hN
    subst hN
    exact ⟨vis, by simp [lpGoLL], hvis⟩
  | u :: us, N, vis, hN, hvis => by
    simp only [usedLL, wk_opt2_eq_some] at hN
    obtain ⟨A, B, hA, hB, rfl⟩ := hN
    have := seqW_ex (Inv := VisOK st ps) (lpGoL_used u A vis hA hvis)
      (fun s hs _ => lpGoLL_used us B s hB hs)
    simpa [lpGoLL, List.all_append] using this

theorem lpGoLs_used {st : Store} {ps : List Handle} {h : Handle} {N : List Handle} {vis : HSet}
    (hN : usedLs st h = some N) (hvis : VisOK st ps vis) :
    ∃ vis', lpGoLs st ps h vis = some (N.all (ps.contains ·), vis') ∧ VisOK st ps vis' := by
  have hN0 := hN
  unfold usedLs at hN
  unfold lpGoLs
  by_cases hlp : st.hasLP h = false
  · simp only [hlp, Bool.not_false, ite_true, Option.some.injEq] at hN ⊢
    subst hN; exact ⟨vis, by simp, hvis⟩
  have hlp' : st.hasLP h = true := by simpa using hlp
  simp only [hlp', Bool.not_true, Bool.false_eq_true, ite_false] at hN ⊢
  by_cases hc : vis.contains h = true
  · simp only [hc, ite_true]
    exact ⟨vis, by rw [(hvis h hc).2.2 N hN0], hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false]
  cases hv : st.viewLs? h with
  | none => rw [hv] at hN; simp at hN
  | some us =>
    rw [hv] at hN
    simp only at hN ⊢
    have := seqW_ex (Inv := VisOK st ps) (q := true) (lpGoLL_used us N vis hN hvis)
      (fun s hs hp => ⟨_, rfl, hs.insert (Good.ofLs hN0 hlp' hp)⟩)
    simpa using this

theorem lpGoE_used {st : Store} {ps : List Handle} :
    ∀ (h : Handle) (N : List Handle) (vis : HSet), usedE st h = some N → VisOK st ps vis →
      ∃ vis', lpGoE st ps h vis = some (N.all (ps.contains ·), vis') ∧ VisOK st ps vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro N vis hN hvis
  have hN0 := hN
  rw [usedE] at hN
  rw [lpGoE]
  by_cases hlp : st.hasLP h = false
  · simp only [hlp, Bool.not_false, ite_true, Option.some.injEq] at hN ⊢
    subst hN; exact ⟨vis, by simp, hvis⟩
  have hlp' : st.hasLP h = true := by simpa using hlp
  simp only [hlp', Bool.not_true, Bool.false_eq_true, ite_false] at hN ⊢
  by_cases hc : vis.contains h = true
  · simp only [hc, ite_true]
    exact ⟨vis, by rw [(hvis h hc).1 N hN0], hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false]
  cases hv : st.viewE? h with
  | none => rw [hv] at hN; simp at hN
  | some v =>
    rw [hv] at hN
    cases v with
    | bvar i =>
      simp only [Option.some.injEq] at hN
      subst hN; exact ⟨vis, by simp, hvis⟩
    | natLit n =>
      simp only [Option.some.injEq] at hN
      subst hN; exact ⟨vis, by simp, hvis⟩
    | strLit x =>
      simp only [Option.some.injEq] at hN
      subst hN; exact ⟨vis, by simp, hvis⟩
    | fvar i ty =>
      by_cases hty : ty < h
      · simp only [hty, dite_true] at hN ⊢
        have := seqW_ex (Inv := VisOK st ps) (q := true) (ih ty hty N vis hN hvis)
          (fun s hs hp => ⟨_, rfl, hs.insert (Good.ofE hN0 hlp' hp)⟩)
        simpa using this
      · simp [hty] at hN
    | sort u =>
      simp only at hN ⊢
      have := seqW_ex (Inv := VisOK st ps) (q := true) (lpGoL_used u N vis hN hvis)
        (fun s hs hp => ⟨_, rfl, hs.insert (Good.ofE hN0 hlp' hp)⟩)
      simpa using this
    | const n us =>
      simp only at hN ⊢
      have := seqW_ex (Inv := VisOK st ps) (q := true) (lpGoLs_used hN hvis)
        (fun s hs hp => ⟨_, rfl, hs.insert (Good.ofE hN0 hlp' hp)⟩)
      simpa using this
    | app f a =>
      by_cases hf : f < h
      · by_cases ha : a < h
        · simp only [hf, ha, dite_true, wk_opt2_eq_some] at hN ⊢
          obtain ⟨A, B, hA, hB, rfl⟩ := hN
          have := seqW_ex (Inv := VisOK st ps) (ih f hf A vis hA hvis)
            (fun s hs hp => seqW_ex (q := true) (ih a ha B s hB hs)
              (fun s' hs' hq => ⟨_, rfl, hs'.insert (Good.ofE hN0 hlp'
                (by simp only [List.all_append, hp, hq, Bool.and_self]))⟩))
          simpa [List.all_append] using this
        · simp [hf, ha] at hN
      · simp [hf] at hN
    | lam ty b =>
      by_cases hf : ty < h
      · by_cases ha : b < h
        · simp only [hf, ha, dite_true, wk_opt2_eq_some] at hN ⊢
          obtain ⟨A, B, hA, hB, rfl⟩ := hN
          have := seqW_ex (Inv := VisOK st ps) (ih ty hf A vis hA hvis)
            (fun s hs hp => seqW_ex (q := true) (ih b ha B s hB hs)
              (fun s' hs' hq => ⟨_, rfl, hs'.insert (Good.ofE hN0 hlp'
                (by simp only [List.all_append, hp, hq, Bool.and_self]))⟩))
          simpa [List.all_append] using this
        · simp [hf, ha] at hN
      · simp [hf] at hN
    | forallE ty b =>
      by_cases hf : ty < h
      · by_cases ha : b < h
        · simp only [hf, ha, dite_true, wk_opt2_eq_some] at hN ⊢
          obtain ⟨A, B, hA, hB, rfl⟩ := hN
          have := seqW_ex (Inv := VisOK st ps) (ih ty hf A vis hA hvis)
            (fun s hs hp => seqW_ex (q := true) (ih b ha B s hB hs)
              (fun s' hs' hq => ⟨_, rfl, hs'.insert (Good.ofE hN0 hlp'
                (by simp only [List.all_append, hp, hq, Bool.and_self]))⟩))
          simpa [List.all_append] using this
        · simp [hf, ha] at hN
      · simp [hf] at hN
    | letE ty w b =>
      by_cases h1 : ty < h
      · by_cases h2 : w < h
        · by_cases h3 : b < h
          · simp only [h1, h2, h3, dite_true, wk_opt2_eq_some] at hN ⊢
            obtain ⟨A, BC, hA, ⟨B, C, hB, hC, rfl⟩, rfl⟩ := hN
            have := seqW_ex (Inv := VisOK st ps) (ih ty h1 A vis hA hvis)
              (fun s hs hp => seqW_ex (ih w h2 B s hB hs)
                (fun s' hs' hq => seqW_ex (q := true) (ih b h3 C s' hC hs')
                  (fun s'' hs'' hr => ⟨_, rfl, hs''.insert (Good.ofE hN0 hlp'
                    (by simp only [List.all_append, hp, hq, hr, Bool.and_self]))⟩)))
            simpa [List.all_append] using this
          · simp [h1, h2, h3] at hN
        · simp [h1, h2] at hN
      · simp [h1] at hN
    | proj sn i e =>
      by_cases he : e < h
      · simp only [he, dite_true] at hN ⊢
        have := seqW_ex (Inv := VisOK st ps) (q := true) (ih e he N vis hN hvis)
          (fun s hs hp => ⟨_, rfl, hs.insert (Good.ofE hN0 hlp' hp)⟩)
        simpa using this
      · simp [he] at hN

/-- Where the used names of `h` are defined, the level-parameter check answers whether all of them are
in `ps`. No hypothesis on the store. -/
theorem allLP_of_used {st : Store} {ps : List Handle} {h : Handle} {N : List Handle}
    (hN : usedE st h = some N) :
    allLPDefinedH st ps h = some (decide (∀ n ∈ N, ps.contains n = true)) := by
  unfold allLPDefinedH
  by_cases hlp : st.hasLP h = false
  · have h0 := hN
    rw [usedE] at h0
    simp only [hlp, Bool.not_false, ite_true, Option.some.injEq] at h0 ⊢
    subst h0; simp
  have hlp' : st.hasLP h = true := by simpa using hlp
  simp only [hlp', Bool.not_true, Bool.false_eq_true, ite_false]
  obtain ⟨vis', hrun, _⟩ := lpGoE_used (ps := ps) h N {} hN (VisOK.empty st ps)
  rw [hrun]
  simp [List.all_eq]

/-! ## 3. The used names depend only on the entries at and below the handle -/

/-- `t` has `st`'s entry at every handle `x ≤ h` where `st` has one. -/
def Agree (st t : Store) (h : Handle) : Prop :=
  ∀ x, x ≤ h → st.nodes[x]? ≠ none → t.nodes[x]? = st.nodes[x]?

theorem Agree.mono {st t : Store} {h c : Handle} (hag : Agree st t h) (hc : c ≤ h) : Agree st t c :=
  fun x hx hn => hag x (Nat.le_trans hx hc) hn

section Congr

variable {st t : Store} {x : Handle}

theorem hasLP_eq (he : t.nodes[x]? = st.nodes[x]?) : t.hasLP x = st.hasLP x := by
  simp only [Store.hasLP, Store.hdrD, Store.hdr?, he]

theorem node?_eq (he : t.nodes[x]? = st.nodes[x]?) : t.node? x = st.node? x := by
  simp only [Store.node?, he]

theorem viewE_eq (he : t.nodes[x]? = st.nodes[x]?) : t.viewE? x = st.viewE? x := by
  simp only [Store.viewE?, node?_eq he]

theorem viewL_eq (he : t.nodes[x]? = st.nodes[x]?) : t.viewL? x = st.viewL? x := by
  simp only [Store.viewL?, node?_eq he]

theorem viewLs_eq (he : t.nodes[x]? = st.nodes[x]?) : t.viewLs? x = st.viewLs? x := by
  simp only [Store.viewLs?, node?_eq he]

theorem nodes_of_node? {v : Node} (hv : st.node? x = some v) : st.nodes[x]? ≠ none := by
  unfold Store.node? at hv
  cases hn : st.nodes[x]? with
  | none => rw [hn] at hv; simp at hv
  | some _ => simp

theorem nodes_of_viewE {v : NodeE} (hv : st.viewE? x = some v) : st.nodes[x]? ≠ none := by
  unfold Store.viewE? at hv
  cases hn : st.node? x with
  | none => rw [hn] at hv; simp at hv
  | some n => exact nodes_of_node? hn

theorem nodes_of_viewL {v : NodeL} (hv : st.viewL? x = some v) : st.nodes[x]? ≠ none := by
  unfold Store.viewL? at hv
  cases hn : st.node? x with
  | none => rw [hn] at hv; simp at hv
  | some n => exact nodes_of_node? hn

theorem nodes_of_viewLs {v : List Handle} (hv : st.viewLs? x = some v) : st.nodes[x]? ≠ none := by
  unfold Store.viewLs? at hv
  cases hn : st.node? x with
  | none => rw [hn] at hv; simp at hv
  | some n => exact nodes_of_node? hn

end Congr

section Inv2

variable {st : Store} {h : Handle}

theorem dE_sort_lt {u : Handle} {e : Expr} (hv : st.viewE? h = some (.sort u))
    (hd : st.decodeE h = some e) : u < h := by
  rw [Store.decodeE, hv] at hd
  simp only [Option.map_eq_some_iff, wk_below_eq_some] at hd
  obtain ⟨_, ⟨hu, _⟩, _⟩ := hd
  exact hu

theorem dE_const_lt {n us : Handle} {e : Expr} (hv : st.viewE? h = some (.const n us))
    (hd : st.decodeE h = some e) : us < h := by
  rw [Store.decodeE, hv] at hd
  simp only [wk_opt2_eq_some, wk_below_eq_some] at hd
  obtain ⟨_, _, _, ⟨hu, _⟩, _⟩ := hd
  exact hu

theorem dLs_lt {Us : List Level} (hd : st.decodeLs h = some Us) :
    ∃ hs, st.viewLs? h = some hs ∧ (∀ u ∈ hs, u < h) ∧ st.decodeLList hs = some Us := by
  unfold Store.decodeLs at hd
  cases hv : st.viewLs? h with
  | none => rw [hv] at hd; simp at hd
  | some hs =>
    rw [hv] at hd
    simp only at hd
    split at hd
    · rename_i hall
      exact ⟨hs, rfl, fun u hu => by simpa using List.all_eq_true.mp hall u hu, hd⟩
    · simp at hd

end Inv2

theorem usedL_congr {st t : Store} :
    ∀ (h : Handle), Agree st t h → ∀ U, st.decodeL h = some U → usedL t h = usedL st h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro hag U hU
  obtain ⟨v, hv⟩ := dL_view hU
  have he : t.nodes[h]? = st.nodes[h]? := hag h (Nat.le_refl h) (nodes_of_viewL hv)
  conv => lhs; rw [usedL]
  conv => rhs; rw [usedL]
  rw [hasLP_eq he, viewL_eq he, hv]
  cases v with
  | zero => rfl
  | succ a =>
    obtain ⟨ha, A, hA, _⟩ := dL_succ hv hU
    simp only [ha, dite_true]
    rw [ih a ha (hag.mono (Nat.le_of_lt ha)) A hA]
  | max a c =>
    obtain ⟨ha, hc, A, C, hA, hC, _⟩ := dL_max hv hU
    simp only [ha, hc, dite_true]
    rw [ih a ha (hag.mono (Nat.le_of_lt ha)) A hA, ih c hc (hag.mono (Nat.le_of_lt hc)) C hC]
  | imax a c =>
    obtain ⟨ha, hc, A, C, hA, hC, _⟩ := dL_imax hv hU
    simp only [ha, hc, dite_true]
    rw [ih a ha (hag.mono (Nat.le_of_lt ha)) A hA, ih c hc (hag.mono (Nat.le_of_lt hc)) C hC]
  | param n => rfl

theorem usedLL_congr {st t : Store} {h : Handle} (hag : Agree st t h) :
    ∀ (us : List Handle) (Us : List Level), (∀ u ∈ us, u ≤ h) → st.decodeLList us = some Us →
      usedLL t us = usedLL st us
  | [], _, _, _ => rfl
  | u :: us, Us, hle, hd => by
    simp only [Store.decodeLList, wk_opt2_eq_some] at hd
    obtain ⟨U, Us', hU, hUs, _⟩ := hd
    simp only [usedLL]
    rw [usedL_congr u (hag.mono (hle u (by simp))) U hU,
      usedLL_congr hag us Us' (fun x hx => hle x (by simp [hx])) hUs]

theorem usedLs_congr {st t : Store} {h : Handle} (hag : Agree st t h) {Us : List Level}
    (hd : st.decodeLs h = some Us) : usedLs t h = usedLs st h := by
  obtain ⟨hs, hv, hlt, hdl⟩ := dLs_lt hd
  have he : t.nodes[h]? = st.nodes[h]? := hag h (Nat.le_refl h) (nodes_of_viewLs hv)
  unfold usedLs
  rw [hasLP_eq he, viewLs_eq he, hv]
  simp only
  rw [usedLL_congr hag hs Us (fun u hu => Nat.le_of_lt (hlt u hu)) hdl]

theorem usedE_congr {st t : Store} :
    ∀ (h : Handle), Agree st t h → ∀ e, st.decodeE h = some e → usedE t h = usedE st h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro hag e hd
  obtain ⟨v, hv⟩ := dE_view hd
  have he : t.nodes[h]? = st.nodes[h]? := hag h (Nat.le_refl h) (nodes_of_viewE hv)
  conv => lhs; rw [usedE]
  conv => rhs; rw [usedE]
  rw [hasLP_eq he, viewE_eq he, hv]
  cases v with
  | bvar i => rfl
  | natLit n => rfl
  | strLit x => rfl
  | fvar i ty =>
    obtain ⟨hty, E, hE, _⟩ := dE_fvar hv hd
    simp only [hty, dite_true]
    rw [ih ty hty (hag.mono (Nat.le_of_lt hty)) E hE]
  | sort u =>
    obtain ⟨U, hU, _⟩ := dE_sort hv hd
    have hu := dE_sort_lt hv hd
    simp only
    rw [usedL_congr u (hag.mono (Nat.le_of_lt hu)) U hU]
  | const n us =>
    obtain ⟨_, Us, _, hUs, _⟩ := dE_const hv hd
    have hu := dE_const_lt hv hd
    simp only
    rw [usedLs_congr (hag.mono (Nat.le_of_lt hu)) hUs]
  | app f a =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, _⟩ := dE_app hv hd
    simp only [hf, ha, dite_true]
    rw [ih f hf (hag.mono (Nat.le_of_lt hf)) ef hdf, ih a ha (hag.mono (Nat.le_of_lt ha)) ea hda]
  | lam ty b =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, _⟩ := dE_lam hv hd
    simp only [hf, ha, dite_true]
    rw [ih ty hf (hag.mono (Nat.le_of_lt hf)) ef hdf, ih b ha (hag.mono (Nat.le_of_lt ha)) ea hda]
  | forallE ty b =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, _⟩ := dE_forallE hv hd
    simp only [hf, ha, dite_true]
    rw [ih ty hf (hag.mono (Nat.le_of_lt hf)) ef hdf, ih b ha (hag.mono (Nat.le_of_lt ha)) ea hda]
  | letE ty w b =>
    obtain ⟨h1, h2, h3, e1, e2, e3, hd1, hd2, hd3, _⟩ := dE_letE hv hd
    simp only [h1, h2, h3, dite_true]
    rw [ih ty h1 (hag.mono (Nat.le_of_lt h1)) e1 hd1, ih w h2 (hag.mono (Nat.le_of_lt h2)) e2 hd2,
      ih b h3 (hag.mono (Nat.le_of_lt h3)) e3 hd3]
  | proj sn i x =>
    obtain ⟨hx, _, ex, _, hdx, _⟩ := dE_proj hv hd
    simp only [hx, dite_true]
    rw [ih x hx (hag.mono (Nat.le_of_lt hx)) ex hdx]

/-- In a well-formed store, the used names of a handle that has an entry depend only on
the entries at the handles at or below it that have one. -/
theorem usedE_agree {st t : Store} (hwf : st.WF) {h : Handle} (hh : st.nodes[h]? ≠ none)
    (hag : Agree st t h) : usedE t h = usedE st h := by
  have he : t.nodes[h]? = st.nodes[h]? := hag h (Nat.le_refl h) hh
  cases hv : st.viewE? h with
  | some v =>
    obtain ⟨ent, hent⟩ := Option.ne_none_iff_exists'.mp hh
    have hn : ent.node = .e v := by
      unfold Store.viewE? Store.node? at hv
      rw [hent] at hv
      simp only [Option.map_some] at hv
      split at hv
      · rename_i w hw; simp only [Option.some.injEq] at hv hw; rw [hw, hv]
      · simp at hv
    have hdec := hwf.decodes h ent hent
    rw [hn] at hdec
    simp only [Store.Decodes] at hdec
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hdec
    exact usedE_congr h hag E hE
  | none =>
    conv => lhs; rw [usedE]
    conv => rhs; rw [usedE]
    rw [hasLP_eq he, viewE_eq he, hv]

theorem usedL_agree {st t : Store} (hwf : st.WF) {h : Handle} (hh : st.nodes[h]? ≠ none)
    (hag : Agree st t h) : usedL t h = usedL st h := by
  have he : t.nodes[h]? = st.nodes[h]? := hag h (Nat.le_refl h) hh
  cases hv : st.viewL? h with
  | some v =>
    obtain ⟨ent, hent⟩ := Option.ne_none_iff_exists'.mp hh
    have hn : ent.node = .l v := by
      unfold Store.viewL? Store.node? at hv
      rw [hent] at hv
      simp only [Option.map_some] at hv
      split at hv
      · rename_i w hw; simp only [Option.some.injEq] at hv hw; rw [hw, hv]
      · simp at hv
    have hdec := hwf.decodes h ent hent
    rw [hn] at hdec
    simp only [Store.Decodes] at hdec
    obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdec
    exact usedL_congr h hag U hU
  | none =>
    conv => lhs; rw [usedL]
    conv => rhs; rw [usedL]
    rw [hasLP_eq he, viewL_eq he, hv]

theorem usedLs_agree {st t : Store} (hwf : st.WF) {h : Handle} (hh : st.nodes[h]? ≠ none)
    (hag : Agree st t h) : usedLs t h = usedLs st h := by
  have he : t.nodes[h]? = st.nodes[h]? := hag h (Nat.le_refl h) hh
  cases hv : st.viewLs? h with
  | some v =>
    obtain ⟨ent, hent⟩ := Option.ne_none_iff_exists'.mp hh
    have hn : ent.node = .ls v := by
      unfold Store.viewLs? Store.node? at hv
      rw [hent] at hv
      simp only [Option.map_some] at hv
      split at hv
      · rename_i w hw; simp only [Option.some.injEq] at hv hw; rw [hw, hv]
      · simp at hv
    have hdec := hwf.decodes h ent hent
    rw [hn] at hdec
    simp only [Store.Decodes] at hdec
    obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdec
    exact usedLs_congr hag hU
  | none =>
    unfold usedLs
    rw [hasLP_eq he, viewLs_eq he, hv]

theorem agree_of_ext {st t : Store} (hext : Store.Ext st t) (h : Handle) : Agree st t h := by
  intro x _ hx
  obtain ⟨ent, hent⟩ := Option.ne_none_iff_exists'.mp hx
  rw [hent, hext.nodes x ent hent]

/-! ## 4. The bridge to the used-set law and the table invariant -/

/-- The used names of a handle at the kind of its node: `usedL` at a level node, `usedLs` at a level-list node,
`usedE` everywhere else. -/
def usedN (st : Store) (h : Handle) : Option (List Handle) :=
  match st.node? h with
  | some (.l _) => usedL st h
  | some (.ls _) => usedLs st h
  | _ => usedE st h

section UsedN

variable {st : Store} {h : Handle}

theorem node_of_viewE {v : NodeE} (hv : st.viewE? h = some v) : st.node? h = some (.e v) := by
  unfold Store.viewE? at hv
  split at hv
  · rename_i w hw; cases hv; exact hw
  · cases hv

theorem node_of_viewL {v : NodeL} (hv : st.viewL? h = some v) : st.node? h = some (.l v) := by
  unfold Store.viewL? at hv
  split at hv
  · rename_i w hw; cases hv; exact hw
  · cases hv

theorem node_of_viewLs {v : List Handle} (hv : st.viewLs? h = some v) : st.node? h = some (.ls v) := by
  unfold Store.viewLs? at hv
  split at hv
  · rename_i w hw; cases hv; exact hw
  · cases hv

theorem usedN_of_viewE {v : NodeE} (hv : st.viewE? h = some v) : usedN st h = usedE st h := by
  simp only [usedN, node_of_viewE hv]

theorem usedN_of_viewL {v : NodeL} (hv : st.viewL? h = some v) : usedN st h = usedL st h := by
  simp only [usedN, node_of_viewL hv]

theorem usedN_of_viewLs {v : List Handle} (hv : st.viewLs? h = some v) : usedN st h = usedLs st h := by
  simp only [usedN, node_of_viewLs hv]

theorem usedN_of_decodeE {e : Expr} (hd : st.decodeE h = some e) : usedN st h = usedE st h := by
  obtain ⟨v, hv⟩ := dE_view hd
  exact usedN_of_viewE hv

theorem usedN_of_decodeL {u : Level} (hd : st.decodeL h = some u) : usedN st h = usedL st h := by
  obtain ⟨v, hv⟩ := dL_view hd
  exact usedN_of_viewL hv

theorem usedN_of_decodeLs {us : List Level} (hd : st.decodeLs h = some us) : usedN st h = usedLs st h := by
  obtain ⟨hs, hv, _⟩ := dLs_view hd
  exact usedN_of_viewLs hv

end UsedN

theorem cat2_eq_opt2 (a b : Option (List Handle)) : cat2 a b = opt2 (· ++ ·) a b := by
  cases a <;> cases b <;> rfl

theorem stepU_e (U : Handle → Option (List Handle)) (x : NodeE) : stepU U (.e x) = uAll U (kidsU (.e x)) :=
  rfl

theorem stepU_ls (U : Handle → Option (List Handle)) (us : List Handle) : stepU U (.ls us) = uAll U us := rfl

theorem stepU_succ (U : Handle → Option (List Handle)) (a : Handle) : stepU U (.l (.succ a)) = uAll U [a] := rfl

theorem stepU_max (U : Handle → Option (List Handle)) (a c : Handle) :
    stepU U (.l (.max a c)) = uAll U [a, c] := rfl

theorem stepU_imax (U : Handle → Option (List Handle)) (a c : Handle) :
    stepU U (.l (.imax a c)) = uAll U [a, c] := rfl

theorem usedLL_uAll {st : Store} : ∀ (us : List Handle) (Us : List Level), st.decodeLList us = some Us →
    usedLL st us = uAll (usedN st) us
  | [], _, _ => rfl
  | u :: us, Us, hd => by
    simp only [Store.decodeLList, wk_opt2_eq_some] at hd
    obtain ⟨U, Us', hU, hUs, _⟩ := hd
    simp only [usedLL, uAll]
    rw [usedN_of_decodeL hU, usedLL_uAll us Us' hUs, cat2_eq_opt2]

/-- In a well-formed store, `usedN` satisfies the node-level law `UsedSpec`. -/
theorem usedN_spec {st : Store} (hwf : st.WF) : UsedSpec st (usedN st) := by
  intro h v hv hk
  have hent : ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
    unfold Store.node? at hv
    cases hn : st.nodes[h]? with
    | none => rw [hn] at hv; cases hv
    | some ent => rw [hn] at hv; cases hv; exact ⟨ent, rfl, rfl⟩
  obtain ⟨ent, hent, hev⟩ := hent
  have hdec := hwf.decodes h ent hent
  rw [hev] at hdec
  cases v with
  | e x =>
    have hvE : st.viewE? h = some x := by simp only [Store.viewE?, hv]
    simp only [Store.Decodes] at hdec
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hdec
    rw [usedN_of_viewE hvE, usedE, hvE]
    by_cases hlp : st.hasLP h = true
    · simp only [hlp, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      rw [stepU_e]
      cases x with
      | bvar i => rfl
      | natLit n => rfl
      | strLit s => rfl
      | fvar i ty =>
        obtain ⟨hty, T, hT, _⟩ := dE_fvar hvE hE
        simp only [hty, dite_true, kidsU, uAll_single, usedN_of_decodeE hT]
      | sort u =>
        obtain ⟨U, hU, _⟩ := dE_sort hvE hE
        simp only [kidsU, uAll_single, usedN_of_decodeL hU]
      | const n us =>
        obtain ⟨_, Us, _, hUs, _⟩ := dE_const hvE hE
        simp only [kidsU, uAll_single, usedN_of_decodeLs hUs]
      | app f a =>
        obtain ⟨hf, ha, ef, ea, hdf, hda, _⟩ := dE_app hvE hE
        simp only [hf, ha, dite_true, kidsU, uAll, cat2_nil_right]
        simp only [cat2_eq_opt2, usedN_of_decodeE hdf, usedN_of_decodeE hda]
      | lam ty b =>
        obtain ⟨hf, ha, ef, ea, hdf, hda, _⟩ := dE_lam hvE hE
        simp only [hf, ha, dite_true, kidsU, uAll, cat2_nil_right]
        simp only [cat2_eq_opt2, usedN_of_decodeE hdf, usedN_of_decodeE hda]
      | forallE ty b =>
        obtain ⟨hf, ha, ef, ea, hdf, hda, _⟩ := dE_forallE hvE hE
        simp only [hf, ha, dite_true, kidsU, uAll, cat2_nil_right]
        simp only [cat2_eq_opt2, usedN_of_decodeE hdf, usedN_of_decodeE hda]
      | letE ty w b =>
        obtain ⟨h1, h2, h3, e1, e2, e3, hd1, hd2, hd3, _⟩ := dE_letE hvE hE
        simp only [h1, h2, h3, dite_true, kidsU, uAll, cat2_nil_right]
        simp only [cat2_eq_opt2, usedN_of_decodeE hd1, usedN_of_decodeE hd2, usedN_of_decodeE hd3]
      | proj sn i x =>
        obtain ⟨hx, _, ex, _, hdx, _⟩ := dE_proj hvE hE
        simp only [hx, dite_true, kidsU, uAll_single, usedN_of_decodeE hdx]
    · have hlp' : st.hasLP h = false := by simpa using hlp
      simp [hlp']
  | l x =>
    have hvL : st.viewL? h = some x := by simp only [Store.viewL?, hv]
    simp only [Store.Decodes] at hdec
    obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdec
    rw [usedN_of_viewL hvL, usedL, hvL]
    by_cases hlp : st.hasLP h = true
    · simp only [hlp, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      cases x with
      | zero => rfl
      | param n => rfl
      | succ a =>
        obtain ⟨ha, A, hA, _⟩ := dL_succ hvL hU
        simp only [ha, dite_true, stepU_succ, uAll_single, usedN_of_decodeL hA]
      | max a c =>
        obtain ⟨ha, hc, A, C, hA, hC, _⟩ := dL_max hvL hU
        simp only [ha, hc, dite_true, stepU_max, uAll, cat2_nil_right]
        simp only [cat2_eq_opt2, usedN_of_decodeL hA, usedN_of_decodeL hC]
      | imax a c =>
        obtain ⟨ha, hc, A, C, hA, hC, _⟩ := dL_imax hvL hU
        simp only [ha, hc, dite_true, stepU_imax, uAll, cat2_nil_right]
        simp only [cat2_eq_opt2, usedN_of_decodeL hA, usedN_of_decodeL hC]
    · have hlp' : st.hasLP h = false := by simpa using hlp
      simp [hlp']
  | ls us =>
    have hvLs : st.viewLs? h = some us := by simp only [Store.viewLs?, hv]
    simp only [Store.Decodes] at hdec
    obtain ⟨Us, hUs⟩ := Option.isSome_iff_exists.mp hdec
    obtain ⟨hs, hv', _, hdl⟩ := dLs_lt hUs
    rw [hvLs] at hv'; cases hv'
    rw [usedN_of_viewLs hvLs]
    unfold usedLs
    rw [hvLs]
    by_cases hlp : st.hasLP h = true
    · simp only [hlp, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, stepU_ls]
      exact usedLL_uAll us Us hdl
    · have hlp' : st.hasLP h = false := by simpa using hlp
      simp [hlp']
  | n x => simp [ConLecheX86.Prove.F9.Lp.LpKind] at hk
  | s x => simp [ConLecheX86.Prove.F9.Lp.LpKind] at hk
  | bs x => simp [ConLecheX86.Prove.F9.Lp.LpKind] at hk

/-- `usedN` at a handle with an entry depends only on the entries at and below it (well-formed store). -/
theorem usedN_agree {st t : Store} (hwf : st.WF) {h : Handle} (hh : st.nodes[h]? ≠ none)
    (hag : Agree st t h) : usedN t h = usedN st h := by
  have he : t.nodes[h]? = st.nodes[h]? := hag h (Nat.le_refl h) hh
  unfold usedN
  rw [node?_eq he]
  split
  · exact usedL_agree hwf hh hag
  · exact usedLs_agree hwf hh hag
  · exact usedE_agree hwf hh hag

/-! ## 5. The root test: from a mask to the level-parameter check -/

/-- At an expression handle, the level-parameter check from the handle's `usedN` names. -/
theorem allLP_of_usedN {st : Store} {ps : List Handle} {h : Handle} {v : NodeE} {N : List Handle}
    (hv : st.viewE? h = some v) (hN : usedN st h = some N) :
    allLPDefinedH st ps h = some (decide (∀ n ∈ N, ps.contains n = true)) :=
  allLP_of_used (by rw [← usedN_of_viewE hv]; exact hN)

/-! ## 6. The table invariant across growth and the cut of a store -/

namespace LpInvU

variable {st : Store} {D : List Handle} {ws : List (BitVec 64)}

/-- The invariant moves to another store and another used-set function that keep every node of the store and
agree with the first at it. -/
theorem keepU {U : Handle → Option (List Handle)} {t : Store} {U' : Handle → Option (List Handle)}
    (hinv : LpInvU st U D ws)
    (hn : ∀ x : Handle, st.nodes[x]? ≠ none → t.nodes[x]? ≠ none)
    (hU : ∀ x : Handle, st.nodes[x]? ≠ none → U' x = U x) : LpInvU t U' D ws := by
  obtain ⟨hD, hnd, hs⟩ := hinv
  refine ⟨hD, hnd, fun i hi hk => ?_⟩
  obtain ⟨hnode, hm⟩ := hs i hi hk
  refine ⟨hn _ hnode, ?_⟩
  rw [hU _ hnode]
  exact hm

/-- The invariant at the store's own used names moves to a store with the same entry at every handle where the
well-formed store has one. -/
theorem keepN {t : Store} (hinv : LpInvU st (usedN st) D ws) (hwf : st.WF)
    (hag : ∀ x : Handle, st.nodes[x]? ≠ none → t.nodes[x]? = st.nodes[x]?) :
    LpInvU t (usedN t) D ws :=
  keepU hinv (fun x hn => by rw [hag x hn]; exact hn)
    (fun x hn => usedN_agree hwf hn (fun y _ hy' => hag y hy'))

/-- The invariant at the store's own used names moves to a grown store. -/
theorem extN {t : Store} (hinv : LpInvU st (usedN st) D ws) (hwf : st.WF) (hext : Store.Ext st t) :
    LpInvU t (usedN t) D ws :=
  keepN hinv hwf (fun x hx => agree_of_ext hext x x (Nat.le_refl x) hx)

end LpInvU

end ConLecheX86.Hand.Lp
