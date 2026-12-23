import ConLecheX86.Prove.F10.HoistPureC16

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.HoistC16

theorem walkF_cons (st : Store) (p : Std.HashSet Handle × Array Handle) (h : Handle) (hs : List Handle) :
    walkF st p (h :: hs) = walkF st (usedGoH st p.1 p.2 h) hs := rfl

theorem walkF_append (st : Store) (p : Std.HashSet Handle × Array Handle) (as bs : List Handle) :
    walkF st p (as ++ bs) = walkF st (walkF st p as) bs := by
  simp only [walkF, List.foldl_append]

/-- `usedH` is the walk over the roots. -/
theorem usedH_eq (st : Store) (d : DeclH) : usedH st d = (walkF st (∅, #[]) (rootsH d)).2 := by
  cases d with
  | axiomDecl cv => rfl
  | defnDecl cv v _ => rfl
  | thmDecl cv v => rfl
  | opaqueDecl cv v => rfl
  | quotDecl => rfl
  | indDecl block _ =>
    simp only [usedH, rootsH]
    congr 1
    generalize ((∅ : Std.HashSet Handle), (#[] : Array Handle)) = p
    induction block generalizing p with
    | nil => rfl
    | cons ci block ih =>
      rw [List.flatMap_cons, walkF_append, List.foldl_cons, ← ih]
      congr 1
      cases ci <;> simp [walkF, List.foldl_map]

theorem usedGoH_seen (st : Store) {seen : Std.HashSet Handle} {acc : Array Handle} {e : Handle}
    (h : seen.contains e = true) : usedGoH st seen acc e = (seen, acc) := by
  rw [usedGoH]; simp [h]

theorem usedGoH_const (st : Store) {seen : Std.HashSet Handle} {acc : Array Handle} {e n us : Handle}
    (hs : seen.contains e = false) (hv : st.viewE? e = some (.const n us)) :
    usedGoH st seen acc e = (seen.insert e, acc.push n) := by
  rw [usedGoH]; simp [hs, hv]

theorem usedGoH_app (st : Store) {seen : Std.HashSet Handle} {acc : Array Handle} {e f a : Handle}
    (hs : seen.contains e = false) (hv : st.viewE? e = some (.app f a)) (hf : f < e) (ha : a < e) :
    usedGoH st seen acc e = walkF st (seen.insert e, acc) [f, a] := by
  rw [usedGoH]; simp [hs, hv, hf, ha, walkF]

theorem usedGoH_lam (st : Store) {seen : Std.HashSet Handle} {acc : Array Handle} {e ty b : Handle}
    (hs : seen.contains e = false) (hv : st.viewE? e = some (.lam ty b)) (hty : ty < e) (hb : b < e) :
    usedGoH st seen acc e = walkF st (seen.insert e, acc) [ty, b] := by
  rw [usedGoH]; simp [hs, hv, hty, hb, walkF]

theorem usedGoH_pi (st : Store) {seen : Std.HashSet Handle} {acc : Array Handle} {e ty b : Handle}
    (hs : seen.contains e = false) (hv : st.viewE? e = some (.forallE ty b)) (hty : ty < e) (hb : b < e) :
    usedGoH st seen acc e = walkF st (seen.insert e, acc) [ty, b] := by
  rw [usedGoH]; simp [hs, hv, hty, hb, walkF]

theorem usedGoH_let (st : Store) {seen : Std.HashSet Handle} {acc : Array Handle} {e ty v b : Handle}
    (hs : seen.contains e = false) (hv : st.viewE? e = some (.letE ty v b)) (hty : ty < e) (hv' : v < e)
    (hb : b < e) : usedGoH st seen acc e = walkF st (seen.insert e, acc) [ty, v, b] := by
  rw [usedGoH]; simp [hs, hv, hty, hv', hb, walkF]

theorem usedGoH_proj (st : Store) {seen : Std.HashSet Handle} {acc : Array Handle} {e sn x : Handle} {i : Nat}
    (hs : seen.contains e = false) (hv : st.viewE? e = some (.proj sn i x)) (hx : x < e) :
    usedGoH st seen acc e = walkF st (seen.insert e, acc.push sn) [x] := by
  rw [usedGoH]; simp [hs, hv, hx, walkF]

theorem usedGoH_fvar (st : Store) {seen : Std.HashSet Handle} {acc : Array Handle} {e : Handle} {i : Nat}
    {ty : Handle} (hs : seen.contains e = false) (hv : st.viewE? e = some (.fvar i ty)) (hty : ty < e) :
    usedGoH st seen acc e = walkF st (seen.insert e, acc) [ty] := by
  rw [usedGoH]; simp [hs, hv, hty, walkF]

theorem usedGoH_leaf (st : Store) {seen : Std.HashSet Handle} {acc : Array Handle} {e : Handle} {v : NodeE}
    (hs : seen.contains e = false) (hv : st.viewE? e = some v)
    (hk : tagOf (.e v) ≠ 4 ∧ tagOf (.e v) ≠ 5 ∧ tagOf (.e v) ≠ 6 ∧ tagOf (.e v) ≠ 7 ∧ tagOf (.e v) ≠ 8 ∧
      tagOf (.e v) ≠ 11 ∧ tagOf (.e v) ≠ 2) :
    usedGoH st seen acc e = (seen.insert e, acc) := by
  obtain ⟨h4, h5, h6, h7, h8, h11, h2⟩ := hk
  rw [usedGoH]
  cases v <;> simp_all [tagOf]

private theorem opt2_isSome {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome) : a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp_all [opt2]

private theorem opt3_isSome {α β γ δ : Type} {f : α → β → γ → δ} {a : Option α} {b : Option β}
    {c : Option γ} (h : (opt3 f a b c).isSome) : a.isSome ∧ b.isSome ∧ c.isSome := by
  cases a <;> cases b <;> cases c <;> simp_all [opt3]

theorem dec_view {st : Store} {e : Handle} (hd : (st.decodeE e).isSome) : ∃ v, st.viewE? e = some v := by
  rw [Store.decodeE] at hd
  cases h : st.viewE? e with
  | none => rw [h] at hd; simp at hd
  | some v => exact ⟨v, rfl⟩

theorem dec_app {st : Store} {e f a : Handle} (hd : (st.decodeE e).isSome) (hv : st.viewE? e = some (.app f a)) :
    f < e ∧ a < e ∧ (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  by_cases h1 : f < e <;> by_cases h2 : a < e <;> simp [h1, h2] at hd
  exact ⟨h1, h2, opt2_isSome hd⟩

theorem dec_lam {st : Store} {e ty b : Handle} (hd : (st.decodeE e).isSome) (hv : st.viewE? e = some (.lam ty b)) :
    ty < e ∧ b < e ∧ (st.decodeE ty).isSome ∧ (st.decodeE b).isSome := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  by_cases h1 : ty < e <;> by_cases h2 : b < e <;> simp [h1, h2] at hd
  exact ⟨h1, h2, opt2_isSome hd⟩

theorem dec_pi {st : Store} {e ty b : Handle} (hd : (st.decodeE e).isSome)
    (hv : st.viewE? e = some (.forallE ty b)) :
    ty < e ∧ b < e ∧ (st.decodeE ty).isSome ∧ (st.decodeE b).isSome := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  by_cases h1 : ty < e <;> by_cases h2 : b < e <;> simp [h1, h2] at hd
  exact ⟨h1, h2, opt2_isSome hd⟩

theorem dec_let {st : Store} {e ty v b : Handle} (hd : (st.decodeE e).isSome)
    (hv : st.viewE? e = some (.letE ty v b)) :
    ty < e ∧ v < e ∧ b < e ∧ (st.decodeE ty).isSome ∧ (st.decodeE v).isSome ∧ (st.decodeE b).isSome := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  by_cases h1 : ty < e <;> by_cases h2 : v < e <;> by_cases h3 : b < e <;> simp [h1, h2, h3] at hd
  exact ⟨h1, h2, h3, opt3_isSome hd⟩

theorem dec_proj {st : Store} {e sn x : Handle} {i : Nat} (hd : (st.decodeE e).isSome)
    (hv : st.viewE? e = some (.proj sn i x)) : x < e ∧ (st.decodeE x).isSome := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  by_cases h1 : x < e <;> simp [h1] at hd
  exact ⟨h1, (opt2_isSome hd).2⟩

theorem dec_fvar {st : Store} {e : Handle} {i : Nat} {ty : Handle} (hd : (st.decodeE e).isSome)
    (hv : st.viewE? e = some (.fvar i ty)) : ty < e ∧ (st.decodeE ty).isSome := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  by_cases h1 : ty < e <;> simp [h1] at hd
  exact ⟨h1, hd⟩

private theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → ∀ a ∈ l, (f a).isSome
  | [], _, _, a, ha => by cases ha
  | x :: l, L, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases hl : l.mapM f <;> simp [hx, hl] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [hx]
    · exact mapM_some_mem hl a ha

private theorem decCV_type {st : Store} {v : CValH} (h : (st.decCV v).isSome) : (st.decodeE v.type).isSome := by
  simp only [Store.decCV] at h
  cases h1 : st.decodeN v.name <;> cases h2 : st.decNs v.lps <;> cases h3 : st.decodeE v.type <;> simp_all

private theorem decRule_rhs_isSome {st : Store} {r : RecRuleH} (h : (st.decRule r).isSome) :
    (st.decodeE r.rhs).isSome := by
  simp only [Store.decRule] at h
  cases h1 : st.decodeN r.ctor <;> cases h2 : st.decFire r.fire <;> cases h3 : st.decodeE r.rhs <;> simp_all

private theorem decCI_dec {st : Store} {c : CInfoH} (h : (st.decCI c).isSome) :
    (st.decodeE c.cv.type).isSome ∧ (match c with
      | .recInfo _ _ _ _ rs => ∀ r ∈ rs, (st.decodeE r.rhs).isSome
      | _ => True) := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 h
  cases c <;> simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, CInfoH.cv] at hC ⊢
  all_goals (obtain ⟨cv, hcv, hC⟩ := hC)
  all_goals (refine ⟨decCV_type (by simp [hcv]), ?_⟩)
  all_goals (try trivial)
  obtain ⟨rs', hrs, -⟩ := hC
  intro r hr
  exact decRule_rhs_isSome (mapM_some_mem hrs r hr)

theorem roots_dec {st : Store} {d : DeclH} (hd : (st.decD d).isSome) : ∀ r ∈ rootsH d, (st.decodeE r).isSome := by
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 hd
  cases d with
  | axiomDecl cv =>
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hD
    obtain ⟨c, hc, -⟩ := hD
    intro r hr
    simp only [rootsH, List.mem_singleton] at hr
    subst hr
    exact decCV_type (by simp [hc])
  | defnDecl cv x _ =>
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hD
    obtain ⟨c, hc, y, hy, -⟩ := hD
    intro r hr
    simp only [rootsH, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact decCV_type (by simp [hc])
    · simp [hy]
  | thmDecl cv x =>
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hD
    obtain ⟨c, hc, y, hy, -⟩ := hD
    intro r hr
    simp only [rootsH, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact decCV_type (by simp [hc])
    · simp [hy]
  | opaqueDecl cv x =>
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hD
    obtain ⟨c, hc, y, hy, -⟩ := hD
    intro r hr
    simp only [rootsH, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact decCV_type (by simp [hc])
    · simp [hy]
  | quotDecl k cv =>
    intro r hr
    simp [rootsH] at hr
  | indDecl b nP =>
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hD
    obtain ⟨B, hB, -⟩ := hD
    intro r hr
    simp only [rootsH, List.mem_flatMap] at hr
    obtain ⟨ci, hci, hr⟩ := hr
    obtain ⟨hty, hrs⟩ := decCI_dec (mapM_some_mem hB ci hci)
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hty
    · cases ci with
      | recInfo v mI rP isK rs =>
        simp only [List.mem_map] at hr
        obtain ⟨q, hq, rfl⟩ := hr
        exact hrs q hq
      | _ => simp at hr

end ConLecheX86.Prove.F10.HoistC16
