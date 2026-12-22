import ConLecheX86.F2.Prove.F7.Infer.AppModel
import ConLecheX86.M3a.SharedLink

open ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-! ## The walk at a match -/

/-- An intern of the node of a handle `t` the index holds: `t`, the store unchanged. -/
theorem internF2_hit {st : Store} (hwf : st.WF2) {s : WS} (hs : s.st = st) {t : Handle} {v : NodeE}
    (hv : st.viewE? t = some v) : s.internF2 v = some (t, { st := st, memo := s.memo }) := by
  have hn : st.node? t = some (.e v) := by
    unfold Store.viewE? at hv
    split at hv
    · rename_i w hw; cases hv; exact hw
    · cases hv
  have hi : st.index[Node.e v]? = some t := (hwf.index _ _).mpr hn
  unfold WS.internF2 Store.internE2 Store.intern2
  rw [hs, hi]

theorem withMemo_never (h : Handle) (c : Nat) (s : WS) (f : WS → Option (Handle × WS)) :
    withMemo memoNever h c s f = f s := by
  simp [withMemo, memoNever]

/-- **The walk at a match** (the cut and the walk): where `domMatchGo` answers `true` against `t`, the walk that
returns answers `t` and leaves the store as it is. -/
theorem instRevGo_hit {st : Store} (hwf : st.WF2) (args : Array Handle) (n k : Nat) :
    ∀ (h d : Nat) (t : Handle) (s : WS), s.st = st → domMatchGo st args n k h d t = true →
      ∀ r s', instRevEnterF2 memoNever args n k h d s = some (r, s') → r = t ∧ s'.st = st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro d t s hs hm r s' hw
  rw [instRevEnterF2, hs] at hw
  rw [domMatchGo] at hm
  split at hw
  · rename_i hcut
    rw [if_pos hcut] at hm
    have := beq_iff_eq.mp hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨this, hs⟩
  rename_i hcut
  rw [if_neg hcut] at hm
  rw [instRevGoF2.eq_1, hs] at hw
  have child : ∀ c, c < h → ∀ (d : Nat) (t : Handle) (s : WS), s.st = st → domMatchGo st args n k c d t = true →
      ∀ r s', instRevEnterF2 memoNever args n k c d s = some (r, s') → r = t ∧ s'.st = st :=
    fun c hc => ih c hc
  split at hm
  · cases hm
  ·
    rename_i i hv
    rw [hv] at hw
    simp only at hw
    split at hm
    · rename_i hj
      rw [dif_pos hj.1, dif_pos ⟨hj.2.1, hj.2.2⟩] at hw
      split at hm
      · rename_i hc
        rw [if_pos hc] at hw
        simp only [Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨beq_iff_eq.mp hm, hs⟩
      · cases hm
    · cases hm
  all_goals first
    | (rename_i hv; rw [hv] at hw; simp only [Option.some.injEq, Prod.mk.injEq] at hw
       obtain ⟨rfl, rfl⟩ := hw; exact ⟨beq_iff_eq.mp hm, hs⟩)
    | skip
  ·
    rename_i f a hv
    rw [hv] at hw
    simp only at hw
    split at hm
    · rename_i hf
      split at hm
      · rename_i ha
        rw [dif_pos hf, dif_pos ha, withMemo_never] at hw
        split at hm
        · rename_i f' a' hvt
          rw [Bool.and_eq_true] at hm
          cases h1 : instRevEnterF2 memoNever args n k f d s with
          | none => rw [h1] at hw; cases hw
          | some p =>
            obtain ⟨f1, s1⟩ := p
            rw [h1] at hw
            simp only at hw
            obtain ⟨rfl, hs1⟩ := child f hf d f' s hs hm.2 f1 s1 h1
            cases h2 : instRevEnterF2 memoNever args n k a d s1 with
            | none => rw [h2] at hw; cases hw
            | some p =>
              obtain ⟨a1, s2⟩ := p
              rw [h2] at hw
              simp only at hw
              obtain ⟨rfl, hs2⟩ := child a ha d a' s1 hs1 hm.1 a1 s2 h2
              rw [internF2_hit hwf hs2 hvt] at hw
              simp only [Option.some.injEq, Prod.mk.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              exact ⟨rfl, rfl⟩
        · cases hm
      · cases hm
    · cases hm
  ·
    rename_i ty b hv
    rw [hv] at hw
    simp only at hw
    split at hm
    · rename_i hty
      split at hm
      · rename_i hb
        split at hm
        · rename_i ty' b' hvt
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
          rw [dif_pos hty, dif_pos hb, if_pos hm.1.2, withMemo_never] at hw
          cases h1 : instRevEnterF2 memoNever args n k ty d s with
          | none => rw [h1] at hw; cases hw
          | some p =>
            obtain ⟨ty1, s1⟩ := p
            rw [h1] at hw
            simp only at hw
            obtain ⟨rfl, hs1⟩ := child ty hty d ty' s hs hm.1.1 ty1 s1 h1
            cases h2 : instRevEnterF2 memoNever args n k b (d + 1) s1 with
            | none => rw [h2] at hw; cases hw
            | some p =>
              obtain ⟨b1, s2⟩ := p
              rw [h2] at hw
              simp only at hw
              obtain ⟨rfl, hs2⟩ := child b hb (d + 1) b' s1 hs1 hm.2 b1 s2 h2
              rw [internF2_hit hwf hs2 hvt] at hw
              simp only [Option.some.injEq, Prod.mk.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              exact ⟨rfl, rfl⟩
        · cases hm
      · cases hm
    · cases hm
  ·
    rename_i ty b hv
    rw [hv] at hw
    simp only at hw
    split at hm
    · rename_i hty
      split at hm
      · rename_i hb
        split at hm
        · rename_i ty' b' hvt
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
          rw [dif_pos hty, dif_pos hb, if_pos hm.1.2, withMemo_never] at hw
          cases h1 : instRevEnterF2 memoNever args n k ty d s with
          | none => rw [h1] at hw; cases hw
          | some p =>
            obtain ⟨ty1, s1⟩ := p
            rw [h1] at hw
            simp only at hw
            obtain ⟨rfl, hs1⟩ := child ty hty d ty' s hs hm.1.1 ty1 s1 h1
            cases h2 : instRevEnterF2 memoNever args n k b (d + 1) s1 with
            | none => rw [h2] at hw; cases hw
            | some p =>
              obtain ⟨b1, s2⟩ := p
              rw [h2] at hw
              simp only at hw
              obtain ⟨rfl, hs2⟩ := child b hb (d + 1) b' s1 hs1 hm.2 b1 s2 h2
              rw [internF2_hit hwf hs2 hvt] at hw
              simp only [Option.some.injEq, Prod.mk.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              exact ⟨rfl, rfl⟩
        · cases hm
      · cases hm
    · cases hm
  ·
    rename_i ty x b hv
    rw [hv] at hw
    simp only at hw
    split at hm
    · rename_i hty
      split at hm
      · rename_i hx
        split at hm
        · rename_i hb
          split at hm
          · rename_i ty' x' b' hvt
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
            rw [dif_pos hty, dif_pos hx, dif_pos hb, if_pos hm.1.2, withMemo_never] at hw
            cases h1 : instRevEnterF2 memoNever args n k ty d s with
            | none => rw [h1] at hw; cases hw
            | some p =>
              obtain ⟨ty1, s1⟩ := p
              rw [h1] at hw
              simp only at hw
              obtain ⟨rfl, hs1⟩ := child ty hty d ty' s hs hm.1.1.1 ty1 s1 h1
              cases h2 : instRevEnterF2 memoNever args n k x d s1 with
              | none => rw [h2] at hw; cases hw
              | some p =>
                obtain ⟨x1, s2⟩ := p
                rw [h2] at hw
                simp only at hw
                obtain ⟨rfl, hs2⟩ := child x hx d x' s1 hs1 hm.1.1.2 x1 s2 h2
                cases h3 : instRevEnterF2 memoNever args n k b (d + 1) s2 with
                | none => rw [h3] at hw; cases hw
                | some p =>
                  obtain ⟨b1, s3⟩ := p
                  rw [h3] at hw
                  simp only at hw
                  obtain ⟨rfl, hs3⟩ := child b hb (d + 1) b' s2 hs2 hm.2 b1 s3 h3
                  rw [internF2_hit hwf hs3 hvt] at hw
                  simp only [Option.some.injEq, Prod.mk.injEq] at hw
                  obtain ⟨rfl, rfl⟩ := hw
                  exact ⟨rfl, rfl⟩
          · cases hm
        · cases hm
      · cases hm
    · cases hm
  ·
    rename_i sn i e hv
    rw [hv] at hw
    simp only at hw
    split at hm
    · rename_i he
      split at hm
      · rename_i sn' i' e' hvt
        rw [Bool.and_eq_true, Bool.and_eq_true] at hm
        have h1s := beq_iff_eq.mp hm.1.1
        have h1i := beq_iff_eq.mp hm.1.2
        subst h1s h1i
        rw [dif_pos he, withMemo_never] at hw
        cases h1 : instRevEnterF2 memoNever args n k e d s with
        | none => rw [h1] at hw; cases hw
        | some p =>
          obtain ⟨e1, s1⟩ := p
          rw [h1] at hw
          simp only at hw
          obtain ⟨rfl, hs1⟩ := child e he d e' s hs hm.2 e1 s1 h1
          rw [internF2_hit hwf hs1 hvt] at hw
          simp only [Option.some.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨rfl, rfl⟩
      · cases hm
    · cases hm

/-- **The range walk at a match** (`instRevRangeWF2`, no memo): where `domMatchRange` answers `true` against `t`,
the walk that returns answers `t` with the store unchanged. -/
theorem instRevRangeW_hit {st st' : Store} (hwf : st.WF2) {e t r : Handle} {args : Array Handle} {s n d : Nat}
    (hm : domMatchRange st e args s n d t = true) (hg : instRevRangeWF2 memoNever st e args s n d = some (r, st')) :
    r = t ∧ st' = st := by
  unfold instRevRangeWF2 at hg
  unfold domMatchRange at hm
  dsimp only at hg hm
  by_cases h1 : min n args.size - s = 0
  · rw [if_pos h1] at hg hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨beq_iff_eq.mp hm, rfl⟩
  rw [if_neg h1] at hg hm
  by_cases h3 : d < satLbr
  · rw [if_pos h3] at hm
    by_cases h2 : lbrCut st e d = true
    · rw [if_pos h2] at hg hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨beq_iff_eq.mp hm, rfl⟩
    rw [if_neg h2] at hg hm
    rw [if_pos h3] at hg
    cases hgo : instRevGoF2 memoNever args (min n args.size) (min n args.size - s) e d { st := st } with
    | none => rw [hgo] at hg; cases hg
    | some p =>
      obtain ⟨r1, w1⟩ := p
      rw [hgo] at hg
      simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have he : instRevEnterF2 memoNever args (min n args.size) (min n args.size - s) e d { st := st } =
          some (r1, w1) := by
        rw [instRevEnterF2]; simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hgo
      exact instRevGo_hit hwf args _ _ e d t { st := st } rfl hm r1 w1 he
  · rw [if_neg h3] at hm; cases hm

theorem instListRevHF2_hit {σ σ' : RState} (hwf : σ.store.WF2) {e t r : Handle} {vs : Array Handle}
    (hnb : ∀ c, σ.store.viewE? e ≠ some (.bvar c))
    (hm : domMatchSl σ.store e vs t = true) (h : instListRevHF2 e vs 0 σ = .ok (r, σ')) : r = t ∧ σ' = σ := by
  unfold instListRevHF2 Red.instRevF2 at h
  obtain ⟨st', hg, rfl⟩ := ConLecheX86.Link.SharedL.runW_ok.mp h
  unfold instRevWF2 at hg
  rw [domMatchSl_eq_of_not_bvar _ _ _ _ hnb] at hm
  unfold domMatchRev at hm
  obtain ⟨rfl, rfl⟩ := instRevRangeW_hit hwf hm hg
  exact ⟨rfl, rfl⟩

/-! ## The argument check of a term against itself -/

theorem rm_bind_inv {α β : Type} {m : RM α} {f : α → RM β} {σ σ' : RState} {v : β}
    (h : (m >>= f) σ = .ok (v, σ')) : ∃ a σ₁, m σ = .ok (a, σ₁) ∧ f a σ₁ = .ok (v, σ') := by
  cases hm : m σ with
  | error e => rw [RM.bind_err hm] at h; cases h
  | ok p =>
    obtain ⟨a, σ₁⟩ := p
    rw [RM.bind_ok hm] at h
    exact ⟨a, σ₁, rfl, h⟩

theorem rm_pure_inv {α : Type} {a v : α} {σ σ' : RState} (h : (pure a : RM α) σ = .ok (v, σ')) :
    v = a ∧ σ' = σ := by
  change Except.ok (a, σ) = Except.ok (v, σ') at h
  cases h
  exact ⟨rfl, rfl⟩

/-- `isEagerReduceH` reads: a run that returns leaves the state as it is. -/
theorem isEagerReduceH_read {fe : EnvV} {a : H} {σ σ' : RState} {b : Bool}
    (h : isEagerReduceH fe a σ = .ok (b, σ')) : σ' = σ := by
  unfold isEagerReduceH at h
  obtain ⟨v1, σ1, h1, g1⟩ := rm_bind_inv h
  clear h
  obtain ⟨-, e1⟩ := viewE_ok.mp h1
  subst e1
  split at g1
  · obtain ⟨v2, σ2, h2, g2⟩ := rm_bind_inv g1
    clear g1
    obtain ⟨-, e2⟩ := viewE_ok.mp h2
    subst e2
    split at g2
    · obtain ⟨v3, σ3, h3, g3⟩ := rm_bind_inv g2
      clear g2
      obtain ⟨-, e3⟩ := viewE_ok.mp h3
      subst e3
      split at g3
      · obtain ⟨v4, σ4, h4, g4⟩ := rm_bind_inv g3
        clear g3
        obtain ⟨-, e4⟩ := rm_pure_inv h4
        subst e4
        exact (rm_pure_inv g4).2
      · exact (rm_pure_inv g3).2
    · exact (rm_pure_inv g2).2
  · exact (rm_pure_inv g1).2

theorem defeqArgH_self {k : KnotH} {fe : EnvV} {d : Nat}
    (hk : ∀ x σ, k.defeq d x x σ = .ok (true, σ)) (hkE : ∀ x σ, k.defeqE d x x σ = .ok (true, σ))
    {a x : H} {σ σ' : RState} {r : Bool} (h : defeqArgH k fe d a x x σ = .ok (r, σ')) : r = true ∧ σ' = σ := by
  unfold defeqArgH at h
  obtain ⟨b, σ1, h1, g1⟩ := rm_bind_inv h
  clear h
  have e1 := isEagerReduceH_read h1
  subst e1
  by_cases hb : b = true
  · simp only [hb, ite_true, hkE] at g1
    cases g1; exact ⟨rfl, rfl⟩
  · simp only [hb, Bool.false_eq_true, ite_false, hk] at g1
    cases g1; exact ⟨rfl, rfl⟩

/-- The knot's comparison at every level above `0` answers `true` on equal terms with the state unchanged (its
wrapper's first test, `a == b`). -/
theorem knot_defeq_self (L : Lim2) (fe : EnvV) (B : Bodies) (n : Nat) (e : Bool) (d : Nat) (x : Handle)
    (σ : RState) : (knotHF2 L fe B (n + 1) e).defeq d x x σ = .ok (true, σ) := by
  show (if x == x then (pure true : RM Bool) else _) σ = _
  simp; rfl

theorem knot_defeqE_self (L : Lim2) (fe : EnvV) (B : Bodies) (n : Nat) (e : Bool) (d : Nat) (x : Handle)
    (σ : RState) : (knotHF2 L fe B (n + 1) e).defeqE d x x σ = .ok (true, σ) := by
  show (if x == x then (pure true : RM Bool) else _) σ = _
  simp; rfl

/-- An inference through the knot that returns is at a level above `0` (level `0` stops in every slot). -/
theorem knot_level_of_infer {L : Lim2} {fe : EnvV} {B : Bodies} {n : Nat} {e : Bool} {d : Nat} {a : Handle}
    {σ σ' : RState} {v : Handle} (h : (knotHF2 L fe B n e).infer d a σ = .ok (v, σ')) : ∃ m, n = m + 1 := by
  cases n with
  | zero => cases h
  | succ m => exact ⟨m, rfl⟩

theorem spineD_pi_miss_any (k : KnotH) (fe : EnvV) (d : Nat)
    (hk : ∀ x σ, k.defeq d x x σ = .ok (true, σ)) (hkE : ∀ x σ, k.defeqE d x x σ = .ok (true, σ))
    {ty dom body a ta dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body))
    (h1 : k.infer d a σ = .ok (ta, σ₁)) (hwf : σ₁.store.WF2)
    (hbm : ∀ c, σ₁.store.viewE? dom = some (.bvar c) → domMatchSl σ₁.store dom acc ta = false)
    (h2 : instListRevHF2 dom acc 0 σ₁ = .ok (dom', σ₂)) (h3 : defeqArgH k fe d a ta dom' σ₂ = .ok (true, σ₃)) :
    inferSpineDHF2 k fe d ty acc (a :: rest) σ = inferSpineDHF2 k fe d body (acc.push a) rest σ₃ := by
  cases hm : domMatchSl σ₁.store dom acc ta with
  | false => exact spineD_pi_miss k fe d hv h1 hm h2 h3
  | true =>
    have hnb : ∀ c, σ₁.store.viewE? dom ≠ some (.bvar c) := by
      intro c hc
      rw [hbm c hc] at hm
      cases hm
    obtain ⟨rfl, rfl⟩ := instListRevHF2_hit hwf hnb hm h2
    obtain ⟨-, rfl⟩ := defeqArgH_self hk hkE h3
    exact spineD_pi_hit k fe d hv h1 hm

/-- The same at the knot's level record (`knotHF2 L fe B n e`): the level is above `0` because the argument's
inference returned. -/
theorem spineD_pi_miss_knot (L : Lim2) (fe : EnvV) (B : Bodies) (n : Nat) (e : Bool) (d : Nat)
    {ty dom body a ta dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body))
    (h1 : (knotHF2 L fe B n e).infer d a σ = .ok (ta, σ₁)) (hwf : σ₁.store.WF2)
    (hbm : ∀ c, σ₁.store.viewE? dom = some (.bvar c) → domMatchSl σ₁.store dom acc ta = false)
    (h2 : instListRevHF2 dom acc 0 σ₁ = .ok (dom', σ₂))
    (h3 : defeqArgH (knotHF2 L fe B n e) fe d a ta dom' σ₂ = .ok (true, σ₃)) :
    inferSpineDHF2 (knotHF2 L fe B n e) fe d ty acc (a :: rest) σ =
      inferSpineDHF2 (knotHF2 L fe B n e) fe d body (acc.push a) rest σ₃ := by
  obtain ⟨m, rfl⟩ := knot_level_of_infer h1
  exact spineD_pi_miss_any _ fe d (knot_defeq_self L fe B m e d) (knot_defeqE_self L fe B m e d) hv h1 hwf hbm h2 h3

end ConLecheX86.F2.Prove.F7.Infer.Body.App
