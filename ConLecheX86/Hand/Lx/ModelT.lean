import ConLecheX86.Hand.Lx.Model

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Lx

variable {sl : Handle → Nat} {k : LxKey} {ks us : List Handle}

/-- `internX` is the store's `internE2` with LX untouched. -/
theorem internX_of {s : ILPX} {v : NodeE} {r : Handle} {st' : Store} (hi : s.st.internE2 v = some (r, st')) :
    internX s v = some (r, { s with st := st' }) := by
  unfold internX; rw [hi]

theorem internX_inv {s s' : ILPX} {v : NodeE} {r : Handle} (hi : internX s v = some (r, s')) :
    s.st.internE2 v = some (r, s'.st) ∧ s'.lx = s.lx := by
  unfold internX at hi
  split at hi
  · rename_i h st' he
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨he, rfl⟩
  · cases hi

theorem gx_enter_cut {c : Handle} {s : ILPX} (hc : s.st.hasLP c = false) :
    gxEnter sl k ks us c s = some (c, s) := by
  rw [gxEnter.eq_def]; simp [hc]

theorem gx_enter_go {c : Handle} {s : ILPX} (hc : s.st.hasLP c = true) :
    gxEnter sl k ks us c s = gxGo sl k ks us c s := by
  rw [gxEnter.eq_def]; simp [hc]

theorem gx_bvar {s : ILPX} {h : Handle} {i : Nat} (hm : lxHit sl k s.lx h = none)
    (hv : s.st.viewE? h = some (.bvar i)) :
    gxGo sl k ks us h s = some (h, s) := by
  rw [gxGo.eq_def]; simp only [hm, hv]

theorem gx_lit {s : ILPX} {h : Handle} {v : NodeE} (hm : lxHit sl k s.lx h = none) (hv : s.st.viewE? h = some v)
    (hl : (∃ n, v = .natLit n) ∨ (∃ s, v = .strLit s)) :
    gxGo sl k ks us h s = some (h, s) := by
  rcases hl with ⟨n, rfl⟩ | ⟨t, rfl⟩
  · rw [gxGo.eq_def]; simp only [hm, hv]
  · rw [gxGo.eq_def]; simp only [hm, hv]

theorem gx_sort_run {s s2 : ILPX} {st1 : Store} {h u u' r : Handle} (hm : lxHit sl k s.lx h = none)
    (hv : s.st.viewE? h = some (.sort u)) (h1 : substLWF2 s.st ks us u = some (u', st1))
    (hi : internX { s with st := st1 } (.sort u') = some (r, s2)) :
    gxGo sl k ks us h s = some (r, { s2 with lx := lxPut sl k s2.lx h r }) := by
  rw [gxGo.eq_def]
  simp only [hm, hv, h1, hi, gxOut]

theorem gx_const_run {s s1 s2 : ILPX} {h n vs vs' r : Handle} (hm : lxHit sl k s.lx h = none)
    (hv : s.st.viewE? h = some (.const n vs)) (h1 : lsNodeX sl k ks us vs s = some (vs', s1))
    (hi : internX s1 (.const n vs') = some (r, s2)) :
    gxGo sl k ks us h s = some (r, { s2 with lx := lxPut sl k s2.lx h r }) := by
  rw [gxGo.eq_def]
  simp only [hm, hv, h1, hi, gxOut]

theorem gx_fvar_run {s s1 s2 : ILPX} {h ty ty' r : Handle} {idx : Nat} (hm : lxHit sl k s.lx h = none)
    (hv : s.st.viewE? h = some (.fvar idx ty)) (ht : ty < h) (hix : idx < 2 ^ 29)
    (h1 : gxEnter sl k ks us ty s = some (ty', s1)) (hi : internX s1 (.fvar idx ty') = some (r, s2)) :
    gxGo sl k ks us h s = some (r, { s2 with lx := lxPut sl k s2.lx h r }) := by
  rw [gxGo.eq_def]
  simp only [hm, hv, dite_eq_left ht, h1, ite_eq_left hix, hi, gxOut]

theorem gx_app_run {s s1 s2 s3 : ILPX} {h f a f' a' r : Handle} (hm : lxHit sl k s.lx h = none)
    (hv : s.st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : gxEnter sl k ks us f s = some (f', s1)) (h2 : gxEnter sl k ks us a s1 = some (a', s2))
    (hi : internX s2 (.app f' a') = some (r, s3)) :
    gxGo sl k ks us h s = some (r, { s3 with lx := lxPut sl k s3.lx h r }) := by
  rw [gxGo.eq_def]
  simp only [hm, hv, dite_eq_left hf, dite_eq_left ha, h1, h2, hi, gxOut]

theorem gx_lam_run {s s1 s2 s3 : ILPX} {h ty b ty' b' r : Handle} (hm : lxHit sl k s.lx h = none)
    (hv : s.st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h)
    (h1 : gxEnter sl k ks us ty s = some (ty', s1)) (h2 : gxEnter sl k ks us b s1 = some (b', s2))
    (hi : internX s2 (.lam ty' b') = some (r, s3)) :
    gxGo sl k ks us h s = some (r, { s3 with lx := lxPut sl k s3.lx h r }) := by
  rw [gxGo.eq_def]
  simp only [hm, hv, dite_eq_left ht, dite_eq_left hb, h1, h2, hi, gxOut]

theorem gx_forallE_run {s s1 s2 s3 : ILPX} {h ty b ty' b' r : Handle} (hm : lxHit sl k s.lx h = none)
    (hv : s.st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h)
    (h1 : gxEnter sl k ks us ty s = some (ty', s1)) (h2 : gxEnter sl k ks us b s1 = some (b', s2))
    (hi : internX s2 (.forallE ty' b') = some (r, s3)) :
    gxGo sl k ks us h s = some (r, { s3 with lx := lxPut sl k s3.lx h r }) := by
  rw [gxGo.eq_def]
  simp only [hm, hv, dite_eq_left ht, dite_eq_left hb, h1, h2, hi, gxOut]

theorem gx_letE_run {s s1 s2 s3 s4 : ILPX} {h ty x b ty' x' b' r : Handle} (hm : lxHit sl k s.lx h = none)
    (hv : s.st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h)
    (h1 : gxEnter sl k ks us ty s = some (ty', s1)) (h2 : gxEnter sl k ks us x s1 = some (x', s2))
    (h3 : gxEnter sl k ks us b s2 = some (b', s3)) (hi : internX s3 (.letE ty' x' b') = some (r, s4)) :
    gxGo sl k ks us h s = some (r, { s4 with lx := lxPut sl k s4.lx h r }) := by
  rw [gxGo.eq_def]
  simp only [hm, hv, dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, h1, h2, h3, hi, gxOut]

theorem gx_proj_run {s s1 s2 : ILPX} {h sn e e' r : Handle} {i : Nat} (hm : lxHit sl k s.lx h = none)
    (hv : s.st.viewE? h = some (.proj sn i e)) (he : e < h)
    (h1 : gxEnter sl k ks us e s = some (e', s1)) (hi : internX s1 (.proj sn i e') = some (r, s2)) :
    gxGo sl k ks us h s = some (r, { s2 with lx := lxPut sl k s2.lx h r }) := by
  rw [gxGo.eq_def]
  simp only [hm, hv, dite_eq_left he, h1, hi, gxOut]

/-! ## The `const` arm's level list -/

theorem lsx_cut {s : ILPX} {vs : Handle} (hc : s.st.hasLP vs = false) :
    lsNodeX sl k ks us vs s = some (vs, s) := by
  unfold lsNodeX; simp [hc]

theorem lsx_hit {s : ILPX} {vs r : Handle} (hc : s.st.hasLP vs = true) (hh : lxHit sl k s.lx vs = some r) :
    lsNodeX sl k ks us vs s = some (r, s) := by
  unfold lsNodeX; simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, hh]

/-- A level that is a name alone, or has none. -/
def Plain (st : Store) (u : Handle) : Prop := st.hasLP u = false ∨ ∃ n, st.viewL? u = some (.param n)

theorem plainB_true {st : Store} {u : Handle} (hp : Plain st u) : plainB st u = true := by
  unfold plainB
  rcases hp with hp | ⟨n, hp⟩
  · rw [hp]; rfl
  · rw [hp]; exact Bool.or_true _

theorem plainB_false {st : Store} {u : Handle} (hp : ¬ Plain st u) : plainB st u = false := by
  have h1 : st.hasLP u = true := by
    cases h : st.hasLP u with
    | true => rfl
    | false => exact absurd (Or.inl h) hp
  unfold plainB
  rw [h1]
  split
  · rename_i n hn; exact absurd (Or.inr ⟨n, hn⟩) hp
  · rfl

/-- A plain level: `lvl_subst`'s model, LX not asked. -/
theorem lvX_plain {s : ILPX} {u r : Handle} {st1 : Store} (hp : Plain s.st u) (h1 : substLWF2 s.st ks us u = some (r, st1)) :
    lvX sl k ks us u s = some (r, { s with st := st1 }) := by
  unfold lvX; rw [plainB_true hp]; simp only [ite_true, h1]

theorem lvX_hit {s : ILPX} {u r : Handle} (hp : ¬ Plain s.st u) (hh : lxHit sl k s.lx u = some r) : lvX sl k ks us u s = some (r, s) := by
  unfold lvX; rw [plainB_false hp]; simp only [Bool.false_eq_true, ite_false, hh]

theorem lvX_miss {s : ILPX} {u r : Handle} {st1 : Store} (hp : ¬ Plain s.st u) (hm : lxHit sl k s.lx u = none) (h1 : substLWF2 s.st ks us u = some (r, st1)) :
    lvX sl k ks us u s = some (r, { st := st1, lx := lxPut sl k s.lx u r }) := by
  unfold lvX; rw [plainB_false hp]; simp only [Bool.false_eq_true, ite_false, hm, h1]

/-- One level inverted: `lvl_subst`'s model and no write, a hit, or `lvl_subst`'s model and the entry. -/
theorem lvX_inv {s s' : ILPX} {u r : Handle} (h : lvX sl k ks us u s = some (r, s')) :
    (Plain s.st u ∧ substLWF2 s.st ks us u = some (r, s'.st) ∧ s'.lx = s.lx) ∨ (¬ Plain s.st u ∧ lxHit sl k s.lx u = some r ∧ s' = s) ∨
      (¬ Plain s.st u ∧ lxHit sl k s.lx u = none ∧ substLWF2 s.st ks us u = some (r, s'.st) ∧ s'.lx = lxPut sl k s.lx u r) := by
  by_cases hp : Plain s.st u
  · cases h1 : substLWF2 s.st ks us u with
    | none =>
      unfold lvX at h; rw [plainB_true hp] at h; simp only [ite_true, h1, reduceCtorEq] at h
    | some q =>
      obtain ⟨r1, st1⟩ := q
      rw [lvX_plain hp h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨hp, rfl, rfl⟩
  · cases hh : lxHit sl k s.lx u with
    | some r1 =>
      rw [lvX_hit hp hh] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨hp, rfl, rfl⟩)
    | none =>
      cases h1 : substLWF2 s.st ks us u with
      | none => unfold lvX at h; rw [plainB_false hp] at h; simp only [Bool.false_eq_true, ite_false, hh, h1, reduceCtorEq] at h
      | some q =>
        obtain ⟨r1, st1⟩ := q
        rw [lvX_miss hp hh h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inr ⟨hp, rfl, rfl, rfl⟩)

theorem lvsX_nil (s : ILPX) : lvsX sl k ks us [] s = some ([], s) := rfl

theorem lvsX_cons_inv {s s' : ILPX} {u : Handle} {hs rs : List Handle} (h : lvsX sl k ks us (u :: hs) s = some (rs, s')) :
    ∃ r s1 rs', lvX sl k ks us u s = some (r, s1) ∧ lvsX sl k ks us hs s1 = some (rs', s') ∧ rs = r :: rs' := by
  unfold lvsX at h
  split at h
  · cases h
  · rename_i r s1 h1
    split at h
    · cases h
    · rename_i rs' s2 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨r, s1, rs', h1, h2, rfl⟩

/-- **One level more** at the end of the list: the loop's step. -/
theorem lvsX_snoc {u r : Handle} {s2 : ILPX} : ∀ {hs : List Handle} {s s1 : ILPX} {rs : List Handle}, lvsX sl k ks us hs s = some (rs, s1) → lvX sl k ks us u s1 = some (r, s2) →
    lvsX sl k ks us (hs ++ [u]) s = some (rs ++ [r], s2)
  | [], s, s1, rs, h, h1 => by
    cases h
    show lvsX sl k ks us [u] s = _
    unfold lvsX; rw [h1]; rfl
  | v :: hs, s, s1, rs, h, h1 => by
    obtain ⟨r', s', rs', e1, e2, rfl⟩ := lvsX_cons_inv h
    show lvsX sl k ks us (v :: (hs ++ [u])) s = _
    unfold lvsX; rw [e1]; dsimp only; rw [lvsX_snoc e2 h1]; rfl

theorem lsx_run {s s1 : ILPX} {st2 : Store} {vs g : Handle} {hs hs' : List Handle} (hc : s.st.hasLP vs = true)
    (hm : lxHit sl k s.lx vs = none) (hv : s.st.viewLs? vs = some hs) (h1 : lvsX sl k ks us hs s = some (hs', s1))
    (h2 : s1.st.internLsC2 hs' = some (g, st2)) :
    lsNodeX sl k ks us vs s = some (g, { st := st2, lx := lxPut sl k s1.lx vs g }) := by
  unfold lsNodeX; simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, hm, hv, h1, h2]

/-! ## The probe and the write -/

end ConLecheX86.Hand.Lx
