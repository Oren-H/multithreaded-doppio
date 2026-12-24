import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F5c.ILPTab
import ConLecheX86.F2.Model2.Copy3

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F5c

section Arms

variable {ks us : List Handle}

/-- `ILPS.internF2` is the store's `internE2` with the table untouched. -/
theorem internF2_of {s : ILPS} {v : NodeE} {r : Handle} {st' : Store} (hi : s.st.internE2 v = some (r, st')) :
    s.internF2 v = some (r, { st := st', tab := s.tab }) := by
  unfold ILPS.internF2; rw [hi]

theorem internF2_inv {s s' : ILPS} {v : NodeE} {r : Handle} (hi : s.internF2 v = some (r, s')) :
    s.st.internE2 v = some (r, s'.st) ∧ s'.tab = s.tab := by
  unfold ILPS.internF2 at hi
  split at hi
  · rename_i h st' he
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨he, rfl⟩
  · cases hi

theorem enter_cut {c : Handle} {s : ILPS} (hc : s.st.hasLP c = false) :
    instLPEnterTF2 ks us c s = some (c, s) := by
  rw [instLPEnterTF2.eq_def]; simp [hc]

theorem enter_go {c : Handle} {s : ILPS} (hc : s.st.hasLP c = true) :
    instLPEnterTF2 ks us c s = instLPGoTF2 ks us c s := by
  rw [instLPEnterTF2.eq_def]; simp [hc]

/-- The probe's hit: the slot's result, the state unchanged. -/
theorem go_hit {h r : Handle} {s : ILPS} (hh : s.hit h = some r) :
    instLPGoTF2 ks us h s = some (r, s) := by
  rw [instLPGoTF2.eq_def]; simp only [hh]

theorem go_bvar {s : ILPS} {h : Handle} {i : Nat} (hm : s.hit h = none) (hv : s.st.viewE? h = some (.bvar i)) :
    instLPGoTF2 ks us h s = some (h, s) := by
  rw [instLPGoTF2.eq_def]; simp only [hm, hv]

theorem go_lit {s : ILPS} {h : Handle} {v : NodeE} (hm : s.hit h = none) (hv : s.st.viewE? h = some v)
    (hl : (∃ n, v = .natLit n) ∨ (∃ s, v = .strLit s)) :
    instLPGoTF2 ks us h s = some (h, s) := by
  rcases hl with ⟨n, rfl⟩ | ⟨t, rfl⟩
  · rw [instLPGoTF2.eq_def]; simp only [hm, hv]
  · rw [instLPGoTF2.eq_def]; simp only [hm, hv]

theorem go_sort_run {s s2 : ILPS} {st1 : Store} {h u u' r : Handle} (hm : s.hit h = none)
    (hv : s.st.viewE? h = some (.sort u)) (h1 : substLWF2 s.st ks us u = some (u', st1))
    (hi : ({ st := st1, tab := s.tab } : ILPS).internF2 (.sort u') = some (r, s2)) :
    instLPGoTF2 ks us h s = some (r, s2.put h r) := by
  rw [instLPGoTF2.eq_def]
  simp only [hm, hv, h1, hi, ilpOut]

theorem go_const_run {s s2 : ILPS} {st1 : Store} {h n vs vs' r : Handle} (hm : s.hit h = none)
    (hv : s.st.viewE? h = some (.const n vs)) (h1 : substLsNodeWMkF2 s.st ks us vs = some (vs', st1))
    (hi : ({ st := st1, tab := s.tab } : ILPS).internF2 (.const n vs') = some (r, s2)) :
    instLPGoTF2 ks us h s = some (r, s2.put h r) := by
  rw [instLPGoTF2.eq_def]
  simp only [hm, hv, h1, hi, ilpOut]

theorem go_fvar_run {s s1 s2 : ILPS} {h ty ty' r : Handle} {idx : Nat} (hm : s.hit h = none)
    (hv : s.st.viewE? h = some (.fvar idx ty)) (ht : ty < h) (hix : idx < 2 ^ 29)
    (h1 : instLPEnterTF2 ks us ty s = some (ty', s1)) (hi : s1.internF2 (.fvar idx ty') = some (r, s2)) :
    instLPGoTF2 ks us h s = some (r, s2.put h r) := by
  rw [instLPGoTF2.eq_def]
  simp only [hm, hv, dite_eq_left ht, h1, ite_eq_left hix, hi, ilpOut]

theorem go_app_run {s s1 s2 s3 : ILPS} {h f a f' a' r : Handle} (hm : s.hit h = none)
    (hv : s.st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : instLPEnterTF2 ks us f s = some (f', s1)) (h2 : instLPEnterTF2 ks us a s1 = some (a', s2))
    (hi : s2.internF2 (.app f' a') = some (r, s3)) :
    instLPGoTF2 ks us h s = some (r, s3.put h r) := by
  rw [instLPGoTF2.eq_def]
  simp only [hm, hv, dite_eq_left hf, dite_eq_left ha, h1, h2, hi, ilpOut]

theorem go_lam_run {s s1 s2 s3 : ILPS} {h ty b ty' b' r : Handle} (hm : s.hit h = none)
    (hv : s.st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h)
    (h1 : instLPEnterTF2 ks us ty s = some (ty', s1)) (h2 : instLPEnterTF2 ks us b s1 = some (b', s2))
    (hi : s2.internF2 (.lam ty' b') = some (r, s3)) :
    instLPGoTF2 ks us h s = some (r, s3.put h r) := by
  rw [instLPGoTF2.eq_def]
  simp only [hm, hv, dite_eq_left ht, dite_eq_left hb, h1, h2, hi, ilpOut]

theorem go_forallE_run {s s1 s2 s3 : ILPS} {h ty b ty' b' r : Handle} (hm : s.hit h = none)
    (hv : s.st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h)
    (h1 : instLPEnterTF2 ks us ty s = some (ty', s1)) (h2 : instLPEnterTF2 ks us b s1 = some (b', s2))
    (hi : s2.internF2 (.forallE ty' b') = some (r, s3)) :
    instLPGoTF2 ks us h s = some (r, s3.put h r) := by
  rw [instLPGoTF2.eq_def]
  simp only [hm, hv, dite_eq_left ht, dite_eq_left hb, h1, h2, hi, ilpOut]

theorem go_letE_run {s s1 s2 s3 s4 : ILPS} {h ty x b ty' x' b' r : Handle} (hm : s.hit h = none)
    (hv : s.st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h)
    (h1 : instLPEnterTF2 ks us ty s = some (ty', s1)) (h2 : instLPEnterTF2 ks us x s1 = some (x', s2))
    (h3 : instLPEnterTF2 ks us b s2 = some (b', s3)) (hi : s3.internF2 (.letE ty' x' b') = some (r, s4)) :
    instLPGoTF2 ks us h s = some (r, s4.put h r) := by
  rw [instLPGoTF2.eq_def]
  simp only [hm, hv, dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, h1, h2, h3, hi, ilpOut]

theorem go_proj_run {s s1 s2 : ILPS} {h sn e e' r : Handle} {i : Nat} (hm : s.hit h = none)
    (hv : s.st.viewE? h = some (.proj sn i e)) (he : e < h)
    (h1 : instLPEnterTF2 ks us e s = some (e', s1)) (hi : s1.internF2 (.proj sn i e') = some (r, s2)) :
    instLPGoTF2 ks us h s = some (r, s2.put h r) := by
  rw [instLPGoTF2.eq_def]
  simp only [hm, hv, dite_eq_left he, h1, hi, ilpOut]

/-! ## The level-list node (`st_mk_llist`: `internLsC2`, the padding maker) -/

theorem lsnode_cut {st : Store} {h : Handle} (hc : st.hasLP h = false) :
    substLsNodeWMkF2 st ks us h = some (h, st) := by
  rw [lp_lsnode_def]; simp [hc]

theorem lsnode_run {st st1 st2 : Store} {h r : Handle} {hs hs' : List Handle} (hc : st.hasLP h = true)
    (hv : st.viewLs? h = some hs) (h1 : substLsWF2 ks us st hs = some (hs', st1))
    (hm : st1.internLsC2 hs' = some (r, st2)) :
    substLsNodeWMkF2 st ks us h = some (r, st2) := by
  rw [lp_lsnode_def]
  simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, hv, h1]
  exact hm

end Arms

/-! ## The probe against the area's image -/

end ConLecheX86.F2.Prove.F5c
