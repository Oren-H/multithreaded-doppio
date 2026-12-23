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
    (hv : s.st.viewE? h = some (.fvar idx ty)) (ht : ty < h)
    (h1 : gxEnter sl k ks us ty s = some (ty', s1)) (hi : internX s1 (.fvar idx ty') = some (r, s2)) :
    gxGo sl k ks us h s = some (r, { s2 with lx := lxPut sl k s2.lx h r }) := by
  rw [gxGo.eq_def]
  simp only [hm, hv, dite_eq_left ht, h1, hi, gxOut]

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

theorem lsx_run {s : ILPX} {st1 st2 : Store} {vs g : Handle} {hs hs' : List Handle} (hc : s.st.hasLP vs = true)
    (hm : lxHit sl k s.lx vs = none) (hv : s.st.viewLs? vs = some hs) (h1 : substLsWF2 ks us s.st hs = some (hs', st1))
    (h2 : st1.internLsC2 hs' = some (g, st2)) :
    lsNodeX sl k ks us vs s = some (g, { st := st2, lx := lxPut sl k s.lx vs g }) := by
  unfold lsNodeX; simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, hm, hv, h1, h2]

/-! ## The probe and the write -/

end ConLecheX86.Hand.Lx
