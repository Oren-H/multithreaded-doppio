import ConLecheX86.Prove.F5.InstLiftGoModel
import ConLecheX86.F2.Prove.F5.InstLiftBModel
import ConLecheX86.F2.Store.Store2

open Kraken.X64

namespace ConLecheX86.F2.Prove.F5.InstLiftB

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

theorem ilwE_cut {vs : Array Handle} {st : Store} {x : Handle} {c : Nat} (hc : lbrCut st x c = true) :
    ilwE vs x c st = some (x, st) := by
  rw [ilwE, if_pos hc]

theorem ilwE_go {vs : Array Handle} {st : Store} {x : Handle} {c : Nat} (hc : lbrCut st x c = false) :
    ilwE vs x c st = ilw vs x c st := by
  rw [ilwE]; simp [hc]

theorem il_leaf {vs : Array Handle} {st : Store} {h : Handle} {c : Nat} {v : NodeE} (hv : st.viewE? h = some v)
    (h1 : tagOf (.e v) ≠ 1) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6) (h7 : tagOf (.e v) ≠ 7)
    (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) :
    ilw vs h c st = some (h, st) := by
  rw [ilw]
  cases v <;> simp_all [tagOf]

theorem il_bvar_self {vs : Array Handle} {st : Store} {h : Handle} {c j : Nat} (hv : st.viewE? h = some (.bvar j))
    (hj : j < c) : ilw vs h c st = some (h, st) := by
  rw [ilw]; simp only [hv, if_pos hj]

theorem il_bvar_lower {vs : Array Handle} {st : Store} {h : Handle} {c j : Nat}
    (hv : st.viewE? h = some (.bvar j)) (hj : ¬ j < c) (hk : ¬ j - c < vs.size) :
    ilw vs h c st = st.mkBVar2 (j - vs.size) := by
  rw [ilw]; simp only [hv, if_neg hj, dif_neg hk, Store.mkBVar2]

/-- `bvar j`, `j - c < k`: the value `vs[j - c]` lifted by `c` (`lift_loose(v, c, 0)`). -/
theorem il_bvar_val {vs : Array Handle} {st : Store} {h : Handle} {c j : Nat}
    (hv : st.viewE? h = some (.bvar j)) (hj : ¬ j < c) (hk : j - c < vs.size) :
    ilw vs h c st = lwTop c vs[j - c] 0 st := by
  rw [ilw]; simp only [hv, if_neg hj, dif_pos hk]

theorem il_app_run {vs : Array Handle} {st st1 st2 : Store} {h f a f' a' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : ilwE vs f c st = some (f', st1)) (h2 : ilwE vs a c st1 = some (a', st2)) :
    ilw vs h c st = st2.mkApp2 f' a' := by
  rw [ilw]
  simp only [hv, dif_pos hf, dif_pos ha, h1, h2, Store.mkApp2]

theorem il_lam_run {vs : Array Handle} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hc1 : c < satLbr)
    (h1 : ilwE vs ty c st = some (ty', st1)) (h2 : ilwE vs b (c + 1) st1 = some (b', st2)) :
    ilw vs h c st = st2.mkLam2 ty' b' := by
  rw [ilw]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkLam2]

theorem il_forallE_run {vs : Array Handle} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hc1 : c < satLbr)
    (h1 : ilwE vs ty c st = some (ty', st1)) (h2 : ilwE vs b (c + 1) st1 = some (b', st2)) :
    ilw vs h c st = st2.mkForallE2 ty' b' := by
  rw [ilw]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkForallE2]

theorem il_letE_run {vs : Array Handle} {st st1 st2 st3 : Store} {h ty x b ty' x' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) (hc1 : c < satLbr)
    (h1 : ilwE vs ty c st = some (ty', st1)) (h2 : ilwE vs x c st1 = some (x', st2))
    (h3 : ilwE vs b (c + 1) st2 = some (b', st3)) :
    ilw vs h c st = st3.mkLetE2 ty' x' b' := by
  rw [ilw]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb, if_pos hc1, h1, h2, h3, Store.mkLetE2]

theorem il_proj_run {vs : Array Handle} {st st1 : Store} {h sn e e' : Handle} {i c : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (h1 : ilwE vs e c st = some (e', st1)) :
    ilw vs h c st = st1.mkProj2 sn i e' := by
  rw [ilw]
  simp only [hv, dif_pos he, h1, Store.mkProj2]

end ConLecheX86.F2.Prove.F5.InstLiftB
