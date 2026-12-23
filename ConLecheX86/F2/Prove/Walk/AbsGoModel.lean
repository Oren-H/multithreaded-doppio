import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.Walk.AbsSelf
import ConLecheX86.Prove.Walk.AbsSelf
import ConLecheX86.F2.Store.Views2
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.AbsGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk

theorem awrE_cut {d k : Nat} {st : Store} {x : Handle} {c : Nat} (hc : fvCut st x = true) :
    awrE d k x c st = some (x, st) := by
  rw [awrE, if_pos (ConLecheX86.Prove.Walk.absCut_of_fvCut hc)]

theorem awrE_go {d k : Nat} {st : Store} {x : Handle} {c : Nat} (_hc : fvCut st x = false) (hwf : st.WF)
    (hd : (st.decodeE x).isSome) {p : Handle × Store} (hrun : awr d k x c st = some p) :
    awrE d k x c st = some p :=
  ConLecheX86.F2.Prove.Walk.awrE_go_of hwf hd hrun

theorem awr_leaf {d k : Nat} {st : Store} {h : Handle} {c : Nat} {v : NodeE} (hv : st.viewE? h = some v)
    (h2 : tagOf (.e v) ≠ 2) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6) (h7 : tagOf (.e v) ≠ 7)
    (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) :
    awr d k h c st = some (h, st) := by
  rw [awr]
  cases v <;> simp_all [tagOf]

/-- An fvar of the range becomes a bound variable. -/
theorem awr_fvar_in {d k : Nat} {st : Store} {h : Handle} {c idx ty : Nat} (hv : st.viewE? h = some (.fvar idx ty))
    (h1 : d ≤ idx) (h2 : idx < d + k) : awr d k h c st = st.internE2 (.bvar (c + (d + k - 1 - idx))) := by
  rw [awr]
  simp only [hv, h1, h2, and_self, if_true]

/-- An fvar outside the range is kept. -/
theorem awr_fvar_out {d k : Nat} {st : Store} {h : Handle} {c idx ty : Nat} (hv : st.viewE? h = some (.fvar idx ty))
    (hn : ¬ (d ≤ idx ∧ idx < d + k)) : awr d k h c st = some (h, st) := by
  rw [awr]
  simp only [hv, hn, if_false]

theorem awr_app_run {d k : Nat} {st st1 st2 : Store} {h f a f' a' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : awrE d k f c st = some (f', st1)) (h2 : awrE d k a c st1 = some (a', st2)) :
    awr d k h c st = st2.mkApp2 f' a' := by
  rw [awr]
  simp only [hv, dif_pos hf, dif_pos ha, h1, h2, Store.mkApp2]

theorem awr_lam_run {d k : Nat} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : awrE d k ty c st = some (ty', st1)) (h2 : awrE d k b (c + 1) st1 = some (b', st2)) :
    awr d k h c st = st2.mkLam2 ty' b' := by
  rw [awr]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkLam2]

theorem awr_forallE_run {d k : Nat} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : awrE d k ty c st = some (ty', st1)) (h2 : awrE d k b (c + 1) st1 = some (b', st2)) :
    awr d k h c st = st2.mkForallE2 ty' b' := by
  rw [awr]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkForallE2]

theorem awr_letE_run {d k : Nat} {st st1 st2 st3 : Store} {h ty x b ty' x' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : awrE d k ty c st = some (ty', st1)) (h2 : awrE d k x c st1 = some (x', st2))
    (h3 : awrE d k b (c + 1) st2 = some (b', st3)) :
    awr d k h c st = st3.mkLetE2 ty' x' b' := by
  rw [awr]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb, if_pos hc1, h1, h2, h3, Store.mkLetE2]

theorem awr_proj_run {d k : Nat} {st st1 : Store} {h sn e e' : Handle} {i c : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (h1 : awrE d k e c st = some (e', st1)) :
    awr d k h c st = st1.mkProj2 sn i e' := by
  rw [awr]
  simp only [hv, dif_pos he, h1, Store.mkProj2]

/-- The maker on a viewed node's own content, in a well-formed larger store: the node, the store unchanged. -/
theorem internE2_self {st st2 : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) (hwf : st2.WF)
    (hx : Ext st st2) : st2.internE2 v = some (h, st2) :=
  internE_found hwf hx (node?_of_viewE hv)

theorem awr_app_same {d k : Nat} {st st1 st2 : Store} {h f a : Handle} {c : Nat}
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : awrE d k f c st = some (f, st1)) (h2 : awrE d k a c st1 = some (a, st2)) (hwf : st2.WF)
    (hx : Ext st st2) : awr d k h c st = some (h, st2) := by
  rw [awr_app_run hv hf ha h1 h2]; exact internE2_self hv hwf hx

theorem awr_lam_same {d k : Nat} {st st1 st2 : Store} {h ty b : Handle} {c : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : awrE d k ty c st = some (ty, st1)) (h2 : awrE d k b (c + 1) st1 = some (b, st2)) (hwf : st2.WF)
    (hx : Ext st st2) : awr d k h c st = some (h, st2) := by
  rw [awr_lam_run hv ht hb hc1 h1 h2]; exact internE2_self hv hwf hx

theorem awr_forallE_same {d k : Nat} {st st1 st2 : Store} {h ty b : Handle} {c : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : awrE d k ty c st = some (ty, st1)) (h2 : awrE d k b (c + 1) st1 = some (b, st2)) (hwf : st2.WF)
    (hx : Ext st st2) : awr d k h c st = some (h, st2) := by
  rw [awr_forallE_run hv ht hb hc1 h1 h2]; exact internE2_self hv hwf hx

theorem awr_letE_same {d k : Nat} {st st1 st2 st3 : Store} {h ty x b : Handle} {c : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx' : x < h) (hb : b < h) (hc1 : c + 1 < absLim)
    (h1 : awrE d k ty c st = some (ty, st1)) (h2 : awrE d k x c st1 = some (x, st2))
    (h3 : awrE d k b (c + 1) st2 = some (b, st3)) (hwf : st3.WF) (hx : Ext st st3) :
    awr d k h c st = some (h, st3) := by
  rw [awr_letE_run hv ht hx' hb hc1 h1 h2 h3]; exact internE2_self hv hwf hx

theorem awr_proj_same {d k : Nat} {st st1 : Store} {h sn e : Handle} {i c : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (h1 : awrE d k e c st = some (e, st1))
    (hwf : st1.WF) (hx : Ext st st1) : awr d k h c st = some (h, st1) := by
  rw [awr_proj_run hv he h1]; exact internE2_self hv hwf hx

end ConLecheX86.F2.Prove.Walk.AbsGo
