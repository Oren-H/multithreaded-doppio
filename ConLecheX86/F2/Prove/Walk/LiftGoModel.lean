import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.Prove.Store.Views
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Walk.LiftGoModel

namespace ConLecheX86.F2.Prove.Walk.LiftGo
open_if_ns ConLecheX86.Prove.Walk.LiftGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Walk

theorem lwE_cut {amount : Nat} {st : Store} {x : Handle} {c : Nat} (hc : lbrCut st x c = true) :
    lwE amount x c st = some (x, st) := by
  rw [lwE, if_pos hc]

theorem lwE_go {amount : Nat} {st : Store} {x : Handle} {c : Nat} (hc : lbrCut st x c = false) :
    lwE amount x c st = lw amount x c st := by
  rw [lwE]; simp [hc]

theorem lw_leaf {amount : Nat} {st : Store} {h : Handle} {c : Nat} {v : NodeE} (hv : st.viewE? h = some v)
    (h1 : tagOf (.e v) ≠ 1) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6) (h7 : tagOf (.e v) ≠ 7)
    (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) :
    lw amount h c st = some (h, st) := by
  rw [lw]
  cases v <;> simp_all [tagOf]

theorem lw_bvar {amount : Nat} {st : Store} {h : Handle} {c i : Nat} (hv : st.viewE? h = some (.bvar i))
    (hci : c ≤ i) : lw amount h c st = st.mkBVar2 (i + amount) := by
  rw [lw]
  simp only [hv, if_pos hci, Store.mkBVar2]

theorem lw_app_run {amount : Nat} {st st1 st2 : Store} {h f a f' a' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : lwE amount f c st = some (f', st1)) (h2 : lwE amount a c st1 = some (a', st2)) :
    lw amount h c st = st2.mkApp2 f' a' := by
  rw [lw]
  simp only [hv, dif_pos hf, dif_pos ha, h1, h2, Store.mkApp2]

theorem lw_lam_run {amount : Nat} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < satLbr)
    (h1 : lwE amount ty c st = some (ty', st1)) (h2 : lwE amount b (c + 1) st1 = some (b', st2)) :
    lw amount h c st = st2.mkLam2 ty' b' := by
  rw [lw]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkLam2]

theorem lw_forallE_run {amount : Nat} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hc1 : c + 1 < satLbr)
    (h1 : lwE amount ty c st = some (ty', st1)) (h2 : lwE amount b (c + 1) st1 = some (b', st2)) :
    lw amount h c st = st2.mkForallE2 ty' b' := by
  rw [lw]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkForallE2]

theorem lw_letE_run {amount : Nat} {st st1 st2 st3 : Store} {h ty x b ty' x' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) (hc1 : c + 1 < satLbr)
    (h1 : lwE amount ty c st = some (ty', st1)) (h2 : lwE amount x c st1 = some (x', st2))
    (h3 : lwE amount b (c + 1) st2 = some (b', st3)) :
    lw amount h c st = st3.mkLetE2 ty' x' b' := by
  rw [lw]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb, if_pos hc1, h1, h2, h3, Store.mkLetE2]

theorem lw_proj_run {amount : Nat} {st st1 : Store} {h sn e e' : Handle} {i c : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (h1 : lwE amount e c st = some (e', st1)) :
    lw amount h c st = st1.mkProj2 sn i e' := by
  rw [lw]
  simp only [hv, dif_pos he, h1, Store.mkProj2]

end ConLecheX86.F2.Prove.Walk.LiftGo
