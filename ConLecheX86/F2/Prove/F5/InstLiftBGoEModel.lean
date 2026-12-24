import ConLecheX86.F2.Prove.F5.InstLiftBModel

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F5.InstLiftB

theorem il_lam_edge {vs : Array Handle} {st st1 : Store} {h ty b ty' : Handle}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (h1 : ilwE vs ty satLbr st = some (ty', st1)) :
    ilw vs h satLbr st = st1.mkLam2 ty' b := by
  rw [ilw]
  simp only [hv, dif_pos ht, dif_pos hb, h1, if_neg (Nat.lt_irrefl satLbr), Store.mkLam2]

theorem il_forallE_edge {vs : Array Handle} {st st1 : Store} {h ty b ty' : Handle}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (h1 : ilwE vs ty satLbr st = some (ty', st1)) :
    ilw vs h satLbr st = st1.mkForallE2 ty' b := by
  rw [ilw]
  simp only [hv, dif_pos ht, dif_pos hb, h1, if_neg (Nat.lt_irrefl satLbr), Store.mkForallE2]

theorem il_letE_edge {vs : Array Handle} {st st1 st2 : Store} {h ty x b ty' x' : Handle}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h)
    (h1 : ilwE vs ty satLbr st = some (ty', st1)) (h2 : ilwE vs x satLbr st1 = some (x', st2)) :
    ilw vs h satLbr st = st2.mkLetE2 ty' x' b := by
  rw [ilw]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb, h1, h2, if_neg (Nat.lt_irrefl satLbr), Store.mkLetE2]

end ConLecheX86.F2.Prove.F5.InstLiftB
