import ConLecheX86.F2.Prove.Walk.GoModel

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

variable {args : Array Handle} {n k : Nat}

theorem go_lam_edge {st st1 st2 : Store} {h ty b ty' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hdl : ¬ d < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (hm : st1.mkLam2 ty' b = some (r, st2)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st2 }) := by
  rw [instRevGoF2]
  simp only [hv, dif_pos ht, dif_pos hb, if_neg hdl, withMemo, memoNever, Bool.false_eq_true, if_false, h1]
  simp only [Store.mkLam2] at hm
  simp only [Store.internE2] at hm
  simp only [WS.internF2, Store.internEC2, Store.internE2]
  try rw [Store.internC2_fixed rfl]
  simp only [hm]

theorem go_forallE_edge {st st1 st2 : Store} {h ty b ty' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hdl : ¬ d < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (hm : st1.mkForallE2 ty' b = some (r, st2)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st2 }) := by
  rw [instRevGoF2]
  simp only [hv, dif_pos ht, dif_pos hb, if_neg hdl, withMemo, memoNever, Bool.false_eq_true, if_false, h1]
  simp only [Store.mkForallE2] at hm
  simp only [Store.internE2] at hm
  simp only [WS.internF2, Store.internEC2, Store.internE2]
  try rw [Store.internC2_fixed rfl]
  simp only [hm]

theorem go_letE_edge {st st1 st2 st3 : Store} {h ty x b ty' x' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) (hdl : ¬ d < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (h2 : instRevEnterF2 memoNever args n k x d { st := st1 } = some (x', { st := st2 }))
    (hm : st2.mkLetE2 ty' x' b = some (r, st3)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st3 }) := by
  rw [instRevGoF2]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb, if_neg hdl, withMemo, memoNever, Bool.false_eq_true,
    if_false, h1, h2]
  simp only [Store.mkLetE2] at hm
  simp only [Store.internE2] at hm
  simp only [WS.internF2, Store.internEC2, Store.internE2]
  try rw [Store.internC2_fixed rfl]
  simp only [hm]

end ConLecheX86.F2.Prove.Walk
