import ConLecheX86.M4b.Positivity
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Prove.F11.Leaf.CloseTele
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Leaf

open ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ]

/-- The Pis over `b` of the abstracted domains `ds`, the last innermost (`internForallEE d inner`). -/
noncomputable def piAll : List Handle → Handle → AM σ Handle
  | [], b => pure b
  | d :: ds, b => do
    let inner ← piAll ds b
    internForallEEF2 d inner

theorem piAll_nil (b : Handle) : (piAll [] b : AM σ Handle) = pure b := rfl

theorem piAll_cons (d : Handle) (ds : List Handle) (b : Handle) :
    (piAll (d :: ds) b : AM σ Handle) = (do let inner ← piAll ds b; internForallEEF2 d inner) := rfl

/-- One Pi more on the inside: the innermost domain's Pi first, then the others. -/
theorem piAll_snoc (pre : List Handle) (d b : Handle) :
    (piAll (pre ++ [d]) b : AM σ Handle) = (internForallEEF2 d b >>= fun x => piAll pre x) := by
  induction pre with
  | nil =>
    show (do let inner ← (pure b : AM σ Handle); internForallEEF2 d inner) = _
    rw [pure_bind]
    exact (bind_pure _).symm
  | cons p pre ih =>
    rw [List.cons_append, piAll_cons, ih, bind_assoc]
    rfl

/-- `closeTelescopeGo` on the empty list (by `rfl`). -/
theorem go_nil (i k : Nat) (body : Handle) :
    (closeTelescopeGoF2 i k [] body : AM σ Handle) = abstractRangeFastF2 coreWalkFuel body i k 0 := rfl

/-- `closeTelescopeGo` on a domain and the rest (by `rfl`). -/
theorem go_cons (i k : Nat) (d : Handle) (bs : List Handle) (body : Handle) :
    (closeTelescopeGoF2 i k (d :: bs) body : AM σ Handle) = (do
      let d' ← abstractRangeFastF2 coreWalkFuel d i k 0
      let inner ← closeTelescopeGoF2 i (k + 1) bs body
      internForallEEF2 d' inner) := rfl

/-- **The rest at the loop's exit**: the body's abstraction, then the Pis. -/
theorem go_nil_bind (i k : Nat) (body : Handle) (pre : List Handle) :
    (closeTelescopeGoF2 i k [] body >>= piAll pre : AM σ Handle) =
      (abstractRangeFastF2 coreWalkFuel body i k 0 >>= fun b' => piAll pre b') := rfl

/-- **One round of the loop `ib_close_tele__dom`**: the domain's abstraction, then the rest with one domain more
among the abstracted ones. -/
theorem go_cons_bind (i k : Nat) (d : Handle) (bs : List Handle) (body : Handle) (pre : List Handle) :
    (closeTelescopeGoF2 i k (d :: bs) body >>= piAll pre : AM σ Handle) =
      (abstractRangeFastF2 coreWalkFuel d i k 0 >>= fun d' =>
        closeTelescopeGoF2 i (k + 1) bs body >>= piAll (pre ++ [d'])) := by
  rw [go_cons, bind_assoc]
  congr 1
  funext d'
  rw [bind_assoc]
  congr 1
  funext x
  rw [piAll_snoc]

/-- **The equation at the loop's entry**: `closeTelescope` is the walk followed by no Pi yet. -/
theorem close_eq (ds : List Handle) (i : Nat) (body : Handle) :
    (closeTelescopeF2 ds i body : AM σ Handle) = (closeTelescopeGoF2 i 0 ds body >>= piAll []) := by
  show closeTelescopeGoF2 i 0 ds body = _
  rw [show (piAll [] : Handle → AM σ Handle) = pure from funext fun b => piAll_nil b, bind_pure]

/-- **One round of the loop `ib_close_tele__pis`**: the Pi of domain `j` over the current inner term, then the
Pis of the domains before it. -/
theorem piAll_take_succ (ds' : List Handle) (j : Nat) (hj : j < ds'.length) (b : Handle) :
    (piAll (ds'.take (j + 1)) b : AM σ Handle) =
      (internForallEEF2 ds'[j] b >>= fun x => piAll (ds'.take j) x) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, piAll_snoc]

end ConLecheX86.F2.Prove.F11.Leaf.CloseTele
