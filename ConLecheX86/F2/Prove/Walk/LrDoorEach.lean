import ConLecheX86.F2.Prove.Walk.LrDoorC
import ConLecheX86.Hand.Kept.DoorEach

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (doorT doorR doorCells doorCellsE door_open door_shut meets_of_each)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

def LrArgs.word (x : LrArgs (doorR V) Λ) (e : BitVec 32) : LrArgs (doorT V e) Λ :=
  { st := x.st, img := x.img, vi := x.vi, As := x.As, vs := x.vs, top := x.top, k := x.k, E := x.E, ws := x.ws, wbase := x.wbase, gen := x.gen, lim := x.lim, mi := x.mi, q := x.q, b := x.b, r := x.r,
    pl := x.pl, mark := x.mark, li := x.li }

variable [XHost]

noncomputable def doorAt (V : Tables2) (Λ : LvSide) (dm dd : Nat) (e : BitVec 32) : Contract (LrArgs (doorR V) Λ) where
  pre x t := (lrDC (doorT V e) Λ e dm dd).pre (x.word e) t
  args x t := (lrDC (doorT V e) Λ e dm dd).args (x.word e) t
  post x t s := (lrDC (doorT V e) Λ e dm dd).post (x.word e) t s
  res x t s := (lrDC (doorT V e) Λ e dm dd).res (x.word e) t s
  ends x t a s := (lrDC (doorT V e) Λ e dm dd).ends (x.word e) t a s
  acc x t := (lrDC (doorT V e) Λ e dm dd).acc (x.word e) t

theorem lrDC_each {dm dd : Nat} {entry : Int64} (h : ∀ e, (lrDC (doorT V e) Λ e dm dd).Meets dd entry) : (lrDC (doorR V) Λ 0#32 dm dd).Meets dd entry := by
  refine meets_of_each (D := doorAt V Λ dm dd)
    (fun e x R ra t hcall hargs hacc hstk => h e (x.word e) R ra t hcall hargs hacc hstk) ?_ ?_ ?_ ?_ (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
  · intro x t _ _
    show (StoreCells2 _ _ x.img ∗ (doorCells _ ∗ V.cells _ x.vi) ∗ _) ∗ _ ⊢ ∃∗ e, (StoreCells2 _ _ x.img ∗ (doorCellsE _ e ∗ V.cells _ x.vi) ∗ _) ∗ _
    refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (door_open _))))) ?_
    simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _
  · rintro x t e ⟨⟨hP, h1⟩, h2⟩
    exact ⟨⟨⟨hP.ok, hP.vok, hP.args, hP.closed, hP.kn, hP.kok, hP.top, hP.wlen, hP.wbase, hP.memo, hP.stamps, hP.lok, hP.r12, hP.q, hP.fits⟩, h1⟩, h2⟩
  · intro x t e h
    exact h
  · intro x t s e
    refine sepConj_mono_left (sepExists_elim fun c => pure_elim fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => Entails.sepExists_right (⟨c.st, c.img, c.vi, c.ws, c.li⟩ : LSt (doorR V) Λ) ?_)
    refine entails_trans ?_ (SepProp.pure_intro ⟨⟨h1, h2, h3, ⟨h4.ok, h4.vok, h4.vacc, h4.grow, h4.wlen, h4.memo, h4.stamps, h4.ext, h4.args, h4.lok, h4.lacc⟩⟩, h5.imp id fun h => ⟨by decide, h.2⟩⟩)
    show StoreCells2 _ _ c.img ∗ (doorCellsE _ e ∗ V.cells _ c.vi) ∗ _ ⊢ StoreCells2 _ _ c.img ∗ (doorCells _ ∗ V.cells _ c.vi) ∗ _
    exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (door_shut _ _)))

end ConLecheX86.F2.Prove.Walk.Lr
