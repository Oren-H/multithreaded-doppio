import ConLecheX86.F2.Prove.Walk.CtxGnRunC
import ConLecheX86.Hand.Kept.DoorEach

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (doorT doorR doorCells doorCellsE door_open door_shut meets_of_each)

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

variable {V : Tables2}

def GnArgs.word (x : GnArgs (doorR V)) (e : BitVec 32) : GnArgs (doorT V e) :=
  { st := x.st, img := x.img, vi := x.vi, d := x.d, vs := x.vs, ws := x.ws, wbase := x.wbase, gen := x.gen, lim := x.lim, b := x.b, bi := x.bi, low := x.low, cw := x.cw,
    opened := x.opened, lows := x.lows, pw := x.pw, c48 := x.c48 }

variable [XHost]

def gnRunAt (V : Tables2) (m dd : Nat) (e : BitVec 32) : Contract (GnArgs (doorR V)) where
  pre x t := (gnRunC (doorT V e) m dd).pre (x.word e) t
  args x t := (gnRunC (doorT V e) m dd).args (x.word e) t
  post x t s := (gnRunC (doorT V e) m dd).post (x.word e) t s
  res x t s := (gnRunC (doorT V e) m dd).res (x.word e) t s
  ends x t a s := (gnRunC (doorT V e) m dd).ends (x.word e) t a s
  acc x t := (gnRunC (doorT V e) m dd).acc (x.word e) t

theorem gnRunC_each {m dd : Nat} {entry : Int64} (h : ∀ e, (gnRunC (doorT V e) m dd).Meets dd entry) : (gnRunC (doorR V) m dd).Meets dd entry := by
  refine meets_of_each (D := gnRunAt V m dd)
    (fun e x R ra t hcall hargs hacc hstk => h e (x.word e) R ra t hcall hargs hacc hstk) ?_ ?_ (fun _ _ _ h => h) ?_ (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
  · intro x t _ _
    show StoreCells2 _ _ x.img ∗ (doorCells _ ∗ V.cells _ x.vi) ∗ _ ⊢ ∃∗ e, StoreCells2 _ _ x.img ∗ (doorCellsE _ e ∗ V.cells _ x.vi) ∗ _
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (door_open _)))) ?_
    simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _
  · rintro x t e ⟨⟨a1, a2, a3, a4, ⟨a5, hn⟩, a7⟩, hsi, hg⟩
    exact ⟨⟨a1, a2, a3, a4, ⟨a5, ⟨hn.bok, hn.ext, hn.grow, hn.dec, hn.low, hn.len, hn.rd, hn.places, hn.deep, hn.ctab, hn.cpl, hn.opn, hn.plc, hn.pacc, hn.wacc⟩⟩, a7⟩, hsi, hg⟩
  · intro x t s e
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun gen' => sepExists_elim fun ws' => sepExists_elim fun pw' => sepExists_elim fun c' => ?_
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right (α := (doorR V).Img) vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right pw'
      (Entails.sepExists_right c' (sepConj_mono_right ?_)))))))
    show StoreCells2 _ _ img' ∗ (doorCellsE _ e ∗ V.cells _ vi') ∗ _ ⊢ StoreCells2 _ _ img' ∗ (doorCells _ ∗ V.cells _ vi') ∗ _
    exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (door_shut _ _)))

end ConLecheX86.F2.Prove.Walk
