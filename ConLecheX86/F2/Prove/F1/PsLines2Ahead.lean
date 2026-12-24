import ConLecheX86.F2.Prove.F1.PsLines2Keep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2

/-- The image with the word `m` at the place `n` of the expressions' masks. -/
def ConLecheX86.F2.Prove.F1.PsView.PImg.ahead {V : Tables2} {W : RestView} (q : PImg V W) (n : Nat) (m : BitVec 32) : PImg V W :=
  { q with ids := { q.ids with exm := q.ids.exm.set n m } }

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView}

/-- The word that stands there changes nothing. -/
theorem ahead_self (q : PImg V W) (n : Nat) : q.ahead n (q.ids.exm.getD n 0#32) = q := by
  unfold PImg.ahead
  rw [ConLecheX86.F2.Prove.F1.Masks.set_getD_self]

/-- One word behind the other. -/
theorem ahead_ahead (q : PImg V W) (n : Nat) (m m' : BitVec 32) : (q.ahead n m).ahead n m' = q.ahead n m' := by
  unfold PImg.ahead
  rw [List.set_set]

theorem ahead_exm (q : PImg V W) (n : Nat) (m : BitVec 32) : (q.ahead n m).ids.exm = q.ids.exm.set n m := rfl

variable [XHost]

/-- The parse state's law with a mask at the number that is due. -/
theorem POK.ahead {p : PState} {q : PImg V W} (h : POK V W p q) (m : BitVec 32) : POK V W p (q.ahead p.exprs.size m) :=
  ⟨⟨h.1.st, h.1.nm, h.1.lv, h.1.ex, ⟨h.1.room.nm, h.1.room.lv, h.1.room.ex, h.1.room.le, h.1.room.two⟩, h.1.nmDec, h.1.lvDec, h.1.exDec, h.1.masks.ahead (h.1.ex.zero _ (Nat.le_of_eq h.1.ex.size)) m⟩, h.2⟩

/-- **The state inside a line with a mask at the number that is due.** -/
theorem LoopCore.ahead {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopCore LG room dc x t k p q g s) (m : BitVec 32) : LoopCore LG room dc x t k p (q.ahead p.exprs.size m) g s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, POK.ahead h10 m, h11, h12, h13, ⟨h14.nm, h14.lv, h14.ex, h14.tab, h14.room⟩, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num.mono fun _ _ _ _ hg => hg, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩

end ConLecheX86.F2.Prove.F1.PsLines2
