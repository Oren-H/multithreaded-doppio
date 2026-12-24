import ConLecheX86.F2.Prove.Walk.WkLaw

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

theorem put_says {q : Rest} {args : Array Handle} {n B : Nat} {st : Store} {c : NumSt} (hok : NumOK c) (hN1 : 1 ≤ c.num) (h1 : NInvQ q args n B st c.num c.wn)
    (h2 : WkInv q args n B st c.num c.wk) {i : Place} (hi : IsPlace i) {e d : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) {res : BitVec 32} (hs : Says q args n B st e d res) :
    NumOK (c.put i e d res) ∧ NInvQ q args n B st c.num (c.put i e d res).wn ∧ WkInv q args n B st c.num (c.put i e d res).wk := by
  cases i with
  | own j => exact ⟨⟨hok.num, hok.old, (length_nPut _ _ _ _).trans hok.len, hok.fresh.put hok.len hN1 hok.num hi he hd res, hok.wk⟩, h1.putAt hok.len hN1 hok.num hi he hd hs, h2⟩
  | far p =>
    have hp := WkPlace.slot hi hok.wk
    exact ⟨⟨hok.num, hok.old, hok.len, hok.fresh, WkOK.put hok.wk hN1 hok.num hp he hd res⟩, h1, h2.put hN1 hok.num hp he hd hs⟩

end ConLecheX86.F2.Prove.Walk.Wn
