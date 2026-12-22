import ConLecheX86.Prove.F1.PsLinesPi
import ConLecheX86.F2.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
variable {V : Tables2} {W : RestView} [XHost]

/-! ## Windows of the line at the cursor -/

omit [XHost] in
/-- A window of the line at the cursor is a window of the lend. -/
theorem win_D (x : LsArgs V W) (j o w : Nat) :
    ((D x j).drop o).take w = bytesU ((x.L.drop (off x.ls j + o)).take w) := by
  simp only [D, bytesU_take, bytesU_drop, List.drop_drop]

omit [XHost] in
/-- A load at `o` bytes after the cursor equal to the word of the bytes `c`: the window there is `c`. -/
theorem win_of {x : LsArgs V W} {j o : Nat} {w : Width} {c : List UInt8} (hLA : LinesAt x.ls x.L)
    (hj : j < x.ls.length) (ho : o + w.bytes ≤ 64) (hc : c.length = w.bytes)
    (h : wordOfBytes w ((x.L.drop (off x.ls j + o)).take w.bytes) = wordOfBytes w (c.map UInt8.toBitVec)) :
    ((D x j).drop o).take w.bytes = c := by
  rw [win_D]
  have := in_bytes hLA hj (Nat.zero_le _) ho
  exact wob_eq (by simp only [List.length_take, List.length_drop]; omega) hc h

omit [XHost] in
/-- The head `{"forallE":{"binderInfo":"` (26 bytes): the first 8 bytes from the loop head, the rest from the three
loads at 6 (its last 2 bytes), 10 and 18. -/
theorem pi_head {x : LsArgs V W} {j : Nat} (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length)
    (hD8 : (D x j).take 8 = piHead)
    (h6 : wordOfBytes .W32 ((x.L.drop (off x.ls j + 6)).take 4) = 574975084#32)
    (h10 : wordOfBytes .W64 ((x.L.drop (off x.ls j + 10)).take 8) = 7306085894398835514#64)
    (h18 : wordOfBytes .W64 ((x.L.drop (off x.ls j + 18)).take 8) = 2466321607793985906#64) :
    (D x j).take 26 = kPi0 := by
  have w6 : ((D x j).drop 6).take 4 = [0x6C, 0x6C, 0x45, 0x22] :=
    win_of (w := .W32) hLA hj (by decide) rfl (h6.trans (by decide))
  have w8 : ((D x j).drop (6 + 2)).take (4 - 2) = [0x45, 0x22] := win_tail (d := 2) w6
  have w10 : ((D x j).drop 10).take 8 = [0x3A, 0x7B, 0x22, 0x62, 0x69, 0x6E, 0x64, 0x65] :=
    win_of (w := .W64) hLA hj (by decide) rfl (h10.trans (by decide))
  have w18 : ((D x j).drop 18).take 8 = [0x72, 0x49, 0x6E, 0x66, 0x6F, 0x22, 0x3A, 0x22] :=
    win_of (w := .W64) hLA hj (by decide) rfl (h18.trans (by decide))
  have h0 : ((D x j).drop 0).take 8 = piHead := by rw [List.drop_zero]; exact hD8
  have h := win_snoc (win_snoc (win_snoc h0 w8) w10) w18
  rw [List.drop_zero] at h
  exact h.trans (by decide)

/-! ## Loads at the cursor -/

/-- A load of width `w` at `o` bytes after the cursor of line `j` (`o + w` at most 64). -/
theorem rd_cur {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r : BitVec 64} {j : Nat} (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) (o : Nat) (w : Width)
    (ho : o + w.bytes ≤ 64) {addr : BitVec 64} (haddr : addr = x.base + BitVec.ofNat 64 (off x.ls j + o)) :
    X86WP.MemRd (LoopMem dc x R ra t q r).Satisfies addr w (wordOfBytes w ((x.L.drop (off x.ls j + o)).take w.bytes)) :=
  rd_at (off x.ls j + o) w (by simp only [LoopMem]; xent)
    (by have := in_bytes hLA hj (Nat.zero_le _) ho; omega) haddr

theorem rdok_cur {x : LsArgs V W} {j : Nat} (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length)
    (hrL : RdOK x.base x.L.length) (o n : Nat) (ho : o + n ≤ 64) {addr : BitVec 64}
    (haddr : addr = x.base + BitVec.ofNat 64 (off x.ls j + o)) : X86WP.RdOK addr n :=
  X86WP.RdOK.within hrL (by
    have := in_bytes hLA hj (Nat.zero_le _) ho
    rw [haddr, off_toNat (by have := hLA.2.2.2; omega)]; omega)

end ConLecheX86.F2.Prove.F1.PsLines
