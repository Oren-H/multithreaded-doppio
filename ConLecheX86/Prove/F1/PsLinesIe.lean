import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.Prove.F1.PsLinesPi

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines
variable {V : Tables} {W : RestView} [XHost]

/-- A window `c` at `o` and a window `d` at `o + i` (`i` at most the length of `c`, so the two may overlap) make
the window `c.take i ++ d` at `o`. -/
theorem win_ovl_ie {Z : List UInt8} {o o' i : Nat} {c d e : List UInt8} (h1 : Win Z o c) (h2 : Win Z o' d)
    (hi : i ≤ c.length) (ho : o' = o + i) (he : c.take i ++ d = e) : Win Z o e := by
  have h1' : Win Z o (c.take i) := by
    unfold Win at *
    rw [List.length_take, Nat.min_eq_left hi]
    conv => rhs; rw [← h1]
    rw [List.take_take, Nat.min_eq_left hi]
  rw [← he]
  exact win_app h1' (by rw [List.length_take, Nat.min_eq_left hi, ← ho]; exact h2)

omit [XHost] in
theorem lamPre_length_ie (sI : List UInt8) (bi : BinderInfoRec) :
    (lamPre sI bi).length = sI.length + (biText bi).length + 29 := by
  simp only [lamPre, List.length_append, List.length_singleton]
  rw [show kLam0.length = 6 from rfl, show kLam1.length = 22 from rfl]
  omega

/-- A load at `m` bytes into the lend part `L.drop o0`, equal to the word of the bytes `c`: the window there. -/
theorem win_cmp_ie {L : List (BitVec 8)} {o0 m n : Nat} {w : Width} {c : List UInt8} {v : w.type}
    (hl : o0 + m + n ≤ L.length) (hn : n = w.bytes) (hc : c.length = n)
    (h : wordOfBytes w ((List.drop m (List.drop o0 L)).take n) = v) (hv : wordOfBytes w (c.map UInt8.toBitVec) = v) :
    Win (bytesU L) (o0 + m) c := by
  rw [List.drop_drop] at h
  exact win_cmp' hl (by omega) hn hc h hv

end ConLecheX86.Prove.F1.PsLines
