import ConLecheX86.Prove.F1.PsLinesFast

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines
variable {V : Tables} {W : RestView} [XHost]

theorem win_join {Z : List UInt8} {o : Nat} (c : List UInt8) (n : Nat) (hn : n ≤ c.length)
    (h1 : Win Z o (c.take n)) (h2 : Win Z (o + n) (c.drop n)) : Win Z o c := by
  have e := win_app h1 (by rw [List.length_take, Nat.min_eq_left hn]; exact h2)
  rwa [List.take_append_drop] at e

omit [XHost] in
theorem win_head {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : (bytesU (L.drop o)).take c.length = c) :
    Win (bytesU L) o c := by
  unfold Win; rw [← bytesU_drop]; exact h

theorem win_app' {Z : List UInt8} {o o' : Nat} {c d : List UInt8} (h1 : Win Z o c) (h2 : Win Z o' d)
    (ho : o' = o + c.length) : Win Z o (c ++ d) := win_app h1 (ho ▸ h2)

/-- `win_cmp` with the offset of the load in any arithmetic form. -/
theorem win_cmp' {L : List (BitVec 8)} {o o' n : Nat} {w : Width} {c : List UInt8} {v : w.type}
    (hl : o + n ≤ L.length) (ho : o' = o) (hn : n = w.bytes) (hc : c.length = n)
    (h : wordOfBytes w ((L.drop o').take n) = v) (hv : wordOfBytes w (c.map UInt8.toBitVec) = v) :
    Win (bytesU L) o c := win_cmp hl hn hc (ho ▸ h) hv

omit [XHost] in
theorem ofNat_add3 (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end ConLecheX86.Prove.F1.PsLines
