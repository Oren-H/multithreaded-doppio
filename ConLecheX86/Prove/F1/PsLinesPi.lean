import ConLecheX86.Prove.F1.PsLinesNext

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines
variable {V : Tables} {W : RestView} [XHost]

/-! ## Windows of the line at the cursor -/

omit [XHost] in
/-- Two adjacent windows make one. -/
theorem win_snoc {E a b : List UInt8} {o m n : Nat} (ha : (E.drop o).take m = a)
    (hb : (E.drop (o + m)).take n = b) : (E.drop o).take (m + n) = a ++ b := by
  rw [List.take_add, ha, List.drop_drop, hb]

omit [XHost] in
/-- The tail of a window is a window. -/
theorem win_tail {E c : List UInt8} {o m d : Nat} (h : (E.drop o).take m = c) :
    (E.drop (o + d)).take (m - d) = c.drop d := by
  rw [← h, List.drop_take, List.drop_drop]

omit [XHost] in
/-- What `pbody` needs, from the head `{"forallE":{"binderInfo":"` and the window of the binder info with its
quote. -/
theorem piPre_take {E : List UInt8} {bi : BinderInfoRec} {c : List UInt8} {n : Nat}
    (h0 : E.take 26 = kPi0) (h1 : (E.drop 26).take n = c) (hc : biText bi ++ [0x22] = c) (hn : c.length = n) :
    E.take (piPre bi).length = piPre bi := by
  have h0' : (E.drop 0).take 26 = kPi0 := by rw [List.drop_zero]; exact h0
  have h := win_snoc h0' h1
  rw [List.drop_zero] at h
  have e : (piPre bi).length = 26 + n := by
    rw [← hn, ← hc]; simp only [piPre, List.length_append, kPi0, List.length_cons, List.length_nil]; omega
  rw [e, h, ← hc]
  simp only [piPre, List.append_assoc]

/-! ## Loads at the cursor -/

omit [XHost] in
theorem adr {b r : BitVec 64} {n : Nat} (h : r = b + BitVec.ofNat 64 n) (o : Nat) :
    r + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (n + o) := by
  rw [h, BitVec.ofNat_add, BitVec.add_assoc]

end ConLecheX86.Prove.F1.PsLines
