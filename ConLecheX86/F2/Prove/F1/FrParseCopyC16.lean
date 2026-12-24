import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Prove.F1.FrLinesC16
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16

namespace ConLecheX86.F2.Prove.F1.FrParseC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.FrParseC16
variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
theorem wob8_fc (b : BitVec 8) : wordOfBytes .W8 [b] = b :=
  BitVec.eq_of_toNat_eq (wob8_toNat b)

omit [XHost] in
theorem bytesW8_fc (b : BitVec 8) : bytesW .W8 b = [b] := by
  rw [bytesW_W8]; congr 1; apply BitVec.eq_of_toNat_eq; simp

omit [XHost] in
/-- One more byte of the stream's tail in TAIL. -/
theorem take_rw_fc {T C : List (BitVec 8)} {i : Nat} (hi : i < C.length) (hT : i < T.length)
    (h : T.take i = C.take i) {b : BitVec 8} (hb : C[i] = b) :
    (replaceWindow T i 1 [b]).take (i + 1) = C.take (i + 1) := by
  have e1 : C.take (i + 1) = C.take i ++ [b] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, hb]; rfl
  have hl : (T.take i).length = i := by simp only [List.length_take]; omega
  rw [e1, ← h]
  simp only [replaceWindow, List.append_assoc]
  rw [List.take_append, hl, List.take_take, show min (i + 1) i = i by omega, show i + 1 - i = 1 by omega]
  simp

end ConLecheX86.F2.Prove.F1.FrParseC16
