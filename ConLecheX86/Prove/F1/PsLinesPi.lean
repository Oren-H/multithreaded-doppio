import ConLecheX86.Prove.F1.PsLinesNext

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines
variable {V : Tables} {W : RestView} [XHost]

/-! ## Windows of the line at the cursor -/

/-! ## Loads at the cursor -/

omit [XHost] in
theorem adr {b r : BitVec 64} {n : Nat} (h : r = b + BitVec.ofNat 64 n) (o : Nat) :
    r + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (n + o) := by
  rw [h, BitVec.ofNat_add, BitVec.add_assoc]

end ConLecheX86.Prove.F1.PsLines
