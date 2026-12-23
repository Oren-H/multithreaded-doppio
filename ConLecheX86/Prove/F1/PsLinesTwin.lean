import ConLecheX86.Prove.F1.PsLinesCuts
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Prove.F10.PartTwinC
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines

variable {V : Tables} {W : RestView} [XHost]

/-! ## The loop invariant at the twin -/

/-! ## The cut table at the twin -/

end ConLecheX86.Prove.F1.PsLines
