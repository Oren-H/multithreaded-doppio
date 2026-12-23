import ConLecheX86.Prove.F1.PsLinesBytes
import ConLecheX86.Prove.F1.PaApp
import ConLecheX86.Prove.F1.PaLam
import ConLecheX86.Prove.F1.PaPi
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines

variable {V : Tables} {W : RestView}

/-! ## The code -/

/-! ## The cursor view -/

/-- What the `lam` path has read when it reaches `lbody`: `{"ie":I,"lam":{"binderInfo":"BI"`. -/
def lamPre (sI : List UInt8) (bi : BinderInfoRec) : List UInt8 := kLam0 ++ sI ++ kLam1 ++ biText bi ++ [0x22]

/-- What the `forallE` path has read when it reaches `pbody`: `{"forallE":{"binderInfo":"BI"`. -/
def piPre (bi : BinderInfoRec) : List UInt8 := kPi0 ++ biText bi ++ [0x22]

/-! ## The cut table -/

variable [XHost]

end ConLecheX86.Prove.F1.PsLines
