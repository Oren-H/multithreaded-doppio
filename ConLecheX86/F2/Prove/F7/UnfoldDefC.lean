import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.Hand.Prove.F7.CvHit
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.UnfoldCode2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Tables2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.UnfoldDef
open_if_ns ConLecheX86.Prove.F7.UnfoldDef
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.UnfoldDef

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## `mk_app_n` in the knot form -/

variable [XHost]

/-- **`mk_app_n(rdi f, rsi buf, rdx 0, rcx n)`** in the knot form: `rax` = M3a's `Red.mkAppN f args` (con-leche
`Expr.mkAppN`: the applications interned left to right). -/
def mkAppNK (V : KView) (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.UnfoldDef.AppNA) :=
  rmC V { regs := ConLecheX86.Prove.F7.UnfoldDef.AppNA.regs, res := resH, xcells := ConLecheX86.Prove.F7.UnfoldDef.AppNA.xcells, xacc := ConLecheX86.Prove.F7.UnfoldDef.AppNA.xacc, need := nd }
    (fun x _ _ => Red.mkAppNF2 x.f x.args) fuelTop

variable (W : KView)

end ConLecheX86.F2.Prove.F7.UnfoldDef
