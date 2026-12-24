import ConLecheX86.F2.Prove.F5c.CinstAt
import ConLecheX86.F2.Prove.F5c.CvalCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs NameOK)
open ConLecheX86.Hand.Lx (LxCells LxOK LXArgs LxPairs lxWordsN oOvlN)
open ConLecheX86.Hand.Lx.CtAtX ConLecheX86.Hand.Lx.IlpXOwn

namespace ConLecheX86.F2.Prove.F5c.CtAt

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c
variable [XHost]

/-- **`const_inst_at` meets `cinstAtCX V`**: placed anywhere in the text, given the callees' contracts (`CtCalleesX`). -/
theorem const_inst_at_meets {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.const_val_at k)
    (cal : CtCalleesX V) : (Cinst.cinstAtCX V).Meets 0 (Kraken.Labels.label! "const_inst_at") :=
  Cinst.cinst_meets_code (ConLecheX86.F2.Prove.F5c.CvalCode.cinst_infix hk) cal.find cal.ilp Facts.ilp_res

end ConLecheX86.F2.Prove.F5c.CtAt
