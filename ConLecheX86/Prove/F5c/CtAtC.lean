import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.Prove.Kept.CtGet
import ConLecheX86.Prove.Kept.CtPut
import ConLecheX86.Prove.Env.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc FuelCell envFindC)
open ConLecheX86.Prove.Kept (ctyRead cvalRead halfGetC)
open ConLecheX86.Prove.Kept.Fresh (FArgs NameOK)

namespace ConLecheX86.Prove.F5c.CtAt

variable [XHost]

/-- The value of a definition's record (`kind 2`), else none (`cl_exhausted`). -/
def defnVal : CInfoH → Option Handle
  | .defnInfo _ v _ => some v
  | _ => none

end ConLecheX86.Prove.F5c.CtAt
