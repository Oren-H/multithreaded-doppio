import ConLecheX86.F2.Compose.HostT2
import ConLecheX86.F2.Walk.Parse
import ConLecheX86.F2.Walk.Fold
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Compose.HostT2Text

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK padOf)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)

namespace ConLecheX86.F2.Compose.SupplyM

def TiM (a : CallArgs) : SepProp :=
  ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)

end ConLecheX86.F2.Compose.SupplyM
