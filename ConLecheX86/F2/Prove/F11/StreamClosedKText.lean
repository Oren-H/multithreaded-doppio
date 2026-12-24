import ConLecheX86.F2.Prove.F11.StreamClosedK
import ConLecheX86.F2.Prove.F11.StreamClosedText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords LimitCell FuelCell TowerCell LiveE)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)

namespace ConLecheX86.F2.Prove.F11.StreamClosedK

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
variable [XHost]

theorem ib_stream_closed_meetsK {T : TierI} {L2 : Lim2} {K : KeptKRel L2 T.V} (L : KeptLbv L2 T.V K) {nd : Nat} (hnd : 32 ≤ nd)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_closed k)
    (hhlb : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    (closedK T nd).Meets 0 (Kraken.Labels.label! "ib_stream_closed") :=
  closedK_of L hnd (StreamClosed.ib_stream_closed_meets hk hhlb)

end ConLecheX86.F2.Prove.F11.StreamClosedK
