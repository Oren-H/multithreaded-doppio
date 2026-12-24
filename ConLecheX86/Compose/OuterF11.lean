import ConLecheX86.Compose.OuterFront
import ConLecheX86.Prove.F11.View

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole (St Outer CW)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK)
open ConLecheX86.Compose.OuterAll (theOuter)

namespace ConLecheX86.Compose.OuterF11

/-- The ghost of F11's part: the W_IB room's base, top and limit words. -/
structure IbG where
  rb : BitVec 64
  rt : BitVec 64
  rl : BitVec 64

/-- The pure facts of the part: what `ArmBridge.split` asks of the room (the top within the room, the base not
address 0, the base aligned and within the limit, the room's size 2^30). -/
def IbPure (o : IbG) : Prop :=
  IbRoomOK o.rb o.rt o.rl ∧ 0 < o.rb.toNat ∧ IbRoomOK o.rb o.rb o.rl ∧ o.rl.toNat - o.rb.toNat = 2 ^ 30

/-- The room's place: entry_layout's `S_IB_BASE := W' + W_IB` (`W' = S`). -/
def IbAt (S : BitVec 64) (o : IbG) : Prop :=
  o.rb = S + BitVec.ofNat 64 ConLecheX86.Model.Layout.W_IB

variable [XHost]

/-- The memory of the part: the three words and the free bytes (`IbRoom`), the used bytes `[rb, rt)`. -/
def IbMem (S : BitVec 64) (o : IbG) : SepProp :=
  IbRoom S o.rb o.rt o.rl ∗ memRegion o.rb (o.rt.toNat - o.rb.toNat)

end ConLecheX86.Compose.OuterF11
