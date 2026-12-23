import ConLecheX86.Prove.F11.Blk.ReadBlockModel
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC)

namespace ConLecheX86.Prove.F11.Blk.RbCut

section Region
variable [XHost] (T : TierI) (nd : Nat)

attribute [local xnorm] List.getD_cons_succ List.getD_cons_zero List.set_cons_succ List.set_cons_zero
  List.length_cons List.length_nil

end Region

end ConLecheX86.Prove.F11.Blk.RbCut
