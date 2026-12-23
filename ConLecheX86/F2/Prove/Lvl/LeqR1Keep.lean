import ConLecheX86.Prove.Lvl.LeqR1Keep
import ConLecheX86.F2.Prove.Lvl.LeqModel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.Lvl.LvlC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL LArg)
open ConLecheX86.F2.Prove.Lvl.LvlC (LPost)
open ConLecheX86.F2.Prove.Lvl.LeqModel (rc)

namespace ConLecheX86.F2.Prove.Lvl.LeqR1

theorem LArg.post [XHost] {V : Tables2} {S : BitVec 64} {σ σ' : RState} {img img' : StoreImg2} {vi' : V.Img}
    (hp : LPost V S σ σ' img img' vi') {r : BitVec 64} (h : LArg σ r) : LArg σ' r :=
  ConLecheX86.Prove.Lvl.LeqR1.LArg.ext hp.ext h

end ConLecheX86.F2.Prove.Lvl.LeqR1
