import ConLecheX86.Prove.Store.Acc

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

variable [X86WP.XHost]

theorem StoreAcc.of_grow {B S : BitVec 64} {img img' : StoreImg} (h : StoreAcc B S img) (hg : Grow img img') :
    StoreAcc B S img' :=
  h.of_geom hg.len hg.tabs

end ConLecheX86.Prove.Store
