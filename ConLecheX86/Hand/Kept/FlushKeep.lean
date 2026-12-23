import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.FlushCone.Cap16.DecodeCongr

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.Kept.MemoTable

structure FlushKeep (st st2 : Store) (P Z : Nat) : Prop where
  agree : ConLecheX86.Model.Cap16.NodesAgree st st2 P
  top : P ≤ st2.top
  tiled : st2.TiledS2 st2.top
  le : P ≤ Z

end ConLecheX86.F2.Prove.Kept.MemoTable
