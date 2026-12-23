import ConLecheX86.Prove.F9.FlushIface

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.Decl (Iface)
open ConLecheX86.Prove.F9.Flush (FlushI)

namespace ConLecheX86.F2.Prove.F9.FlushR

/-- The six words: limit and count of the reduction results, of `whnfCore`'s results, of the types. -/
structure MemoW where
  rlim : BitVec 64
  rcnt : BitVec 64
  wlim : BitVec 64
  wcnt : BitVec 64
  tlim : BitVec 64
  tcnt : BitVec 64

/-- The cells of the six words at the state block `S`. -/
def MemoCells (S : BitVec 64) (w : MemoW) : SepProp :=
  ((S + 584#64) ↦₆₄ w.rlim) ∗ ((S + 576#64) ↦₆₄ w.rcnt) ∗ ((S + 1528#64) ↦₆₄ w.wlim) ∗
    ((S + 1520#64) ↦₆₄ w.wcnt) ∗ ((S + 1568#64) ↦₆₄ w.tlim) ∗ ((S + 1560#64) ↦₆₄ w.tcnt)

/-- **The view without the boundary words holds the six words**: their values at a laid-out state, and the rest of
the view. -/
structure MemoSplit [X86WP.XHost] {I : Iface} (L : FlushI I) where
  memo : BitVec 64 → BitVec 64 → I.P.St → I.G → MemoW
  rest : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  vb_memo : ∀ S B s g, L.VB S B s g = (MemoCells S (memo S B s g) ∗ rest S B s g)

end ConLecheX86.F2.Prove.F9.FlushR
