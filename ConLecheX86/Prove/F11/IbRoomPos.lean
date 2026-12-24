import ConLecheX86.Prove.F11.View

open Kraken.X64

namespace ConLecheX86.Prove.F11

/-- The room's invariant with a base that is not the null address, and the room's size (at most `2 ^ 30` bytes:
`C_IB` at the full map, `C_IB_SM` at the small one). -/
structure IbRoomOK0 (base top lim : BitVec 64) : Prop extends IbRoomOK base top lim where
  pos : 0 < base.toNat
  size : lim.toNat - base.toNat ≤ 2 ^ 30

/-- From the four facts of `IbRoomOK`, the positive base and the size. -/
theorem IbRoomOK0.of_ok {base top lim : BitVec 64} (h : IbRoomOK base top lim) (hp : 0 < base.toNat)
    (hs : lim.toNat - base.toNat ≤ 2 ^ 30) : IbRoomOK0 base top lim :=
  { h with pos := hp, size := hs }

end ConLecheX86.Prove.F11
