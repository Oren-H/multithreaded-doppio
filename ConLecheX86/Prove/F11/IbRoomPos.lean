import ConLecheX86.Prove.F11.View

open Kraken.X64

namespace ConLecheX86.Prove.F11

/-- The room's invariant with a base that is not the null address, and the room's size (at most `2 ^ 30` bytes:
`C_IB` at the full map, `C_IB_SM` at the small one). -/
structure IbRoomOK0 (base top lim : BitVec 64) : Prop extends IbRoomOK base top lim where
  pos : 0 < base.toNat
  size : lim.toNat - base.toNat ≤ 2 ^ 30

theorem IbRoomOK0.retop {base top top' lim : BitVec 64} (h : IbRoomOK0 base top lim)
    (h' : IbRoomOK base top' lim) : IbRoomOK0 base top' lim :=
  { h' with pos := h.pos, size := h.size }

/-- From the four facts of `IbRoomOK`, the positive base and the size. -/
theorem IbRoomOK0.of_ok {base top lim : BitVec 64} (h : IbRoomOK base top lim) (hp : 0 < base.toNat)
    (hs : lim.toNat - base.toNat ≤ 2 ^ 30) : IbRoomOK0 base top lim :=
  { h with pos := hp, size := hs }

/-- The size from the words `entry_layout` writes: `lim = base + c` as 64-bit words, `c` the map's room size
(`C_IB` or `C_IB_SM`, both `≤ 2 ^ 30`; both words are `W'` plus a constant, `M.ib + M.cIb` and `M.ib`), and the
room's order `base ≤ top ≤ lim` rules out a wrap. -/
theorem IbRoomOK.size_of_lim {base top lim : BitVec 64} {c : Nat} (h : IbRoomOK base top lim) (hc : c ≤ 2 ^ 30)
    (hl : lim = base + BitVec.ofNat 64 c) : lim.toNat - base.toNat ≤ 2 ^ 30 := by
  have h1 := h.le1
  have h2 := h.le2
  subst hl
  bv_omega

end ConLecheX86.Prove.F11
