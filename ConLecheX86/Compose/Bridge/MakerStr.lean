import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.StoreTables
import X86WP.Heap.LendContract
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
open ConLecheX86.Compose.Bridge.MakerKnot (storeStep_of_intern ext_of_intern)
open ConLecheX86.Compose.Bridge.MakerK (runW_of)
open ConLecheX86.Prove.F11 (TierI mkNStrK resName internStrK resStr strBytes)

namespace ConLecheX86.Compose.Bridge.MakerStr

variable [XHost]

/-! ## `st_intern_str`: the knot form owns the bytes, the native contract lends them read-only -/

omit [XHost] in
/-- Owned bytes lend themselves read-only, at any length: over `2 ^ 64` bytes no heap holds them
(`pointsToBytes_length`), so the length side condition of `Lends.pointsToBytes` is always available. -/
theorem lends_bytes (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ₛ bs) (a ↦ᵣ bs) :=
  fun _ hh => Lends.pointsToBytes a bs (pointsToBytes_length hh) _ hh

end ConLecheX86.Compose.Bridge.MakerStr
