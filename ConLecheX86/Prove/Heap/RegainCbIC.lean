import ConLecheX86.Prove.Heap.RegainRoom
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

namespace ConLecheX86.Prove.Heap

/-- **The discharge of `hout` for `cbIC`'s out.** With the out applied at the call's room top `rt` and the room
`[rt, rl)` of the side condition, every read-only cell the out can hold lies inside that room: the two
`RoomBytes` conjuncts by `ROInside.roomBytes` and the region inclusions `[rt, r1) ⊆ [rt, rl)` and
`[r2, rt') ⊆ [rt, rl)`, the tables by their `NoRO`. -/
theorem roInside_cbIC_out {QV : TablesView}
    (hV : ∀ pa p rax Q r1 r2, SepProp.NoRO (QV pa p rax Q r1 r2))
    (pa : BitVec 64) (p : BlockShape) (rax : BitVec 64) (Q : List ProjTableH)
    {rt rt' rl : BitVec 64} (hrt : rt.toNat ≤ rt'.toNat) (hrl : rt'.toNat ≤ rl.toNat) :
    ROInside rt (rl.toNat - rt.toNat)
      (∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64,
        ⌜rt.toNat ≤ r1.toNat ∧ r1.toNat ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat⌝ ∗
          (RoomBytes rt (r1.toNat - rt.toNat) ∗ QV pa p rax Q r1 r2 ∗
            RoomBytes r2 (rt'.toNat - r2.toNat))) :=
  roInside_roomQV (fun r1 r2 => hV pa p rax Q r1 r2) hrt hrl

end ConLecheX86.Prove.Heap
