import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.PassRoomSpan

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

variable [XHost]

def PassRecR (FA : FlagsView) : PassViewB := fun R b block pp q r1 r2 =>
  ∃∗ p1 : BitVec 64, ∃∗ rd : BitVec 64, ∃∗ prm : BitVec 64, ∃∗ L : BitVec 64, ∃∗ ntbl : BitVec 64,
  ∃∗ kflat : BitVec 64, ∃∗ C : BitVec 64, ∃∗ Rn : RO, ∃∗ Rn32 : Dgen.RO32, ∃∗ as : List (BitVec 64),
  ∃∗ lv : Handle, ∃∗ E : ConLecheX86.Prove.Env.EnvImg,
    ⌜InSpan r1 r2 pp 56 ∧ ROAcc Rn ∧ Dgen.ROAcc32 Rn32 ∧
      ShapeRd (Rn ++ R) b p1 q.p ∧ FA (Rn ++ R) p1 q.p ∧ BlockFlagsCheck.RdMsIn (Rn ++ R) rd q.cls ∧
      PassGen (Rn ++ R) Rn32 b E p1 q lv block rd prm L ntbl as ∧
      kflat = (if nestKindsFlat q.kinds then 1#64 else 0#64)⌝ ∗
    (pp ↦₆₄* [p1, rd, prm, L, ntbl, kflat, C]) ∗ ROCells Rn ∗ Dgen.ROCells32 Rn32 ∗
    RoomBytes r1 (pp.toNat - r1.toNat) ∗ RoomBytes (pp + 56#64) (r2.toNat - (pp.toNat + 56))

end ConLecheX86.Prove.F11.Drv
