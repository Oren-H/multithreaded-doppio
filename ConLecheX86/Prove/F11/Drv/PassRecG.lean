import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.Prove.F11.Nest.EnvKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

variable [XHost]

theorem paramLvlsAt_ext' {st st' : Store} (hx : st.Ext st') {lps : List Handle} {lv : Handle}
    (h : G4T.ParamLvlsAt st lps lv) : G4T.ParamLvlsAt st' lps lv := by
  obtain ⟨us, hl, hq, hv⟩ := h
  exact ⟨us, hl, fun q hq' => hx.node? (hq q hq'), hx.node? hv⟩

/-- **The PASS record at `pp`, room-bytes form, its `E` kept into `Ex`** (see the module doc). -/
def PassRecG (FA : FlagsView) (Ex : ConLecheX86.Prove.Env.EnvImg) (st : Store) : PassViewB := fun R b block pp q r1 r2 =>
  ∃∗ p1 : BitVec 64, ∃∗ rd : BitVec 64, ∃∗ prm : BitVec 64, ∃∗ L : BitVec 64, ∃∗ ntbl : BitVec 64,
  ∃∗ kflat : BitVec 64, ∃∗ C : BitVec 64, ∃∗ Rn : RO, ∃∗ Rn32 : Dgen.RO32, ∃∗ as : List (BitVec 64),
  ∃∗ lv : Handle, ∃∗ E : ConLecheX86.Prove.Env.EnvImg,
    ⌜InSpan r1 r2 pp 56 ∧ ROAcc Rn ∧ Dgen.ROAcc32 Rn32 ∧
      ShapeRd (Rn ++ R) b p1 q.p ∧ FA (Rn ++ R) p1 q.p ∧ BlockFlagsCheck.RdMsIn (Rn ++ R) rd q.cls ∧
      PassGen (Rn ++ R) Rn32 b E p1 q lv block rd prm L ntbl as ∧
      kflat = (if nestKindsFlat q.kinds then 1#64 else 0#64) ∧ Nest.EnvPfxKeep E Ex ∧ G4T.ParamLvlsAt st q.p.lps lv⌝ ∗
    (pp ↦₆₄* [p1, rd, prm, L, ntbl, kflat, C]) ∗ ROCells Rn ∗ Dgen.ROCells32 Rn32 ∗
    RoomBytes r1 (pp.toNat - r1.toNat) ∗ RoomBytes (pp + 56#64) (r2.toNat - (pp.toNat + 56))

end ConLecheX86.Prove.F11.Drv
