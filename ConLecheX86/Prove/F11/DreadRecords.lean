-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M4b.ClassRead

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (ihWords u32s SlotFits slotCellsRO slotArrRO RdCellsRO
  lends_SlotCells lends_RdCells)

namespace ConLecheX86.Prove.F11.Dread

open ConLecheX86.Prove.F11

/-! ## The RS fields the pre-pass reads -/

/-- `RS_TYPE`, `RS_MI`, `RS_RP` of every recursor (bytes 4, 8, 12 of each 48-byte entry). -/
def RsRead (p : BlockShape) (rs : List (BitVec 64)) : Prop :=
  rs.length = 6 * p.recs.length ∧ ∀ j (hj : j < p.recs.length),
    (hi32 rs (6 * j)).toNat = (p.recs[j]).cvR.type ∧ (lo32 rs (6 * j + 1)).toNat = (p.recs[j]).mI ∧
      (hi32 rs (6 * j + 1)).toNat = (p.recs[j]).rP

/-! ## SLOT and the ih pairs (owned: what the writers hand out) -/

/-- The cells of one SLOT at `o`, as the stores write them. -/
def SlotCells (o : BitVec 64) (kind m a b : BitVec 32) (P : BitVec 64) : SepProp :=
  (o ↦₃₂ kind) ∗ ((o + 4#64) ↦₃₂ m) ∗ ((o + 8#64) ↦₃₂ a) ∗ ((o + 12#64) ↦₃₂ b) ∗ ((o + 16#64) ↦₆₄ P)

/-- The SLOT of the model's slot `sl`, its payload at `P`. -/
def slotCells (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) : SepProp :=
  match sl with
  | .motive k => SlotCells o 0#32 (BitVec.ofNat 32 k.ds.length) (BitVec.ofNat 32 k.ind) (BitVec.ofNat 32 k.lvls) P
  | .minor c cn ihs => SlotCells o 1#32 (BitVec.ofNat 32 ihs.length) (BitVec.ofNat 32 cn) (BitVec.ofNat 32 c) P

/-- The ih pairs at `P`. -/
def IhCells (P : BitVec 64) (ihs : List (Nat × Nat)) : SepProp := P ↦₃₂* ihWords ihs

/-- The payload of a slot: a motive's ds (u32 handles), a minor's ih pairs. -/
def payloadCells (sl : ClassSlot) (P : BitVec 64) : SepProp :=
  match sl with
  | .motive k => P ↦₃₂* u32s k.ds
  | .minor _ _ ihs => IhCells P ihs

/-- The bytes of a payload. -/
def payloadBytes (sl : ClassSlot) : Nat :=
  match sl with
  | .motive k => 4 * k.ds.length
  | .minor _ _ ihs => 8 * ihs.length

/-- **One chunk of the room** `[u, w)` that holds a slot's payload at `P`, the rest any bytes. -/
def chunk (sl : ClassSlot) (u w P : BitVec 64) : SepProp :=
  ⌜u.toNat ≤ P.toNat ∧ P.toNat + payloadBytes sl ≤ w.toNat ∧ SlotFits sl⌝ ∗
    (memRegion u (P.toNat - u.toNat) ∗ payloadCells sl P ∗
      memRegion (P + BitVec.ofNat 64 (payloadBytes sl)) (w.toNat - P.toNat - payloadBytes sl))

/-- The SLOT array at `A` (slot `j` at `A + 24 j`), the payload addresses `Ps`. -/
def slotArr : BitVec 64 → List ClassSlot → List (BitVec 64) → SepProp
  | A, sl :: sls, P :: Ps => slotCells A sl P ∗ slotArr (A + 24#64) sls Ps
  | _, _, _ => emp

def chunks : List ClassSlot → List (BitVec 64) → BitVec 64 → BitVec 64 → SepProp
  | sl :: sls, P :: Ps, u, w => ∃∗ m : BitVec 64, chunk sl u m P ∗ chunks sls Ps m w
  | _, _, u, w => ⌜u.toNat ≤ w.toNat⌝ ∗ memRegion u (w.toNat - u.toNat)

/-- The positions of the motive slots. -/
def motPosOf (sls : List ClassSlot) : List Nat :=
  (List.range sls.length).filter fun s =>
    match sls[s]? with
    | some (.motive _) => true
    | _ => false

/-- **What `ib_class_read_slots` leaves in `[A, w)`** for the slots `sls`: the SLOT array at `A` (24 bytes each),
the motive positions at `M = A + 24 n` (u32 each, then the rounding of `4 n` bytes up to 8), the payloads' chunks
from `M + round8 (4 n)` to `w`. -/
def SlotsReg (sls : List ClassSlot) (A M w : BitVec 64) : SepProp :=
  ∃∗ Ps : List (BitVec 64),
    ⌜Ps.length = sls.length ∧ M.toNat = A.toNat + 24 * sls.length ∧
      M.toNat + round8 (4 * sls.length) ≤ w.toNat ∧ sls.length < 2 ^ 32⌝ ∗
    (slotArr A sls Ps ∗ (M ↦₃₂* u32s (motPosOf sls)) ∗
      memRegion (M + BitVec.ofNat 64 (4 * (motPosOf sls).length))
        (round8 (4 * sls.length) - 4 * (motPosOf sls).length) ∗
      chunks sls Ps (M + BitVec.ofNat 64 (round8 (4 * sls.length))) w)

/-! ## RD (owned: its first 24 bytes, what `ib_class_read` writes) -/

/-- The cells `ib_class_read` writes at `o`: `RD_NSLOTS`, `RD_NCLS`, `RD_SLOTS`, `RD_RECCLS`. -/
def RdCells (o : BitVec 64) (nslots ncls : Nat) (SA RC : BitVec 64) : SepProp :=
  (o ↦₃₂ BitVec.ofNat 32 nslots) ∗ ((o + 4#64) ↦₃₂ BitVec.ofNat 32 ncls) ∗ ((o + 8#64) ↦₆₄ SA) ∗
    ((o + 16#64) ↦₆₄ RC)

end ConLecheX86.Prove.F11.Dread
