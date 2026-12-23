import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F1.DeclView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F1.Decl (LpsAt BlockAt)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11

/-- `SH_ELIM` (byte 16): the elimination level parameter's name handle. -/
def ShElim (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (lo32 hdr 2).toNat = p.elim

/-- `SH_LPS` (word 4): the address of the block's counted level-parameter list. -/
abbrev shLps (hdr : List (BitVec 64)) : BitVec 64 := hdr.getD 4 0#64

/-- `SH_BLOCK` (word 5): the address of the BLOCK header word the shape was read from. -/
abbrev shBlock (hdr : List (BitVec 64)) : BitVec 64 := hdr.getD 5 0#64

/-- RS (6 words per recursor, the stream's order): `RS_NAME` (byte 0 of entry `j`). -/
def RsName (p : BlockShape) (rs : List (BitVec 64)) : Prop :=
  rs.length = 6 * p.recs.length ∧ ∀ j (hj : j < p.recs.length), (lo32 rs (6 * j)).toNat = (p.recs[j]).cvR.name

/-! ## The read-only views -/

variable [XHost]

/-- **The SHAPE header**, read-only at `pa`, with the fields `ib_target_pins` reads. -/
def ShapeRO (pa : BitVec 64) (p : BlockShape) (hdr : List (BitVec 64)) : SepProp :=
  ⌜hdr.length = shWords ∧ ShK p hdr ∧ ShNC p hdr ∧ ShNR p hdr ∧ ShElim p hdr ∧ ShLarge p hdr ∧
    RdOK pa (8 * shWords)⌝ ∗ (pa ↦₆₄ᵣ* hdr)

/-- **The SHAPE's member array**, read-only at `A`: the members' names. -/
def MembRO (A : BitVec 64) (p : BlockShape) : SepProp :=
  ∃∗ mw : List (BitVec 64), ⌜MsNames p mw ∧ RdOK A (8 * mw.length)⌝ ∗ (A ↦₆₄ᵣ* mw)

/-- The recursors' LPS lists, read-only, one per RS entry (entry `j`'s at `RS_LPS`, word 3). -/
def rsLpsRO : List (BitVec 64) → List RecShape → SepProp
  | _ :: _ :: _ :: w3 :: _ :: _ :: rw, rc :: rcs => LpsRO w3 rc.cvR.lps ∗ rsLpsRO rw rcs
  | _, _ => emp

/-- **The SHAPE's RS array**, read-only at `A`: names, targets, the LPS lists. -/
def RsRO (A : BitVec 64) (p : BlockShape) : SepProp :=
  ∃∗ rw : List (BitVec 64), ⌜RsName p rw ∧ RsTgt p rw ∧ RdOK A (8 * rw.length)⌝ ∗ (A ↦₆₄ᵣ* rw) ∗
    rsLpsRO rw p.recs

def BlockRO (A : BitVec 64) (block : List CInfoH) : SepProp :=
  ∃∗ bb : BitVec 64, ∃∗ bw : List (BitVec 64), ∃∗ top : Nat, ∃∗ o : Nat,
    ⌜A = bb + BitVec.ofNat 64 (8 * o) ∧ BlockAt bw top o block ∧ top ≤ bw.length ∧
      bb.toNat + 8 * bw.length < 2 ^ 64 ∧ RdOK bb (8 * bw.length)⌝ ∗ (bb ↦₆₄ᵣ* bw)

end ConLecheX86.Prove.F11.Pins
