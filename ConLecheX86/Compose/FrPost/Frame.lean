import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.F1.PsStr

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs bytesOf)
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt writes zeroOffs otherAreas zeroAreas at')
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.ClCheck.EL (writesNoTop)
open ConLecheX86.Prove.Env (EnvImg)

namespace ConLecheX86.Compose.FrPost

/-! ## The layout's share -/

/-- ENV's state words (`EnvCells`): the overlay record top, ENV's base, top and limit, the overlay record base,
the overlay base, OVLMAP's base. -/
def envWordOffs : List Nat :=
  [S_OVLREC_TOP, S_ENV_BASE, S_ENV_TOP, S_ENV_LIMIT, S_OVLREC_BASE, S_OVL_BASE, S_OVLMAP_BASE]

def keptWordOffs' : List Nat :=
  [S_XMAP_BASE, S_XMAP_MASK, S_XMAP_SHIFT, S_XMAP_LIMIT, S_PAIR_BASE, S_PAIR_MASK, S_PAIR_SHIFT,
   S_RULET_MASK, S_RULET_SHIFT, S_LEQV_MASK, S_LEQV_SHIFT, S_RULET_BASE, S_LEQV_BASE,
   S_XREC_BASE, S_XREC_TOP, S_WALK_BASE, S_LIMB_BASE, S_LIMB_CAP]

/-- F11's room words. -/
def ibWordOffs : List Nat := [S_IB_BASE, S_IB_TOP, S_IB_LIMIT]

/-- The written words of the frame. -/
def frWordOffs : List Nat := envWordOffs ++ keptWordOffs' ++ ibWordOffs ++ [S_PN_BASE]

def keptZeroOffs' : List Nat :=
  [S_IR_TOP, S_IR_K, S_IR_ONE, S_ILIFT_TOP, S_ILIFT_K, S_XMAP_COUNT]

/-- The zero words of the frame: ENV's overlay count, the kept tables' six, the pin reader's string slot, the
knot's tower word. -/
def frZeroOffs : List Nat := [S_OVL_N] ++ keptZeroOffs' ++ [S_PN_SLOT, S_PN_SLOT + 8, S_EAGER]

/-- The bases of the frame's areas (each with `otherAreas`' own size). -/
def frAreaBases : List Nat :=
  [W_ENV, W_OVL, W_OVLMAP, W_OVLREC, W_LIMB, W_RULET, W_LEQV, W_WALK, W_PAIR, W_XREC, W_XMAP, W_IB, W_PN, 276824064, 2490368, ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ]

/-! ## The entry images of the view's parts that `FrF` holds -/

variable [XHost]

/-- **RO3's share of the frame**: the pin buffer, the class table, the pin reader's tables. -/
def FrRO (a : CallArgs) : SepProp :=
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
    (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ ConLecheX86.Prove.Pins.PinTabs

/-! ## The frame's words, written out (by `rfl`: the filters compute) -/

end ConLecheX86.Compose.FrPost
