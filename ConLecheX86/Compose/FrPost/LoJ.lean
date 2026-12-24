import ConLecheX86.F2.Model.Layout
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Prove.F10.HoistPX
import ConLecheX86.Prove.F9.RoChunks113
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Compose.FrPost.FrMainPinJ5
import ConLecheX86.Compose.FrPost.FrontGrows

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Model.Layout (C_STACK_SLACK W_SMALL_MIN)
open ConLecheX86.F2.Model.Layout (W_STACK_LO)
open ConLecheX86.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.Compose.FrPost.LoJ

variable [XHost]

omit [XHost] in
theorem lo_slack_min (W : BitVec 64)
    (hW : W.toNat + (W_STACK_LO + C_STACK_SLACK) < 2 ^ 64) :
    (W + BitVec.ofNat 64 W_STACK_LO).toNat + C_STACK_SLACK ≤
      (W + BitVec.ofNat 64 (W_STACK_LO + C_STACK_SLACK)).toNat := by
  have e1 : W_STACK_LO = 1056964608 := rfl
  have e2 : C_STACK_SLACK = 331776 := rfl
  rw [e1, e2] at hW ⊢
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

end ConLecheX86.Compose.FrPost.LoJ
