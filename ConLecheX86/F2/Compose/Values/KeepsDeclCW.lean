import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Values.F9PinsWhole
import ConLecheX86.F2.Compose.Supply.PartKeepsDecl
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Compose.Supply.ColdKeepCW
import ConLecheX86.F2.Compose.Values.KeepsDeclAsm
import ConLecheX86.F2.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.F2.Compose.Values.KeepsDeclCW

variable [XHost]

theorem keepsDecl_AW_closed (V : ConLecheX86.F2.Compose.Views)
    (hAsm : ∀ V : ConLecheX86.F2.Compose.Views,
      (∀ wk W ci, ConLecheX86.F2.Compose.PartKd.KdC (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C
        ((ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).K.natOpArmH wk W ci)) →
      (∀ wk W ci v, ConLecheX86.F2.Compose.PartKd.KdC (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C
        ((ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).K.reducePinH wk W ci v)) →
      (∀ pins pst inl wk W ci, ConLecheX86.F2.Compose.PartKd.KdC (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C
        ((ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).K.divModPinH pins pst inl wk W ci)) →
      (∀ wk W ci, ConLecheX86.F2.Compose.PartKd.KdC (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C
        ((ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).K.byteOpArmH wk W ci)) →
      (∀ pins pst inl wk W ci, ConLecheX86.F2.Compose.PartKd.KdC (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C
        ((ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).K.ofListGateH pins pst inl wk W ci)) →
      ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V))
    (hnat : ∀ W ci c,
      Knot.KDeclKeep (NatPins.natOpArmHF2 (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C W ci c))
    (hred : ∀ W ci c v,
      Knot.KDeclKeep (NatPins.checkReducePinHF2 (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C W ci c v))
    (hdiv : ∀ pins pst inl W ci c,
      Knot.KDeclKeep
        (NatPins.checkDivModPinHF2 (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C pins pst inl W ci c))
    (hbyte : ∀ W ci c,
      Knot.KDeclKeep (ByteOps.byteOpArmHF2 (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C W ci c))
    (hofl : ∀ pins pst inl W ci c,
      Knot.KDeclKeep
        (StrGate.ofListGateHF2 (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V).C pins pst inl W ci c)) :
    ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (ConLecheX86.F2.Compose.Values.F9PinsWhole.AW V) :=
  hAsm V
    (fun _ W ci => ConLecheX86.F2.Compose.PartKd.kdC_of_kDeclKeep (hnat W ci ci.cv.name))
    (fun _ W ci v => ConLecheX86.F2.Compose.PartKd.kdC_of_kDeclKeep (hred W ci ci.cv.name v))
    (fun pins pst inl _ W ci =>
      ConLecheX86.F2.Compose.PartKd.kdC_of_kDeclKeep (hdiv pins pst inl W ci ci.cv.name))
    (fun _ W ci => ConLecheX86.F2.Compose.PartKd.kdC_of_kDeclKeep (hbyte W ci ci.cv.name))
    (fun pins pst inl _ W ci =>
      ConLecheX86.F2.Compose.PartKd.kdC_of_kDeclKeep (hofl pins pst inl W ci ci.cv.name))

section Asm
open ConLecheX86.F2.Compose.PartKd
open ConLecheX86.F2.Compose.Values.F9PinsWhole (AW)

end Asm

end ConLecheX86.F2.Compose.Values.KeepsDeclCW
