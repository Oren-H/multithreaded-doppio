import ConLecheX86.Compose.Values.KeepsDeclAsm
import ConLecheX86.Compose.Supply.ColdKeepCW

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.Arms
open ConLecheX86.Compose.PartKd
open ConLecheX86.Compose.ColdKeepCW
open ConLecheX86.Compose.Values.F9PinsWhole (AW)

namespace ConLecheX86.Compose.Values.KeepsDeclCW

variable [XHost]

/-- **`KeepsDecl` at the composition's arms view, with no hypothesis.** The producer this premise never had. -/
theorem keepsDecl_AW_closed (V : ConLecheX86.Compose.Views) : KeepsDecl (AW V) :=
  ConLecheX86.Compose.Values.KeepsDeclAsm.keepsDecl_AW V
    (fun _ W ci => kdC_of_kDeclKeep (kDeclKeep_natOpArmH_CW W ci ci.cv.name))
    (fun _ W ci v => kdC_of_kDeclKeep (kDeclKeep_checkReducePinH_CW W ci ci.cv.name v))
    (fun pins pst inl _ W ci =>
      kdC_of_kDeclKeep (kDeclKeep_checkDivModPinH_CW pins pst inl W ci ci.cv.name))
    (fun _ W ci => kdC_of_kDeclKeep (kDeclKeep_byteOpArmH_CW W ci ci.cv.name))
    (fun pins pst inl _ W ci => kdC_of_kDeclKeep (kDeclKeep_ofListGateH_CW pins pst inl W ci ci.cv.name))

end ConLecheX86.Compose.Values.KeepsDeclCW
