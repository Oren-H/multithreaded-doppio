import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Prove.F9.PinsC.QStepAll

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Bridge.ScaHyps

variable [XHost]

theorem letE_of_native {V : ConLecheX86.Prove.Store.Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart V)
    {e : Int64} (h : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 e) (dm : Nat) :
    (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkLetVC2 V).Meets dm e :=
  ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native G h

theorem proj_of_native {V : ConLecheX86.Prove.Store.Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart V)
    {e : Int64} (h : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 e) (dm : Nat) :
    (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkProjVC2 V).Meets dm e :=
  ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native G h

end ConLecheX86.F2.Compose.Bridge.ScaHyps
