import ConLecheX86.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer CW)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK)
open ConLecheX86.F2.Compose.OuterAll (KeepAcross PinsSame theOuter)
open ConLecheX86.Compose.OuterF11 (IbPure IbAt IbMem)

namespace ConLecheX86.F2.Compose.OuterF11

variable {L2 : ConLecheX86.Model.Lim2}

/-- **The state of split's close** (the reduction state replaced, the table grown) keeps the pins and grows the
store. -/
theorem pinsSame_close {σ : St L2} {r' : RState} {E' : EnvT} (hx : Store.Ext σ.rs.store r'.store) :
    PinsSame σ { σ with core := r', env := E' } :=
  ⟨hx, rfl, rfl, rfl⟩

variable [XHost]

end ConLecheX86.F2.Compose.OuterF11
