import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer CW)

namespace ConLecheX86.F2.Compose.OuterAll.C16

variable [XHost]
variable {L2 : ConLecheX86.Model.Lim2}

/-- **The capped pins' part is kept across a step that only grows the store and keeps the pins**, with the same
ghost. -/
theorem pins_keep :
    ConLecheX86.F2.Compose.OuterAll.KeepAcross (ConLecheX86.F2.Compose.OuterPins.C16.outer (L2 := L2))
      ConLecheX86.F2.Compose.OuterAll.PinsSame := by
  intro S B σ σ' o hr
  obtain ⟨hx, hp, hv, hl⟩ := hr
  exact ⟨o, ⟨rfl, rfl, congrArg Pins.PinSt.buf hp, ⟨rfl, rfl, rfl⟩⟩,
    ConLecheX86.F2.Compose.OuterPins.C16.cells_ext (S := S) (B := B) hx hp hv hl⟩

end ConLecheX86.F2.Compose.OuterAll.C16
