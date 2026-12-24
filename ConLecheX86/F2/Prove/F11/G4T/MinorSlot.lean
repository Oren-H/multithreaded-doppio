import ConLecheX86.Prove.F11.G4T.MinorSlot
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F11.G4T.MinorSlotText

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.G4T.MinorSlot

open X86WP X86WP.Mech

variable [XHost]

theorem minor_slot_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_minor_slot k) :
    ConLecheX86.Prove.F11.G4T.MinorSlot.minorSlotC.Meets 0 (Kraken.Labels.label! "ib_class_minor_slot") := by
  rw [ConLecheX86.F2.Tie.Checker5_ib_class_minor_slot_f2,
    ConLecheX86.Compose.CutTieC3.F11G4T1_ib_class_minor_slot_c3] at hk
  exact ConLecheX86.Prove.F11.G4T.MinorSlot.minor_slot_meets hk

end ConLecheX86.F2.Prove.F11.G4T.MinorSlot
