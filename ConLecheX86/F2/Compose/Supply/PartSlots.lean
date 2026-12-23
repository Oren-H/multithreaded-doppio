import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F11.DpinsLemmas
import ConLecheX86.Prove.F9.PinsB.Iface

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.PartSlots

open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F7 (KView)
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf (QuotSlot)
open ConLecheX86.F2.Prove.F11.Pins (ResSlots)
open ConLecheX86.F2.Prove.F11.Pins (resWk_getD_idx resWk_getD_name)

variable [XHost]

omit [XHost] in
/-- **`QuotSlot` of a view whose H part gives the pin view.** -/
theorem quotSlot_of_pins {V : KView} (h : ∀ fe st hs, V.hOK fe st hs → PinsOK st hs) : QuotSlot V :=
  fun fe st hs hok =>
    ⟨(h fe st hs hok).1, ConLecheX86.Prove.F9.PinsB.pins_wk (h fe st hs hok) .quotName⟩

end ConLecheX86.F2.Compose.Supply.PartSlots
