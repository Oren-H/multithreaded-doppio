import ConLecheX86.F2.Compose.SketchB
import ConLecheX86.F2.Compose.SketchA
import ConLecheX86.F2.Entries.ClCheckPrefix
import ConLecheX86.Prove.F9.ClCheckText

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)

namespace ConLecheX86.F2.Compose.B

abbrev C : Program := ConLecheX86.Text.Version37.code

abbrev R : Program := ConLecheX86.Text.Version37.rodata

/-- **The file of the two entries (`cl_parse`, `cl_fold`) is placed at every host of a checked call.** -/
theorem tail_placed [XHost] [HostOf C R] : ∃ k, XInfixAt ConLecheX86.F2.Entries.tail k := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (code := C) (ro := R) ConLecheX86.F2.Compose.f2_cl_entry_infix
  exact ⟨_, infix_tail_of_f2 hk⟩

end ConLecheX86.F2.Compose.B
