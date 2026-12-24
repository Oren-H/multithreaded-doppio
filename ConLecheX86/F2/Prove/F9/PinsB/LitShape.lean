import ConLecheX86.F2.Prove.F9.PinsB.LitShapeTie
import ConLecheX86.F2.Prove.F9.PinsB.LitShapePins
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape

/-- **The slots of the pinned table**: `u` in slot 80, and each row's name and type in its slots. -/
theorem pins_slots : gN gH 80 = some uN ∧
    (pinTbl.map fun s => (gN gH s.s.n, gE gH s.s.t)) = pinTbl.map fun s => (some s.N, some s.E) := by
  decide +kernel

/-- **The table of the code is the model's.** -/
theorem slotsTie : SlotsTie :=
  slotsTie_of pinTbl_rows pins_slots.1
    (fun s hs => by
      have h := List.map_inj_left.mp pins_slots.2 s hs
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩) litShapeOk_eq

variable [XHost]

end ConLecheX86.F2.Prove.F9.PinsB.LitShape
