import ConLecheX86.Prove.F10.BiInit.RoKeep249
import ConLecheX86.Prove.F9.RoChunks113
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.Prove.F9.ClCheck (RO3)
open ConLecheX86.Prove.F9.RoChunks (litOf litDir litBytes runBytes_lits)
open ConLecheX86.Prove.F10.BiInit (stepsA nstepsA strlenA strsA RoCells)
open ConLecheX86.Prove.F10.BiInit.PartRo (groupFrame image_bytes_at roCells_keep)
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo (biSteps_length biStrs_length)

namespace ConLecheX86.F2.Compose.Values.RoCellsC3

/-- The pinned step words as the contract holds them (`FrPreGhost.biG`'s `bi.ws`). -/
abbrev biWs : List (BitVec 64) := ConLecheX86.Model.Builtin.biSteps.map (BitVec.ofNat 64)

theorem biWs_length : biWs.length = 1686 := by rw [List.length_map]; exact biSteps_length

/-! ## The four equalities `roCells_keep` takes -/

variable [XHost] {code : Program} {k0 k1 : Nat}

end ConLecheX86.F2.Compose.Values.RoCellsC3

/-! ## The axioms of what this file adds -/
