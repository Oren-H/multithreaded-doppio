import ConLecheX86.Prove.F11.G4.P3Spec
import ConLecheX86.Prove.F11.G4T.MajorNfs
import ConLecheX86.Prove.F11.DgenREntry
import ConLecheX86.Prove.F11.G4.P3Nfs
import ConLecheX86.Prove.F11.StreamRecs
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.DpinsCuts
import ConLecheX86.Prove.F11.DgenRAgf
import ConLecheX86.Prove.F11.DgenRFc
import ConLecheX86.Prove.F11.StreamRO

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dgen

open ConLecheX86.Prove.F11

variable (T : TierI)

variable [XHost]

/-! ## Read-only runs of the chunks -/

/-- A run of a chunk is readable when the chunks are. -/
theorem inRO_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  have hcR : RdOK c.1 (8 * c.2.length) := by
    induction R with
    | nil => cases hc
    | cons d R ih =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hR.1
      · exact ih hR.2 hc'
  intro j hj
  have := hcR (8 * o + j) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  exact this

/-! ## The laws -/

end ConLecheX86.Prove.F11.Dgen
