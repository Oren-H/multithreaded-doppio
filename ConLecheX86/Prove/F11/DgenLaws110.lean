import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.DgenModel
import ConLecheX86.Prove.F11.DgenLive
import ConLecheX86.Prove.F11.G4.P3Spec
import ConLecheX86.Prove.F11.G4T.MajorNfs
import ConLecheX86.Prove.F11.G4T.ASpec
import ConLecheX86Text.F11Class1
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.F11.Drv.ROCoh

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dgen

open ConLecheX86.Prove.F11

/-! ## The precondition's parts -/

section In

variable {x : GenA}

end In

/-! ## The SHAPE's member array -/

section Members

variable {R : RO} {b : Blk} {pa : BitVec 64} {p : BlockShape} {lv : Handle} {block : List CInfoH}
  {hdr mw cw rw : List (BitVec 64)}

end Members

/-! ## The formers' types the text writes at [47] -/

/-! ## `ib_classes_nfs` ([57]) -/

variable [XHost]

/-! ## `ib_classes_ctors` ([64]) -/

/-! ## The lent cells (`xcells` = `ROCells R ∗ b.cells`): `xc_mw`, `xc_rd`, r_mc's `xcells` -/

/-! ### The records `ib_classes_nfs` and `ib_classes_ctors` read lie in the chunks -/

/-- A run of the u32 chunks is readable when the chunks are. -/
theorem gl_inRO32_rd {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (h : InRO32 R32 a ws)
    (hR : ROAcc32 R32) : RdOK a (4 * ws.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  have hcR : RdOK c.1 (4 * c.2.length) := by
    induction R32 with
    | nil => cases hc
    | cons d R ih =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hR.1
      · exact ih hR.2 hc'
  intro j hj
  have := hcR (4 * o + j) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  exact this

/-! ### Copies of the records `ib_classes_nfs` reads -/

/-! ## The stack -/

section Inst

variable (T : TierI)

variable {T}

/-! ### r_mc / r_cc -/

/-! ### r_ft: its fields that do not depend on `made`, at the words `W` -/

end Inst

variable {tas : List (BitVec 64)} {tbl : List NestCtorNf}

/-! ### [57] `ib_classes_nfs` -/

/-! ### [64] `ib_classes_ctors` -/

section Inst2

variable (T : TierI)

end Inst2

end ConLecheX86.Prove.F11.Dgen
