import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.TierKeep
import ConLecheX86.Compose.Bridge.KWofRm
import X86WP.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.Leaf.CloseTeleRK

/-! ## Read-only lists of handles -/

theorem map_toNat_inj : ∀ {ws vs : List (BitVec 32)}, ws.map BitVec.toNat = vs.map BitVec.toNat → ws = vs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, map_toNat_inj h.2]

/-- The cell `j` of the list, zero-extended, is the handle `hs[j]`. -/
theorem getD_of_map {vs : List (BitVec 32)} {hs : List Handle} (hv : vs.map BitVec.toNat = hs) {j : Nat}
    (hj : j < hs.length) : (BitVec.setWidth 64 (vs.getD j 0#32)).toNat = hs[j] := by
  subst hv
  have hj' : j < vs.length := by simpa using hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map,
    BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le vs[j].isLt (by decide))

variable [XHost]

/-! ## The knot form and the re-wrap -/

variable (T : TierI)

end ConLecheX86.Prove.F11.Leaf.CloseTeleRK
