import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.Prove.F11.WalkArena
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11.G0.StripModel

namespace ConLecheX86.Prove.F11.G0.Strip

open StripCode (code)

variable [XHost]

/-! ## Facts about the bits the loop reads -/

omit [XHost] in
theorem low32_toNat {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; omega

/-! ## keep = 0: `ib_strip_pis_body`, `ib_strip_lams_body` -/

/-! ## keep = 1: `ib_strip_pis`, `ib_strip_lams` -/

open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)

/-! ### The W_IB list and room, as the loop leaves them -/

omit [XHost] in
theorem cells32_length (hs : List Handle) : (cells32 hs).length = hs.length := List.length_map _

omit [XHost] in
/-- A W_IB list with one more cell at its end. -/
theorem iblist_snoc (top : BitVec 64) (pre : List Handle) (ty : Handle) :
    ConLecheX86.Prove.F11.IbList top (cells32 (pre ++ [ty])) =
      ConLecheX86.Prove.F11.IbList top (cells32 pre) ∗
        ((top + BitVec.ofNat 64 (4 * pre.length)) ↦₃₂ BitVec.ofNat 32 ty) := by
  have e : cells32 (pre ++ [ty]) = cells32 pre ++ [BitVec.ofNat 32 ty] := by
    simp only [cells32, List.map_append, List.map_cons, List.map_nil]
  rw [e, ConLecheX86.Prove.F11.IbList, X86WP.Heap.WordList.words32_append, cells32_length,
    X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, SepProp.sepConj_emp]

omit [XHost] in
theorem bv_eq_add {a b : BitVec 64} {n : Nat} (h : b.toNat = a.toNat + n) : b = a + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem split4 {a : BitVec 64} {n : Nat} (h4 : 4 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion a n = memRegion a 4 ∗ memRegion (a + 4#64) (n - 4) := by
  have := memRegion_split a 4 (n - 4) (by omega)
  rwa [show 4 + (n - 4) = n by omega] at this

end ConLecheX86.Prove.F11.G0.Strip
