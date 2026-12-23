import ConLecheX86.Prove.F11.DpinsCuts
import ConLecheX86.Prove.F11.DpinsR3
import ConLecheX86.Prove.F7.KCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

/-- a call to a function in the knot
form (`wpS_callK`). -/
syntax "r2callK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| r2callK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R2

/-- The SHAPE's RS array's word `j`, read-only, out of the opened views. -/
theorem wcells_rs (a : PinsA) (w : W) (j : Nat) (hj : j < w.rw.length) :
    W.cells a w ⊢ ((shRecs a.hdr + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ w.rw.getD j 0#64) ∗ anyHeap := by
  have e : W.cells a w = (shRecs a.hdr ↦₆₄ᵣ* w.rw) ∗ ((a.pa ↦₆₄ᵣ* a.hdr) ∗ (shMembers a.hdr ↦₆₄ᵣ* w.mw) ∗
      ((shCtors a.hdr ↦₆₄ᵣ* w.cw) ∗ csLpsRO w.cw a.p.allCtors) ∗ rsLpsRO w.rw a.p.recs ∗
      (shLps a.hdr ↦₃₂ᵣ* (BitVec.ofNat 32 a.p.lps.length :: w.vl)) ∗ (w.bb ↦₆₄ᵣ* w.bw)) := by
    unfold W.cells; ac_rfl
  rw [e]
  refine entails_trans (sepConj_mono_left (words64RO_one _ _ j hj)) ?_
  rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

/-- Everything before the caller's frame `R` given up. -/
theorem sat_any {P R : SepProp} {m : Mem 64} (hm : m ⊨ P ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- The count of the member recursors over one more recursor. -/
theorem count_succ (rcs : List RecShape) (k c : Nat) (hc : c < rcs.length) :
    ((rcs.take (c + 1)).filter fun rc => decide (rc.tgt < k)).length =
      ((rcs.take c).filter fun rc => decide (rc.tgt < k)).length + (if rcs[c].tgt < k then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hc, Option.toList_some, List.filter_append, List.length_append]
  by_cases h : rcs[c].tgt < k <;> simp [h]

/-- A readable span inside a readable span, at a literal offset. -/
theorem rd_at {base : BitVec 64} {N : Nat} (h : RdOK base N) (o n : Nat) (ho : o + n ≤ N) (hlt : o < 2 ^ 64) :
    RdOK (base + BitVec.ofNat 64 o) n :=
  h.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact ho)

/-- The SHAPE header, read-only, out of the opened views. -/
theorem wcells_hdr (a : PinsA) (w : W) : W.cells a w ⊢ (a.pa ↦₆₄ᵣ* a.hdr) ∗ anyHeap := by
  unfold W.cells
  exact sepConj_mono_right (entails_anyHeap _)

/-- The SHAPE's member array's word `j`, read-only, out of the opened views. -/
theorem wcells_ms (a : PinsA) (w : W) (j : Nat) (hj : j < w.mw.length) :
    W.cells a w ⊢ ((shMembers a.hdr + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ w.mw.getD j 0#64) ∗ anyHeap := by
  have e : W.cells a w = (shMembers a.hdr ↦₆₄ᵣ* w.mw) ∗ ((a.pa ↦₆₄ᵣ* a.hdr) ∗
      ((shCtors a.hdr ↦₆₄ᵣ* w.cw) ∗ csLpsRO w.cw a.p.allCtors) ∗ ((shRecs a.hdr ↦₆₄ᵣ* w.rw) ∗ rsLpsRO w.rw a.p.recs) ∗
      (shLps a.hdr ↦₃₂ᵣ* (BitVec.ofNat 32 a.p.lps.length :: w.vl)) ∗ (w.bb ↦₆₄ᵣ* w.bw)) := by
    unfold W.cells; ac_rfl
  rw [e]
  refine entails_trans (sepConj_mono_left (words64RO_one _ _ j hj)) ?_
  rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

/-- The word `"rec\0"` the text writes at `0(%rsp)`: the string's three bytes and a zero. -/
theorem rec_cell (r : BitVec 64) :
    (r ↦₃₂ 6514034#32) = (r ↦ₛ strBytes "rec") ∗ ((r + 3#64) ↦ₛ [0#8]) := by
  have e : bytesW .W32 6514034#32 = strBytes "rec" ++ [0#8] := by
    rw [bytesW_W32, strBytes_rec]; decide
  have e2 : (r ↦₃₂ 6514034#32) = (r ↦ₛ bytesW .W32 6514034#32) := ptsW_eq .W32 r 6514034#32
  rw [e2, e, pointsToBytes_append, strBytes_rec]
  rfl

/-- The live list is writable (it lies in the room's writable bytes; as R3's `list_rd`, R5's `list_wr`). -/
theorem list_wr {rt L top lim : BitVec 64} {lv : List (BitVec 32)} (hw : WrOK rt (lim.toNat - rt.toNat))
    (hok : ListsOK rt L lv top) (htl : top.toNat ≤ lim.toNat) : WrOK L (4 * lv.length) := by
  obtain ⟨h1, h2, h3⟩ := hok
  have := hw.sub (L.toNat - rt.toNat) (4 * lv.length) (by omega)
  have e : rt + BitVec.ofNat 64 (L.toNat - rt.toNat) = L := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := L.isLt; have := rt.isLt
    rw [Nat.mod_eq_of_lt (by omega : L.toNat - rt.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  rwa [e] at this

/-- The string buffer's first word given back as 4 bytes. -/
theorem buf4 (r : BitVec 64) : ((r ↦ₛ strBytes "rec") ∗ ((r + 3#64) ↦ₛ [0#8])) ⊢ memRegion r 4 := by
  rw [← rec_cell]
  have e2 : (r ↦₃₂ 6514034#32) = (r ↦ₛ bytesW .W32 6514034#32) := ptsW_eq .W32 r 6514034#32
  rw [e2]
  have := pointsToBytes_memRegion r (bytesW .W32 6514034#32)
  rwa [bytesW_length] at this

end R2

end ConLecheX86.Prove.F11.Pins
