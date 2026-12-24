import ConLecheX86.Hand.Prove.F1.PgTmplHeadB
import ConLecheX86.Hand.Prove.F1.PgTmplTailDefsB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

omit [XHost] in
theorem sat_ex_en {α : Type} {P : α → SepProp} {m : DataMem} (h : m ⊨ (∃∗ a, P a)) : ∃ a, m ⊨ P a := by
  obtain ⟨hh, hP, hkm⟩ := SepProp.satisfies_iff.mp h
  obtain ⟨a, ha⟩ := SepProp.holds_sepExists_iff.mp hP
  exact ⟨a, SepProp.satisfies_iff.mpr ⟨hh, ha, hkm⟩⟩

omit [XHost] in
/-- The frame below the four pushes (`R0` the entry's `rsp`, `r = R0 - 72` the cut's). -/
theorem frame_en (R0 : BitVec 64) (dc : Nat) (hdc : dc + 88 < 2 ^ 64) :
    memRegion (R0 - 32#64 - BitVec.ofNat 64 (dc + 48)) (dc + 48) =
      (memRegion (R0 - 72#64 + 32#64) 8 ∗ memRegion (R0 - 72#64 + 24#64) 8 ∗ memRegion (R0 - 72#64 + 16#64) 8 ∗
        memRegion (R0 - 72#64) 16 ∗ memRegion (R0 - 72#64 - 8#64) 8 ∗
        memRegion (R0 - 72#64 - 8#64 - BitVec.ofNat 64 dc) dc) := by
  rw [show dc + 48 = dc + (8 + (16 + (8 + (8 + 8)))) by lia,
    memRegion_split _ dc _ (by lia), memRegion_split _ 8 _ (by lia), memRegion_split _ 16 _ (by lia),
    memRegion_split _ 8 _ (by lia), memRegion_split _ 8 _ (by lia)]
  have e0 : R0 - 32#64 - BitVec.ofNat 64 (dc + (8 + (16 + (8 + (8 + 8))))) =
      R0 - 72#64 - 8#64 - BitVec.ofNat 64 dc := by
    rw [show dc + (8 + (16 + (8 + (8 + 8)))) = dc + 48 by lia, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0]
  have e1 : R0 - 72#64 - 8#64 - BitVec.ofNat 64 dc + BitVec.ofNat 64 dc = R0 - 72#64 - 8#64 := by
    generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1]
  have e2 : R0 - 72#64 - 8#64 + BitVec.ofNat 64 8 = R0 - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e2]
  have e3 : R0 - 72#64 + BitVec.ofNat 64 16 = R0 - 72#64 + 16#64 := rfl
  have e4 : R0 - 72#64 + 16#64 + BitVec.ofNat 64 8 = R0 - 72#64 + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : R0 - 72#64 + 24#64 + BitVec.ofNat 64 8 = R0 - 72#64 + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e3, e4, e5]
  ac_rfl

omit [XHost] in
/-- `frame_en` with the addresses as offsets from `R0`. -/
theorem frame_en' (R0 : BitVec 64) (dc : Nat) (hdc : dc + 88 < 2 ^ 64) :
    memRegion (R0 - 32#64 - BitVec.ofNat 64 (dc + 48)) (dc + 48) =
      (memRegion (R0 - 40#64) 8 ∗ memRegion (R0 - 48#64) 8 ∗ memRegion (R0 - 56#64) 8 ∗
        memRegion (R0 - 72#64) 16 ∗ memRegion (R0 - 80#64) 8 ∗
        memRegion (R0 - 80#64 - BitVec.ofNat 64 dc) dc) := by
  rw [frame_en R0 dc hdc, show R0 - 72#64 + 32#64 = R0 - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show R0 - 72#64 + 24#64 = R0 - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show R0 - 72#64 + 16#64 = R0 - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show R0 - 72#64 - 8#64 = R0 - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LCellsC LImg LKeepC LKeepC.refl LOKc)
open ConLecheX86.Prove.F1.PsView (LineAt)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
