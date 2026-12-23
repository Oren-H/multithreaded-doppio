import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F5.Spine
open_if_ns ConLecheX86.Prove.F7.Infer
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7.Infer

namespace ConLecheX86.Hand.Prove.F7.Infer.LoopTests

open ConLecheX86.F2.Prove.F7.Infer.Body.App

theorem w8_eq_iff (x : BitVec 32) (c : Nat) (hc : c < 256) :
    BitVec.setWidth 32 (BitVec.setWidth 8 x) = BitVec.ofNat 32 c ↔ BitVec.setWidth 8 x = BitVec.ofNat 8 c := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    omega
  · intro h
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

theorem w16_eq0_iff (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 16 x) = 0#32 ↔ BitVec.setWidth 16 x = 0#16 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    omega
  · intro h
    rw [h]
    rfl

/-- `cmpb $7` of the type's tag byte found it different: the type is not a `∀`. -/
theorem tag_ne7b {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (h7 : (BitVec.setWidth 8 (img.us.getD h 0#32) == 7#8) = false) :
    tagOf (.e v) ≠ 7 := by
  apply tag_ne7 hok.arena hv
  rw [Bool.eq_false_iff] at h7 ⊢
  intro he
  apply h7
  rw [beq_iff_eq] at he ⊢
  exact (w8_eq_iff _ 7 (by decide)).1 he

/-- `cmpb $7` of the type's tag byte found it equal: the type is a `∀`. -/
theorem tag_eq7b {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (h7 : BitVec.setWidth 8 (img.us.getD h 0#32) = 7#8) :
    ∃ dom body, v = .forallE dom body :=
  tag_eq7 hok.arena hv ((w8_eq_iff _ 7 (by decide)).2 h7)

/-- `cmpw $0` of the range field found it zero: `lbr = 0`. -/
theorem lbr_zero16 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (hz : BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16) :
    st.lbr h = 0 :=
  lbr_zero hok hv ((w16_eq0_iff _).2 hz)

/-- `cmpw $0` of the range field found it nonzero: `lbr ≠ 0`. -/
theorem lbr_ne_zero16 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v)
    (hz : (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) == 0#16) = false) :
    st.lbr h ≠ 0 := by
  apply lbr_ne_zero hok hv
  rw [Bool.eq_false_iff] at hz ⊢
  intro he
  apply hz
  rw [beq_iff_eq] at he ⊢
  exact (w16_eq0_iff _).1 he

end ConLecheX86.Hand.Prove.F7.Infer.LoopTests
