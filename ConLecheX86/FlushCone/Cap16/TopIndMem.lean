import ConLecheX86.FlushCone.Cap16.TopIndStep
import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.FlushCone.Cap16.PartTopValue

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue (Spat rsp40 rsp48)

/-! ## Halves as `u32At` reads them -/

theorem u32_lo (ws : List (BitVec 64)) (q : Nat) : u32At ws q 0 = ((halves ws).getD (2 * q) 0).toNat := by
  unfold u32At
  rw [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, getD_halves ws q, TopValue.fld_lo]

theorem u32_hi (ws : List (BitVec 64)) (q : Nat) :
    u32At ws q 1 = ((halves ws).getD (2 * q + 1) 0).toNat := by
  unfold u32At
  rw [show (1 : Nat) / 2 = 0 from rfl, Nat.add_zero, show (1 : Nat) % 2 = 1 from rfl, Nat.mul_one,
    getD_halves ws q, TopValue.fld_hi]

theorem listHs_length (ws : List (BitVec 64)) (off : Nat) (h : 2 * off + 1 + u32At ws off 0 ≤ 2 * ws.length) :
    (listHs ws off).length = u32At ws off 0 := by
  unfold listHs
  rw [List.extract_eq_take_drop, List.length_take, List.length_drop, length_halves]
  omega

/-- The count cell `listC` asks holds the count half that is there. -/
theorem cnt_eq (ws : List (BitVec 64)) (off : Nat) (h : 2 * off + 1 + u32At ws off 0 ≤ 2 * ws.length) :
    BitVec.ofNat 32 (listHs ws off).length = (halves ws).getD (2 * off) 0 := by
  rw [listHs_length ws off h, u32_lo]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (BitVec.isLt _)

/-! ## The header reads -/

theorem hdr_carve (S : BitVec 64) (e : EnvImg) (i j d : Nat) (hj : j < 2 * e.ews.length)
    (hd : 4 * j = 8 * i + d) :
    EnvCells S e = (((e.eb + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 d) ↦₃₂ (halves e.ews).getD j 0) ∗
      EnvHole S e j 1) := by
  have ha : e.eb + BitVec.ofNat 64 (4 * j) = e.eb + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 d := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, hd]
  rw [env_carve1 S e j hj, ha]

/-! ## The list's hole -/

/-- `EnvRest` without the `S_ENV_BASE` cell, which `listC` and `projC` take. -/
def EnvRestB (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

theorem envRest_b (S : BitVec 64) (e : EnvImg) : EnvRest S e = (((S + 1248#64) ↦₆₄ e.eb) ∗ EnvRestB S e) :=
  rfl

/-- **What a list call leaves of `EnvCells`**: ENV without the list's count half and its `n` handle halves, and
`EnvRest` without the `S_ENV_BASE` cell. -/
def ListHole (S : BitVec 64) (e : EnvImg) (off n : Nat) : SepProp :=
  EnvRestB S e ∗ (ConLecheX86.Prove.Store.pointsToWords32 e.eb ((halves e.ews).take (2 * off)) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (e.eb + BitVec.ofNat 64 (4 * (2 * off + 1 + n)))
      ((halves e.ews).drop (2 * off + 1 + n)))

/-- The hole of the handle halves is the `S_ENV_BASE` cell, the count cell and `ListHole`. -/
theorem hole_list (S : BitVec 64) (e : EnvImg) (off n : Nat) (h : 2 * off + 1 + n ≤ 2 * e.ews.length) :
    EnvHole S e (2 * off + 1) n = (((S + 1248#64) ↦₆₄ e.eb) ∗
      (((e.eb + BitVec.ofNat 64 (8 * off)) ↦₃₂ (halves e.ews).getD (2 * off) 0) ∗ ListHole S e off n)) := by
  have hl := length_halves e.ews
  have hlt : 2 * off < (halves e.ews).length := by omega
  have ht : (halves e.ews).take (2 * off + 1) =
      (halves e.ews).take (2 * off) ++ [(halves e.ews).getD (2 * off) 0] := by
    rw [List.take_succ_eq_append_getElem hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
  have hlen : ((halves e.ews).take (2 * off)).length = 2 * off := by rw [List.length_take]; omega
  unfold EnvHole ListHole
  rw [envRest_b, ht, ConLecheX86.Prove.Store.pointsToWords32_append, hlen,
    ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_nil,
    SepProp.sepConj_emp, addr_list]
  apply SepProp.Entails.antisymm <;> xent

/-! ## The list call -/

variable [XHost]

/-- The handle halves of the list sit from `eb + 8 off + 4`. -/
theorem addr_hs (a : BitVec 64) (off : Nat) :
    a + BitVec.ofNat 64 (4 * (2 * off + 1)) = a + BitVec.ofNat 64 (8 * off + 4) := by
  rw [show 4 * (2 * off + 1) = 8 * off + 4 by omega]

end ConLecheX86.Prove.Cap16.TopInd
