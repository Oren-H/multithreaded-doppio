import ConLecheX86.FlushCone.Cap16.TopIndMem

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells u32At tableOfK)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue (Spat rsp40 rsp48)

/-! ## The table in ENV's halves -/

/-- One half off the front of an `extract`. -/
theorem extract_cons (l : List (BitVec 32)) (j k : Nat) (h1 : j < l.length) (h2 : j < k) :
    l.extract j k = l.getD j 0 :: l.extract (j + 1) k := by
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_eq_getElem_cons h1,
    show k - j = (k - (j + 1)) + 1 by lia, List.take_succ_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, Option.getD_some]

/-- The number of bodies of the table at word `p`: the high half of its first word. -/
abbrev tabNF (ws : List (BitVec 64)) (p : Nat) : Nat := u32At ws p 1

/-- **The table at word `p` as `projC` takes it**: the constructor half, `nparams`, the fourth header half and
the bodies. -/
def tabOf (ws : List (BitVec 64)) (p : Nat) : ProjTab where
  ctor := (halves ws).getD (2 * p) 0
  nparams := (halves ws).getD (2 * p + 2) 0
  w3 := (halves ws).getD (2 * p + 3) 0
  bodies := (halves ws).extract (2 * p + 4) (2 * p + 4 + tabNF ws p)

/-- The halves a table's cells hold, in order. -/
def projHalves (tab : ProjTab) : List (BitVec 32) :=
  tab.ctor :: BitVec.ofNat 32 tab.bodies.length :: tab.nparams :: tab.w3 :: tab.bodies

theorem projHalves_length (tab : ProjTab) : (projHalves tab).length = 4 + tab.bodies.length := by
  simp only [projHalves, List.length_cons]; lia

theorem tabOf_length (ws : List (BitVec 64)) (p : Nat) (h : 2 * p + 4 + tabNF ws p ≤ 2 * ws.length) :
    (tabOf ws p).bodies.length = tabNF ws p := by
  simp only [tabOf]
  rw [List.extract_eq_take_drop, List.length_take, List.length_drop, length_halves]
  lia

/-- The table's halves are the ones there. -/
theorem halves_proj (ws : List (BitVec 64)) (p : Nat) (h : 2 * p + 4 + tabNF ws p ≤ 2 * ws.length) :
    (halves ws).extract (2 * p) (2 * p + (4 + tabNF ws p)) = projHalves (tabOf ws p) := by
  have hl := length_halves ws
  have hc : BitVec.ofNat 32 (tabOf ws p).bodies.length = (halves ws).getD (2 * p + 1) 0 := by
    rw [tabOf_length ws p h, tabNF, u32_hi]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  rw [extract_cons _ (2 * p) _ (by lia) (by lia), extract_cons _ (2 * p + 1) _ (by lia) (by lia),
    extract_cons _ (2 * p + 1 + 1) _ (by lia) (by lia),
    extract_cons _ (2 * p + 1 + 1 + 1) _ (by lia) (by lia)]
  simp only [projHalves, hc]
  rw [show 2 * p + (4 + tabNF ws p) = 2 * p + 4 + tabNF ws p by lia]
  all_goals rfl

theorem add_4_4 (a : BitVec 64) : a + 4#64 + 4#64 = a + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem add_8_4 (a : BitVec 64) : a + 8#64 + 4#64 = a + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem add_12_4 (a : BitVec 64) : a + 12#64 + 4#64 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **A table's cells are its halves.** -/
theorem projCells_halves (a : BitVec 64) (tab : ProjTab) :
    ConLecheX86.Prove.Store.pointsToWords32 a (projHalves tab) = ProjCells a tab := by
  simp only [projHalves, ConLecheX86.Prove.Store.pointsToWords32_cons, add_4_4, add_8_4, add_12_4]
  rfl

/-! ## The ghost after the table -/

section Ghosts

variable {V : Tables}

end Ghosts

variable [XHost]

/-! ## The cells at the call -/

/-- What a table call leaves of `EnvCells`: ENV without the table's `n` halves, and `EnvRest` without the
`S_ENV_BASE` cell. -/
def PHole (S : BitVec 64) (e : EnvImg) (p n : Nat) : SepProp :=
  EnvRestB S e ∗ (ConLecheX86.Prove.Store.pointsToWords32 e.eb ((halves e.ews).take (2 * p)) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (e.eb + BitVec.ofNat 64 (4 * (2 * p + n)))
      ((halves e.ews).drop (2 * p + n)))

theorem hole_proj (S : BitVec 64) (e : EnvImg) (p n : Nat) :
    EnvHole S e (2 * p) n = (((S + 1248#64) ↦₆₄ e.eb) ∗ PHole S e p n) := by
  unfold EnvHole PHole
  rw [envRest_b, sepConj_assoc]

end ConLecheX86.Prove.Cap16.TopInd
