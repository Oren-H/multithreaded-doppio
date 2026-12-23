import ConLecheX86.FlushCone.Cap16.RecRegionPure

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep EnvAcc CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.RecRegion118

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.RecInv ConLecheX86.Prove.Cap16.RecMem
open ConLecheX86.Prove.Cap16.TopValue (Spat rsp40 rsp48)

variable [X86WP.XHost]

/-! ## ENV's cells without the base word -/

/-- `EnvRest` without `S_ENV_BASE` (the word `cap_promote_rules` reads, in its `pre`). -/
def EnvRestB (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

omit [X86WP.XHost] in
theorem envRest_eq (S : BitVec 64) (e : EnvImg) : EnvRest S e = (((S + 1248#64) ↦₆₄ e.eb) ∗ EnvRestB S e) := rfl

/-- `EnvHole` without the base word. -/
def EnvHoleB (S : BitVec 64) (e : EnvImg) (j n : Nat) : SepProp :=
  EnvRestB S e ∗ (ConLecheX86.Prove.Store.pointsToWords32 e.eb ((halves e.ews).take j) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (e.eb + BitVec.ofNat 64 (4 * (j + n))) ((halves e.ews).drop (j + n)))

theorem envHole_eq (S : BitVec 64) (e : EnvImg) (j n : Nat) :
    EnvHole S e j n = (((S + 1248#64) ↦₆₄ e.eb) ∗ EnvHoleB S e j n) := by
  unfold EnvHole EnvHoleB; rw [envRest_eq, sepConj_assoc]

/-! ## The two reads -/

theorem extract_two (l : List (BitVec 32)) (j : Nat) (h : j + 2 ≤ l.length) :
    l.extract j (j + 2) = [l.getD j 0, l.getD (j + 1) 0] := by
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, show (2 : Nat) = 1 + 1 from rfl,
    take_cons_getD l j 1 (by omega), take_cons_getD l (j + 1) 0 (by omega), List.take_zero]

omit [X86WP.XHost] in
theorem addr32 (eb : BitVec 64) (i : Nat) :
    eb + BitVec.ofNat 64 (4 * (2 * (i + 4))) = eb + BitVec.ofNat 64 (8 * i) + 32#64 := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

omit [X86WP.XHost] in
theorem addr36 (eb : BitVec 64) (i : Nat) :
    eb + BitVec.ofNat 64 (4 * (2 * (i + 4))) + 4#64 = eb + BitVec.ofNat 64 (8 * i) + 36#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]; congr 2; omega

/-! ## The call's ghost, its cells and its frame -/

/-! ## The zero path's cells -/

/-! ## ENV's three splits -/

/-- No rules and no fire record walked: the callee's ENV cells are none. -/
theorem split_none (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (((S + 1248#64) ↦₆₄ e.eb) ∗ (SepProp.emp ∗ (EnvRestB S e ∗ (e.eb ↦₆₄* e.ews)))) := by
  rw [envCells_split, envRest_eq, SepProp.emp_sepConj]
  apply SepProp.Entails.antisymm <;> xent

/-- The rules alone. -/
theorem split_rules (S : BitVec 64) (e : EnvImg) (p n : Nat) (h : 2 * p + 4 * n ≤ 2 * e.ews.length) :
    EnvCells S e = (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((RuleCells (e.eb + BitVec.ofNat 64 (8 * p)) (rulesAt e.ews p n) ∗ SepProp.emp) ∗ EnvHoleB S e (2 * p) (4 * n))) := by
  rw [rec_carve0 S e p n h, envHole_eq, sepConj_emp]
  apply SepProp.Entails.antisymm <;> xent

theorem fill_rules (S : BitVec 64) (e : EnvImg) (p n : Nat) (h : 2 * p + 4 * n ≤ 2 * e.ews.length)
    (rs' : List Rule) (hn : rs'.length = n) :
    (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((RuleCells (e.eb + BitVec.ofNat 64 (8 * p)) rs' ∗ SepProp.emp) ∗ EnvHoleB S e (2 * p) (4 * n))) =
      EnvCells S (e.setHalves (2 * p) (rulesRun rs')) := by
  rw [← rec_fill0 S e p n h rs' hn, envHole_eq, sepConj_emp]
  apply SepProp.Entails.antisymm <;> xent

/-- The rules and the fire record by position. -/
theorem split_fire (S : BitVec 64) (e : EnvImg) (p n : Nat) (h2 : 2 * p + 4 * n + 2 ≤ 2 * e.ews.length)
    (hlen : 2 * p + recLen e.ews p n ≤ 2 * e.ews.length) :
    EnvCells S e = (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((RuleCells (e.eb + BitVec.ofNat 64 (8 * p)) (rulesAt e.ews p n) ∗
          FireCells (e.eb + BitVec.ofNat 64 (8 * p + 16 * n)) (fireOf e.ews p n).1) ∗
        (EnvHoleB S e (2 * p) (recLen e.ews p n) ∗
          ConLecheX86.Prove.Store.pointsToWords32
            (e.eb + BitVec.ofNat 64 (8 * p + 16 * n + (8 + 4 * (fireOf e.ews p n).1.lev.length)))
            (fireOf e.ews p n).2.1))) := by
  rw [rec_carve S e p n h2 hlen]
  unfold RecHole
  rw [envHole_eq]
  apply SepProp.Entails.antisymm <;> xent

theorem fill_fire (S : BitVec 64) (e : EnvImg) (p n : Nat) (h2 : 2 * p + 4 * n + 2 ≤ 2 * e.ews.length)
    (hlen : 2 * p + recLen e.ews p n ≤ 2 * e.ews.length) (rs' : List Rule) (fi' : Fire)
    (hn : rs'.length = n) (hlv : fi'.lev.length = (fireOf e.ews p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf e.ews p n).1.pins.length) (hkd : fi'.kind = (fireOf e.ews p n).1.kind) :
    (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((RuleCells (e.eb + BitVec.ofNat 64 (8 * p)) rs' ∗
          FireCells (e.eb + BitVec.ofNat 64 (8 * p + 16 * n)) fi') ∗
        (EnvHoleB S e (2 * p) (recLen e.ews p n) ∗
          ConLecheX86.Prove.Store.pointsToWords32
            (e.eb + BitVec.ofNat 64 (8 * p + 16 * n + (8 + 4 * (fireOf e.ews p n).1.lev.length)))
            (fireOf e.ews p n).2.1))) =
      EnvCells S (e.setHalves (2 * p) (recRun e.ews p n rs' fi')) := by
  rw [← rec_fill S e p n h2 hlen rs' fi' hn hlv hpn hkd]
  unfold RecHole
  rw [envHole_eq]
  apply SepProp.Entails.antisymm <;> xent

end ConLecheX86.Prove.Cap16.RecRegion118
