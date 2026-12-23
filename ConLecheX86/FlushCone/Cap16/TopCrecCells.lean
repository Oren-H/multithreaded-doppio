import ConLecheX86.FlushCone.Cap16.PartTopValue
import ConLecheX86.FlushCone.Cap16.TopIndCells

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopCrec

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue

variable [XHost]

/-- A half written back with the value it held leaves the ENV cells as they were. -/
theorem envCells_same (S : BitVec 64) (e : EnvImg) (j : Nat) (hj : j < 2 * e.ews.length) :
    EnvCells S (e.setHalves j [(halves e.ews).getD j 0]) = EnvCells S e := by
  rw [← env_fill1 S e j _ hj, env_carve1 S e j hj]
  exact sepConj_comm _ _

/-! ## The end test's read -/

/-- `EnvRest` without the `S_ENV_TOP` word. -/
def EnvRestT (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

theorem envRest_top (S : BitVec 64) (e : EnvImg) :
    EnvRest S e = (((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗ EnvRestT S e) :=
  SepProp.Entails.antisymm (by unfold EnvRest EnvRestT; xent) (by unfold EnvRest EnvRestT; xent)

theorem extract_two (l : List (BitVec 32)) (j : Nat) (h : j + 2 ≤ l.length) :
    l.extract j (j + 2) = [l.getD j 0, l.getD (j + 1) 0] := by
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

end ConLecheX86.Prove.Cap16.TopCrec
