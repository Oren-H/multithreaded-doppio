import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F7.KZero
import ConLecheX86.Prove.F7.FormerSortLoop
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.FnzBase

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any)

/-! ## A found CREC as four cells -/

/-- The words of a word list around the four words `o .. o+3` of a CREC. -/
def CRest (base : BitVec 64) (ws : List (BitVec 64)) (o : Nat) : SepProp :=
  (base ↦₆₄* ws.take o) ∗ ((base + BitVec.ofNat 64 (8 * (o + 4))) ↦₆₄* ws.drop (o + 4))

theorem crec_cells (base : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (h : o + 4 ≤ ws.length) :
    (base ↦₆₄* ws) =
      ((base + BitVec.ofNat 64 (8 * o)) ↦₆₄ ws.getD o 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 8#64) ↦₆₄ ws.getD (o + 1) 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 16#64) ↦₆₄ ws.getD (o + 2) 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 24#64) ↦₆₄ ws.getD (o + 3) 0#64) ∗ CRest base ws o := by
  have e4 : (ws.drop o).take 4 = [ws.getD o 0#64, ws.getD (o + 1) 0#64, ws.getD (o + 2) 0#64,
      ws.getD (o + 3) 0#64] := by
    rw [List.drop_eq_getElem_cons (by omega : o < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 + 1 < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 + 1 + 1 < ws.length)]
    simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : o < ws.length), List.getElem?_eq_getElem (by omega : o + 1 < ws.length),
      List.getElem?_eq_getElem (by omega : o + 2 < ws.length),
      List.getElem?_eq_getElem (by omega : o + 3 < ws.length), Option.getD_some]
  have hsplit : ws = ws.take o ++ ((ws.drop o).take 4 ++ ws.drop (o + 4)) := by
    rw [show List.drop (o + 4) ws = List.drop 4 (List.drop o ws) by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  rw [WordList.words_append, WordList.words_append, e4, List.length_take, Nat.min_eq_left (by omega),
    pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil,
    SepProp.sepConj_emp]
  have a8 : base + BitVec.ofNat 64 (8 * o) + 8#64 + 8#64 = base + BitVec.ofNat 64 (8 * o) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have a16 : base + BitVec.ofNat 64 (8 * o) + 16#64 + 8#64 = base + BitVec.ofNat 64 (8 * o) + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  have e5 : base + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * [ws.getD o 0#64, ws.getD (o + 1) 0#64,
      ws.getD (o + 2) 0#64, ws.getD (o + 3) 0#64].length) = base + BitVec.ofNat 64 (8 * (o + 4)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  rw [a8, a16, e5]
  simp only [CRest]
  ac_rfl

/-- The environment's eight state words. -/
def EnvState (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

/-! ## An L_LIST node of the store -/

end ConLecheX86.Prove.F7.FnzBase
