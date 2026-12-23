import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tbl.CtModel
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.F11.Tbl.CheckTablesAux

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Tbl

/-! ## The model's runs -/

theorem allM_cons_true {α : Type} {p : α → RM Bool} {a : α} {l : List α} {σ σ' : RState}
    (h : p a σ = .ok (true, σ')) : (a :: l).allM p σ = l.allM p σ' := by
  show (p a >>= fun x => match x with | true => l.allM p | false => pure false) σ = _
  rw [RM.bind_ok h]

theorem allM_nil {α : Type} {p : α → RM Bool} {σ : RState} : ([] : List α).allM p σ = .ok (true, σ) := rfl

theorem hlb_run {d w : Nat} {e : Handle} {σ : RState} {v : Bool} (hw : w ≠ 0)
    (h : looseBVarInS σ.store w e d = some v) : hasLooseBVarInH d w e σ = .ok (v, σ) := by
  simp only [hasLooseBVarInH, hw, ite_false, Red.readS]
  rw [RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  simp only [h]
  rfl

/-! ## The u32 view of a table's words -/

theorem halves_getD (ws : List (BitVec 64)) (i : Nat) : (halves ws).getD i 0#32 = u32At ws i := by
  induction ws generalizing i with
  | nil => simp [halves, u32At, lo32, hi32]
  | cons w ws ih =>
    rcases i with _ | _ | i
    · simp only [halves, List.getD_cons_zero, u32At, lo32]
      simp
      apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
    · simp only [halves, List.getD_cons_succ, List.getD_cons_zero, u32At, hi32]
      simp
      apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    · simp only [halves, List.getD_cons_succ]
      rw [ih]
      unfold u32At
      rw [show (i + 2) % 2 = i % 2 by omega, show (i + 2) / 2 = i / 2 + 1 by omega]
      simp [lo32, hi32]

theorem tq_split (q : BitVec 64) (ws : List (BitVec 64)) (o L : Nat) (h : o + L ≤ ws.length) :
    (q ↦₆₄* ws) = (q ↦₆₄* ws.take o) ∗
      X86WP.Heap.pointsToWords32 (q + BitVec.ofNat 64 (8 * o)) (halves ((ws.drop o).take L)) ∗
      ((q + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * L)) ↦₆₄* ws.drop (o + L)) := by
  have e : ws.take o ++ ((ws.drop o).take L ++ (ws.drop o).drop L) = ws := by
    rw [List.take_append_drop, List.take_append_drop]
  have hd : (ws.drop o).drop L = ws.drop (o + L) := by rw [List.drop_drop]
  have l1 : (ws.take o).length = o := by rw [List.length_take]; omega
  have l2 : ((ws.drop o).take L).length = L := by rw [List.length_take, List.length_drop]; omega
  calc (q ↦₆₄* ws) = (q ↦₆₄* (ws.take o ++ ((ws.drop o).take L ++ (ws.drop o).drop L))) := by rw [e]
    _ = _ := by
      rw [WordList.words_append, WordList.words_append, l1, l2, hd,
        words_halves (q + BitVec.ofNat 64 (8 * o)) ((ws.drop o).take L)]

/-! ## The flag cell -/

theorem lo_putW (x : BitVec 64) (v : BitVec 32) :
    ((putW x 0 .W32 v) >>> 0).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, toNat_putW _ _ _ _ (by decide)]
  have := v.isLt
  simp only [Width.bytes, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.mod_one, Nat.mul_one]
  omega

theorem and_ne {x y : BitVec 32} (h : x &&& y ≠ 0#32) : x ≠ 0#32 ∧ y ≠ 0#32 := by
  constructor
  · intro hx; apply h; rw [hx]; simp
  · intro hy; apply h; rw [hy]; simp

end ConLecheX86.Prove.F11.Tbl.CheckTablesAux
