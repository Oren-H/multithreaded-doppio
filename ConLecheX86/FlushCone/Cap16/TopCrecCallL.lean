import ConLecheX86.FlushCone.Cap16.TopCrecCells
import ConLecheX86.FlushCone.Cap16.TopCrecList
import ConLecheX86.FlushCone.Cap16.TopIndStep

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At ListAt listWords)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopCrec

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue

variable [XHost]

theorem setHalves_cons_self (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32)) (hj : j < 2 * ws.length) :
    setHalves ws j ((halves ws).getD j 0 :: vs) = setHalves ws (j + 1) vs := by
  unfold setHalves
  have hl := length_halves ws
  have ht : (halves ws).take (j + 1) = (halves ws).take j ++ [(halves ws).getD j 0] := by
    rw [List.take_succ, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some, Option.toList_some]
  rw [ht, List.length_cons, show j + (vs.length + 1) = j + 1 + vs.length by omega]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem envImg_setHalves_cons_self (e : EnvImg) (j : Nat) (vs : List (BitVec 32)) (hj : j < 2 * e.ews.length) :
    e.setHalves j ((halves e.ews).getD j 0 :: vs) = e.setHalves (j + 1) vs := by
  unfold EnvImg.setHalves
  rw [setHalves_cons_self _ _ _ hj]

/-- `EnvRest` without the `S_ENV_BASE` word. -/
def EnvRestB (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

theorem envRest_base (S : BitVec 64) (e : EnvImg) :
    EnvRest S e = (((S + 1248#64) ↦₆₄ e.eb) ∗ EnvRestB S e) :=
  SepProp.Entails.antisymm (by unfold EnvRest EnvRestB; xent) (by unfold EnvRest EnvRestB; xent)

/-- The handles of the list at `off`, as many as its count half says. -/
theorem listHs_length (ws : List (BitVec 64)) (off : Nat) (hj : 2 * off + 1 + u32At ws off 0 ≤ 2 * ws.length) :
    (TopInd.listHs ws off).length = u32At ws off 0 := by
  have hl := length_halves ws
  simp only [TopInd.listHs, List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

theorem count_half (ws : List (BitVec 64)) (off : Nat) :
    BitVec.ofNat 32 (u32At ws off 0) = (halves ws).getD (2 * off) 0 := by
  rw [u32At_halves, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## What the registers read, as the model reads it -/

theorem fld_lo8 (a b : BitVec 32) : ConLecheX86.Prove.Store.fld (b ++ a) 0 8 = a.toNat % 2 ^ 8 := by
  unfold ConLecheX86.Prove.Store.fld; rw [append_toNat]; have := a.isLt
  simp only [Nat.pow_zero, Nat.div_one]; omega

/-- The kind byte, as `movzbl 0(%rbx)` reads it: the low byte of half `2 o`. -/
theorem kind_half (ws : List (BitVec 64)) (o : Nat) :
    kindOf ws o = ((halves ws).getD (2 * o) 0).toNat % 2 ^ 8 := by
  unfold kindOf; rw [getD_halves ws o, fld_lo8]

/-- The size word, as `movl 4(%rbx)` reads it: half `2 o + 1`. -/
theorem size_half (ws : List (BitVec 64)) (o : Nat) :
    crecSize ws o = ((halves ws).getD (2 * o + 1) 0).toNat := by
  unfold crecSize; rw [getD_halves ws o, TopValue.fld_hi]

theorem listHs_map {ws : List (BitVec 64)} {lim p : Nat} {hs : List Nat} (hl : ListAt ws lim p hs)
    (hlim : lim ≤ ws.length) : (TopInd.listHs ws p).map (·.toNat) = hs := by
  obtain ⟨h1, h2, h3⟩ := hl
  have hL := length_halves ws
  have hj : 2 * p + 1 + hs.length ≤ 2 * ws.length := by unfold listWords at h1; omega
  have hn := listHs_length ws p (by rw [h2]; exact hj)
  apply List.ext_getElem
  · rw [List.length_map, hn, h2]
  · intro i h1' h2'
    rw [List.getElem_map, ← h3 i h2', u32At_halves]
    simp only [TopInd.listHs, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 2
    omega

theorem type_hdr (ws : List (BitVec 64)) (o : Nat) (h' : BitVec 32) (hj : loJ o 2 + 1 ≤ 2 * ws.length)
    (q : Nat) (hq : q < o + 2) : (setHalves ws (loJ o 2) [h']).getD q 0 = ws.getD q 0 := by
  refine getD_setHalves_out _ _ _ (by simpa using hj) q ?_
  unfold loJ; simp only [List.length_cons, List.length_nil]; omega

end ConLecheX86.Prove.Cap16.TopCrec
