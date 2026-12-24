import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.Hand.Lx.PoolLemmas

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx

/-! ## Slots -/

/-- A slot past the table's `2^20` entries has KS 0. -/
theorem lxKS_of_ge {tws : List (BitVec 64)} {j : Nat} (hl : tws.length = lxTblWordsN) (hj : 2 ^ 20 ≤ j) :
    lxKS tws j = 0#32 := by
  have hl' : tws.length = 2097152 := hl
  unfold lxKS lxW
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hl']; omega)]
  rfl

/-- A slot's count is the count of its pool record. -/
theorem slotN_eq_recN (pb : BitVec 64) (tws pws : List (BitVec 64)) (j : Nat) :
    slotN pb tws pws j = recN pws (4 * (slotPa pb tws j - 1)) := by
  unfold slotN recN
  congr 1
  omega

/-- A slot's names are the names of its pool record. -/
theorem namesAt_slot_eq_recNames (pb : BitVec 64) (tws pws : List (BitVec 64)) (j : Nat)
    (hpa : 1 ≤ slotPa pb tws j) :
    namesAt pws (slotPa pb tws j) (slotN pb tws pws j) = recNames pws (4 * (slotPa pb tws j - 1)) := by
  unfold recNames
  rw [slotN_eq_recN]
  congr 1
  omega

theorem slot_poolExt {st : Store} {pb : BitVec 64} {tws pws pws' : List (BitVec 64)} {j : Nat}
    (hsh : LxShape st pb tws pws) (he : PoolExt pws pws') (hj : j < 2 ^ 20) (hks : lxKS tws j ≠ 0#32) :
    slotN pb tws pws' j = slotN pb tws pws j ∧
      namesAt pws' (slotPa pb tws j) (slotN pb tws pws j) = namesAt pws (slotPa pb tws j) (slotN pb tws pws j) ∧
      RecOK pb pws' (bumpOf pws') (4 * (slotPa pb tws j - 1)) := by
  have h := hsh.2 j hj hks
  dsimp only at h
  obtain ⟨_, hpa, hrec, _⟩ := h
  obtain ⟨hn, hnm, hr'⟩ := namesAt_poolExt he hrec
  have hsn : slotN pb tws pws' j = slotN pb tws pws j := by
    rw [slotN_eq_recN, slotN_eq_recN, hn]
  refine ⟨hsn, ?_, hr'⟩
  have h1 := namesAt_slot_eq_recNames pb tws pws' j hpa
  have h2 := namesAt_slot_eq_recNames pb tws pws j hpa
  rw [hsn] at h1
  rw [h1, h2, hnm]

/-! ## The image and the shape in a grown pool -/

/-- A grown pool leaves LX's image unchanged. -/
theorem lxImg_poolExt {st : Store} {pb : BitVec 64} {tws pws pws' : List (BitVec 64)}
    (hsh : LxShape st pb tws pws) (he : PoolExt pws pws') : lxImg pb tws pws' = lxImg pb tws pws := by
  funext j
  unfold lxImg slotImg
  by_cases hks : lxKS tws j = 0#32
  · rw [ite_eq_left hks, ite_eq_left hks]
  · have hj : j < 2 ^ 20 := by
      apply Nat.lt_of_not_le
      intro hge
      exact hks (lxKS_of_ge hsh.1 hge)
    obtain ⟨hn, hnm, _⟩ := slot_poolExt hsh he hj hks
    rw [ite_eq_right hks, ite_eq_right hks, hn, hnm]

/-- A grown pool keeps the table's shape. -/
theorem LxShape_poolExt {st : Store} {pb : BitVec 64} {tws pws pws' : List (BitVec 64)}
    (hsh : LxShape st pb tws pws) (he : PoolExt pws pws') : LxShape st pb tws pws' := by
  have hsh' := hsh
  unfold LxShape at hsh' ⊢
  refine ⟨hsh'.1, fun j hj hks => ?_⟩
  have h := hsh'.2 j hj hks
  obtain ⟨hn, _, hr'⟩ := slot_poolExt hsh he hj hks
  dsimp only at h ⊢
  rw [hn]
  obtain ⟨h1, h2, _, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, hr', h4, h5, h6, h7⟩

/-! ## The zero window -/

theorem tblWs_replicate_zero : tblWs (List.replicate lxWordsN 0#64) = List.replicate lxTblWordsN 0#64 := by
  unfold tblWs
  rw [List.take_replicate] <;> rfl

theorem poolWs_replicate_zero : poolWs (List.replicate lxWordsN 0#64) = List.replicate poolWordsN 0#64 := by
  unfold poolWs
  rw [List.drop_replicate] <;> rfl

/-- Every slot of a zero table has KS 0. -/
theorem lxKS_replicate_zero (n j : Nat) : lxKS (List.replicate n 0#64) j = 0#32 := by
  unfold lxKS lxW
  rw [getD_replicate_zero]
  rfl

/-- The zero window satisfies the LX invariant: no live slot, the zero pool. -/
theorem lxOK_zero (st : Store) (lxb : BitVec 64) : LxOK st lxb (List.replicate lxWordsN 0#64) := by
  unfold LxOK LxShape
  rw [tblWs_replicate_zero, poolWs_replicate_zero]
  refine ⟨List.length_replicate, ⟨List.length_replicate, fun j _ hks => absurd (lxKS_replicate_zero _ j) hks⟩,
    poolOK_zero _, fun j e he => ?_⟩
  unfold lxImg slotImg at he
  rw [ite_eq_left (lxKS_replicate_zero _ j)] at he
  cases he

/-! ## The invariant with a grown pool -/

/-- The LX invariant survives replacing the pool's words by a grown, well-formed pool of the same length. -/
theorem LxOK_poolExt {st : Store} {lxb : BitVec 64} {ws pws' : List (BitVec 64)} (hok : LxOK st lxb ws)
    (he : PoolExt (poolWs ws) pws') (hp : PoolOK (poolBase lxb) pws') (hl : pws'.length = poolWordsN) :
    LxOK st lxb (tblWs ws ++ pws') := by
  obtain ⟨hlen, hsh, _, hent⟩ := hok
  have htl : (tblWs ws).length = lxTblWordsN := tblWs_length hlen
  have ht : tblWs (tblWs ws ++ pws') = tblWs ws := List.take_left' htl
  have hpw : poolWs (tblWs ws ++ pws') = pws' := List.drop_left' htl
  unfold LxOK
  rw [ht, hpw, lxImg_poolExt hsh he]
  refine ⟨?_, LxShape_poolExt hsh he, hp, hent⟩
  rw [List.length_append, htl, hl] <;> rfl

end ConLecheX86.Hand.Lx
