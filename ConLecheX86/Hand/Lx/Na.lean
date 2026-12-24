import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.Hand.Lx.PoolLemmas

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx

variable {nmOf nmOf' : Handle → Option (List Handle)} {pb : BitVec 64} {pws pws' : List (BitVec 64)}

theorem NaEnt.mono (hm : ∀ nm L, nmOf nm = some L → nmOf' nm = some L) {nm v : BitVec 64} (h : NaEnt nmOf pb pws nm v) : NaEnt nmOf' pb pws nm v := by
  obtain ⟨L, pa, m, h1, h2⟩ := h; exact ⟨L, pa, m, hm _ _ h1, h2⟩

/-- More constants, the old ones as before. -/
theorem NaP.mono (hm : ∀ nm L, nmOf nm = some L → nmOf' nm = some L) (h : NaP nmOf pb pws) : NaP nmOf' pb pws :=
  fun i hi hk => (h i hi hk).mono hm

theorem naP_zero (nmOf : Handle → Option (List Handle)) (pb : BitVec 64) (n : Nat) : NaP nmOf pb (List.replicate n 0#64) :=
  fun i _ hk => absurd (getD_replicate_zero n _) hk

theorem naOK_zero (nmOf : Handle → Option (List Handle)) (lxb : BitVec 64) : NaOK nmOf lxb (List.replicate lxWordsN 0#64) := by
  unfold NaOK poolWs; rw [List.drop_replicate]; exact naP_zero _ _ _

theorem NaOK.mono {lxb : BitVec 64} {ws : List (BitVec 64)} (h : NaOK nmOf lxb ws) (hm : ∀ nm L, nmOf nm = some L → nmOf' nm = some L) : NaOK nmOf' lxb ws := NaP.mono hm h

/-- An entry's sentence in a grown pool. -/
theorem NaEnt.grow (he : PoolExt pws pws') {nm v : BitVec 64} (h : NaEnt nmOf pb pws nm v) : NaEnt nmOf pb pws' nm v := by
  obtain ⟨L, pa, m, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨e1, e2, e3⟩ := namesAt_poolExt he h4
  refine ⟨L, pa, m, h1, h2, h3, e3, e1.trans h5, h6, h7, ?_⟩
  have e := e2
  unfold recNames at e
  rw [e1, h5, show 4 * (pa - 1) / 4 + 1 = pa by omega] at e
  rw [e]; exact h8

/-- **A grown pool**, NA's words as before. -/
theorem NaP.pool (h : NaP nmOf pb pws) (he : PoolExt pws pws') (hw : ∀ j, naOff ≤ j → pws'.getD j 0#64 = pws.getD j 0#64) : NaP nmOf pb pws' := by
  intro i hi hk
  have e1 : naKey pws' i = naKey pws i := hw _ (by omega)
  have e2 : naVal pws' i = naVal pws i := hw _ (by omega)
  rw [e1] at hk ⊢; rw [e2]
  exact (h i hi hk).grow he

/-- Two words of NA written: the pool grew by nothing. -/
theorem poolExt_na (hp : PoolOK pb pws) {i : Nat} (k v : BitVec 64) : PoolExt pws ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) := by
  have hg : ∀ j, j < naOff → ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v).getD j 0#64 = pws.getD j 0#64 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hb : bumpOf ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) = bumpOf pws := by unfold bumpOf; rw [hg 0 (by decide)]
  refine ⟨by rw [List.length_set, List.length_set], Nat.le_of_eq hb.symm, fun c _ hc => ?_⟩
  have hl : bumpOf pws ≤ poolLimit := by
    rcases hp.2.1 with h | h
    · rw [h]; decide
    · exact h.2.1
  unfold u32Of
  rw [hg _ (by simp only [poolLimit] at hl; simp only [naOff]; omega)]

/-- Two words of NA written: the pool is as well formed as it was. -/
theorem poolOK_na (hp : PoolOK pb pws) {i : Nat} (k v : BitVec 64) : PoolOK pb ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) := by
  have hx := poolExt_na hp (i := i) k v
  have hg : ∀ j, j < naOff → ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v).getD j 0#64 = pws.getD j 0#64 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hb : bumpOf ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) = bumpOf pws := by unfold bumpOf; rw [hg 0 (by decide)]
  refine ⟨hx.1.trans hp.1, by rw [hb]; exact hp.2.1, fun j hj => ?_⟩
  have hc : idxCell ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) j = idxCell pws j := by
    unfold idxCell u32Of
    rw [hg _ (by simp only [poolIdxN] at hj; simp only [naOff]; omega)]
  rw [hc]
  exact (hp.2.2 j hj).imp id fun h => (namesAt_poolExt hx h).2.2

/-- **One entry written**: the name and the address of its record. -/
theorem NaP.put (h : NaP nmOf pb pws) (hp : PoolOK pb pws) {i : Nat} {k v : BitVec 64} (he : NaEnt nmOf pb pws k v) :
    NaP nmOf pb ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) := by
  have hx := poolExt_na hp (i := i) k v
  intro j hj hk
  by_cases hij : j = i
  · subst hij
    have hlen : pws.length = 2097152 := hp.1
    have e1 : naKey ((pws.set (naOff + 2 * j) k).set (naOff + 2 * j + 1) v) j = k := by
      unfold naKey
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hlen]; simp only [naOff]; omega)]; rfl
    have e2 : naVal ((pws.set (naOff + 2 * j) k).set (naOff + 2 * j + 1) v) j = v := by
      unfold naVal
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [List.length_set, hlen]; simp only [naOff]; omega)]; rfl
    rw [e1, e2]; exact he.grow hx
  · have e1 : naKey ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) j = naKey pws j := by
      unfold naKey
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    have e2 : naVal ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) j = naVal pws j := by
      unfold naVal
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    rw [e1] at hk ⊢; rw [e2]
    exact (h j hj hk).grow hx

theorem NaEnt.use {nm v : BitVec 64} (h : NaEnt nmOf pb pws nm v) {L ks : List Handle} {n : Nat} (hL : nmOf nm.toNat = some L) (hn : L.take n = ks.take n) :
    ∃ pa, v = pb + BitVec.ofNat 64 (4 * pa) ∧ 1 ≤ pa ∧ RecOK pb pws (bumpOf pws) (4 * (pa - 1)) ∧ (recN pws (4 * (pa - 1)) = n → namesAt pws pa n = ks.take n) := by
  obtain ⟨L', pa, m, h1, h2, h3, h4, h5, -, -, h8⟩ := h
  rw [hL] at h1; cases h1
  exact ⟨pa, h2, h3, h4, fun hr => by rw [← hn, ← hr, h5]; exact h8⟩

end ConLecheX86.Hand.Lx
