import ConLecheX86.Hand.Prove.F5c.ILPXTop2Cuts
import ConLecheX86.Hand.Lx.Na

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)
open ConLecheX86.Hand.Lx

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

/-- The number of a name's entry. -/
def naIx (r : BitVec 64) : Nat := r.toNat % 32768 / 8

theorem naIx_lt (r : BitVec 64) : naIx r < 4096 := by unfold naIx; lia

/-- The text's byte offset of the entry. -/
theorem na_off (r : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (r + r) &&& 65520#32)).toNat = 16 * naIx r := by
  have e : (BitVec.setWidth 32 (r + r) &&& 65520#32).toNat = (BitVec.setWidth 32 (r + r)).toNat / 2 ^ 4 % 2 ^ 12 * 2 ^ 4 := by
    rw [BitVec.toNat_and, show (65520#32).toNat = (2 ^ 12 - 1) <<< 4 by decide, ConLecheX86.Prove.Store.and_mask]
  have := r.isLt
  rw [BitVec.toNat_setWidth, e, BitVec.toNat_setWidth, BitVec.toNat_add]
  unfold naIx
  lia

theorem na_key_ea {S lxb o : BitVec 64} {i : Nat} (h : lxb = S + oLxTab) (ho : o.toNat = 16 * i) (hi : i < 4096) :
    (S + o + 335478784#64 - poolBase lxb).toNat = 8 * (naOff + 2 * i) := by
  have e : S + o + 335478784#64 - poolBase lxb = o + 16711680#64 := by
    subst h; unfold poolBase; simp only [oLxTab, poolBytes]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_add, ho, BitVec.toNat_ofNat]; simp only [naOff]; lia

theorem na_val_ea {S lxb o : BitVec 64} {i : Nat} (h : lxb = S + oLxTab) (ho : o.toNat = 16 * i) (hi : i < 4096) :
    (S + o + 335478792#64 - poolBase lxb).toNat = 8 * (naOff + 2 * i + 1) := by
  have e : S + o + 335478792#64 - poolBase lxb = o + 16711688#64 := by
    subst h; unfold poolBase; simp only [oLxTab, poolBytes]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_add, ho, BitVec.toNat_ofNat]; simp only [naOff]; lia

/-- A whole word of a word list. -/
theorem rdNa {P F : SepProp} {B ea : BitVec 64} {W : List (BitVec 64)} {j : Nat} (h : P ⊢ (B ↦₆₄* W) ∗ F) (hea : (ea - B).toNat = 8 * j) (hj : j < W.length) :
    MemRd (Satisfies P) ea .W64 (W.getD j 0#64) := by
  have hr := ConLecheX86.Prove.Store.MemRd.of_words64_in h hea (by lia) (by lia)
  rwa [Nat.mul_div_cancel_left _ (by decide)] at hr

/-- A whole word of a word list written. -/
theorem wrNa {P F : SepProp} {B ea : BitVec 64} {W : List (BitVec 64)} {j : Nat} {v : BitVec 64} (h : P ⊢ (B ↦₆₄* W) ∗ F) (hea : (ea - B).toNat = 8 * j) (hj : j < W.length) :
    MemWr (Satisfies P) ea .W64 v (Satisfies ((B ↦₆₄* W.set j v) ∗ F)) := by
  have hr := ConLecheX86.Prove.Store.MemWr.of_words64_in (v := v) h hea (by lia) (by lia)
  rwa [Nat.mul_div_cancel_left _ (by decide)] at hr

variable {nmOf : Handle → Option (List Handle)} {pb : BitVec 64} {pws pws0 : List (BitVec 64)}

/-- **NA answers**: the entry of the call's name, whose record has the call's count. -/
theorem na_hit (hp : PoolOK pb pws) {nm v : BitVec 64} (h : NaEnt nmOf pb pws nm v) {L ks : List Handle} {n : Nat} (hL : nmOf nm.toNat = some L) (hn : L.take n = ks.take n) :
    ∃ pa, v = pb + BitVec.ofNat 64 (4 * pa) ∧ 1 ≤ pa ∧ 4 * pa ≤ poolLimit ∧ (recN pws (4 * (pa - 1)) = n → PoolGot pb pws pws n (ks.take n) pa) := by
  obtain ⟨pa, h1, h2, h3, h4⟩ := h.use hL hn
  have hb : bumpOf pws ≤ poolLimit := by
    rcases hp.2.1 with h | h
    · rw [h]; decide
    · exact h.2.1
  have h5 := h3.2.2.1
  exact ⟨pa, h1, h2, by lia, fun hr => ⟨poolExt_refl _, hp, h2, h3, hr, h4 hr⟩⟩

/-- NA's words written: the pool is well formed as before. -/
theorem poolOK_na (hp : PoolOK pb pws) {i : Nat} (k v : BitVec 64) : PoolOK pb ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) := by
  have hx := poolExt_na hp (i := i) k v
  have hg : ∀ j, j < naOff → ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v).getD j 0#64 = pws.getD j 0#64 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), List.getElem?_set_ne (by lia)]
  have hb : bumpOf ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) = bumpOf pws := by unfold bumpOf; rw [hg 0 (by decide)]
  refine ⟨hx.1.trans hp.1, by rw [hb]; exact hp.2.1, fun c hc => ?_⟩
  have e : idxCell ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) c = idxCell pws c := by
    unfold idxCell u32Of
    rw [hg _ (by simp only [poolIdxN] at hc; simp only [naOff]; lia)]
  rw [e]
  rcases hp.2.2 c hc with h | h
  · exact .inl h
  · exact .inr (namesAt_poolExt hx h).2.2

/-- **The note**: the entry of the call's name written behind the pool intern. -/
theorem na_note {n pa i : Nat} {ks L : List Handle} {k v : BitVec 64} (hgot : PoolGot pb pws0 pws n (ks.take n) pa) (hna : NaP nmOf pb pws)
    (hL : nmOf k.toNat = some L) (hn1 : 1 ≤ n) (hnL : n ≤ L.length) (hn : L.take n = ks.take n) (hv : v = pb + BitVec.ofNat 64 (4 * pa)) :
    PoolGot pb pws0 ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) n (ks.take n) pa ∧ NaP nmOf pb ((pws.set (naOff + 2 * i) k).set (naOff + 2 * i + 1) v) := by
  obtain ⟨hx, hp, hpa, hr, hrn, hnm⟩ := hgot
  have hx' := poolExt_na hp (i := i) k v
  have hent : NaEnt nmOf pb pws k v := ⟨L, pa, n, hL, hv, hpa, hr, hrn, hn1, hnL, hnm.trans hn.symm⟩
  obtain ⟨e1, e2, e3⟩ := namesAt_poolExt hx' hr
  refine ⟨⟨poolExt_trans hx hx', poolOK_na hp k v, hpa, e3, e1.trans hrn, ?_⟩, hna.put hp hent⟩
  have e := e2
  unfold recNames at e
  rw [e1, hrn, show 4 * (pa - 1) / 4 + 1 = pa by lia] at e
  rw [e]; exact hnm

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
