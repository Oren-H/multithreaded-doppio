import ConLecheX86.Prove.Store.MkProjHdr
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.HdrMask5
import ConLecheX86.Hand.F2.FvrHigh

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkProj
open_if_ns ConLecheX86.Prove.Store.MkProj ConLecheX86.Prove.Store ConLecheX86.Prove

/-- The header word of a new proj node stands for the node M1 interns. -/
theorem hdrProj_ok {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {sn i e : Nat}
    (hde : (st.decodeE e).isSome) {dw : BitVec 64} (hdw : dw.toNat % 2 ^ 32 = 0 ↔ st.declOf sn = 0) :
    HdrOK (hdrProj (hdrAt us e) dw) (.e (.proj sn i e)) (hdrOf st (.e (.proj sn i e)))
      (st.resOf (.e (.proj sn i e))) := by
  obtain ⟨ve, hve⟩ := live_of_decodeE hde
  obtain ⟨ente, hente, -⟩ := node?_eq_some hve
  have HE := (har.node e ente hente).1
  have hdh : st.hdrD e = ente.hdr := by unfold Store.hdrD Store.hdr?; rw [hente]; rfl
  have hres : st.resOf (.e (.proj sn i e)) = (st.declOf sn != 0 && st.resBit e) := rfl
  have hhdr : hdrOf st (.e (.proj sn i e)) = ente.hdr := by simp only [hdrOf, hdh]
  rw [hhdr, hres]
  generalize hdrAt us e = we at HE ⊢
  obtain ⟨k, hk, ew⟩ := hdrProj_toNat we dw
  simp only [BitVec.toNat_setWidth] at ew
  have b8 : we.toNat.testBit 8 = ente.hdr.fv := bool_eq_of (by rw [← fld1_iff]; exact HE.fv)
  have b9 : we.toNat.testBit 9 = ente.hdr.lp := bool_eq_of (by rw [← fld1_iff]; exact HE.lp)
  have b10 : we.toNat.testBit 10 = !st.resBit e := bool_eq_of (by
    rw [← fld1_iff, HE.nres]; cases st.resBit e <;> simp)
  have hB8 : (nresB dw).toNat.testBit 8 = false := by
    rcases nresB_cases dw with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> decide
  have hB9 : (nresB dw).toNat.testBit 9 = false := by
    rcases nresB_cases dw with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> decide
  have hB10 : (nresB dw).toNat.testBit 10 = decide (dw.toNat % 2 ^ 32 = 0) := by
    rcases nresB_cases dw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · rw [decide_eq_true h1]; decide
    · rw [decide_eq_false h1]; decide
  have hl : we.toNat % 2 ^ 32 / 65536 % 65536 = ente.hdr.lbr := by rw [← HE.lbr]; unfold fld; omega
  have hl' : ente.hdr.lbr < 65536 := by rw [← HE.lbr]; unfold fld; omega
  rw [hl] at ew
  generalize hO : we.toNat % 2 ^ 32 ||| (nresB dw).toNat = O at ew
  have hOb : ∀ j, j < 32 → O.testBit j = (we.toNat.testBit j || (nresB dw).toNat.testBit j) := by
    intro j hj
    rw [← hO, Nat.testBit_or, Nat.testBit_mod_two_pow]
    simp [hj]
  have bitO : ∀ j, (O / 2 ^ j % 2 = 1) = (O.testBit j = true) := fun j => by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hd' : (st.declOf sn != 0) = !decide (dw.toNat % 2 ^ 32 = 0) := by
    by_cases hz : dw.toNat % 2 ^ 32 = 0
    · simp [hz, hdw.mp hz]
    · have : st.declOf sn ≠ 0 := fun h => hz (hdw.mpr h)
      simp [hz, this]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show fld _ 0 8 = 11
    unfold fld
    rw [ew]
    omega
  · rw [show fld (hdrProj we dw) 8 1 = O / 2 ^ 8 % 2 by unfold fld; rw [ew]; omega, bitO,
      hOb 8 (by decide), b8, hB8, Bool.or_false]
  · rw [show fld (hdrProj we dw) 9 1 = O / 2 ^ 9 % 2 by unfold fld; rw [ew]; omega, bitO,
      hOb 9 (by decide), b9, hB9, Bool.or_false]
  · rw [show fld (hdrProj we dw) 10 1 = O / 2 ^ 10 % 2 by unfold fld; rw [ew]; omega, bitO,
      hOb 10 (by decide), b10, hB10, hd']
    cases st.resBit e <;> cases decide (dw.toNat % 2 ^ 32 = 0) <;> simp
  · show fld _ 16 16 = ente.hdr.lbr
    unfold fld
    rw [ew]
    omega

/-- The header word of a new proj node with the flags mask at bits 8-11 (`0xFFFF0F00`), from the child's header word
`he` and the name's declaration word `dw`. -/
def hdrProj2 (he dw : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (((BitVec.setWidth 32 he &&& 4294905600#32 ||| nresB dw) ||| hcProj (BitVec.setWidth 32 he)) |||
    11#32)

/-- The header in `word_toNat5`'s shape: flags `(y | nres) & 0xF00`, range `y & 0xFFFF0000`. -/
theorem hdrProj2_eq (he dw : BitVec 64) : hdrProj2 he dw =
    BitVec.setWidth 64 ((((BitVec.setWidth 32 he ||| nresB dw) &&& 3840#32 |||
      (BitVec.setWidth 32 he &&& 4294901760#32)) ||| hcProj (BitVec.setWidth 32 he)) ||| 11#32) := by
  unfold hdrProj2
  generalize hcProj (BitVec.setWidth 32 he) = c
  generalize BitVec.setWidth 32 he = y
  have hB : nresB dw &&& 3840#32 = nresB dw := by
    rcases nresB_cases dw with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide
  have hM : (4294905600#32 : BitVec 32) = 3840#32 ||| 4294901760#32 := by decide
  rw [hM, BitVec.and_or_distrib_left, BitVec.and_or_distrib_right, hB]
  ac_rfl

theorem hdrProj2_toNat (he dw : BitVec 64) : ∃ k, k < 16 ∧ (hdrProj2 he dw).toNat =
    11 + 256 * (((BitVec.setWidth 32 he).toNat ||| (nresB dw).toNat) / 2 ^ 8 % 2 ^ 4) + 4096 * k +
      65536 * ((BitVec.setWidth 32 he).toNat / 65536 % 65536) := by
  obtain ⟨k, hk, ec⟩ := hcProj_toNat (BitVec.setWidth 32 he)
  refine ⟨k, hk, ?_⟩
  rw [hdrProj2_eq]
  have hM : (4294901760#32).toNat = 4294901760 := by decide
  exact ConLecheX86.Hand.F2.HdrMask5.word_toNat5 _ _ _ _ 11#32 (by rw [BitVec.toNat_and, hM, and_M])
    (Nat.mod_lt _ (by decide)) ec hk (by decide)

/-- The header word fits in the low half (the miss block puts `hash32` in the high half). -/
theorem hdrProj2_lt (he dw : BitVec 64) : (hdrProj2 he dw).toNat < 2 ^ 32 := by
  obtain ⟨k, hk, e⟩ := hdrProj2_toNat he dw
  have h1 : ((BitVec.setWidth 32 he).toNat ||| (nresB dw).toNat) / 2 ^ 8 % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  have h2 : (BitVec.setWidth 32 he).toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
  omega

/-- The header word of a new proj node (flags mask at bits 8-11) stands for the node M1 interns. -/
theorem hdrProj2_ok {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {sn i e : Nat}
    (hde : (st.decodeE e).isSome) {dw : BitVec 64} (hdw : dw.toNat % 2 ^ 32 = 0 ↔ st.declOf sn = 0) :
    HdrOK (hdrProj2 (hdrAt us e) dw) (.e (.proj sn i e)) (hdrOf st (.e (.proj sn i e)))
      (st.resOf (.e (.proj sn i e))) := by
  obtain ⟨ve, hve⟩ := live_of_decodeE hde
  obtain ⟨ente, hente, -⟩ := node?_eq_some hve
  have HE := (har.node e ente hente).1
  have hdh : st.hdrD e = ente.hdr := by unfold Store.hdrD Store.hdr?; rw [hente]; rfl
  have hres : st.resOf (.e (.proj sn i e)) = (st.declOf sn != 0 && st.resBit e) := rfl
  have hhdr : hdrOf st (.e (.proj sn i e)) = ente.hdr := by simp only [hdrOf, hdh]
  rw [hhdr, hres]
  generalize hdrAt us e = we at HE ⊢
  obtain ⟨k, hk, ew⟩ := hdrProj2_toNat we dw
  simp only [BitVec.toNat_setWidth] at ew
  have b8 : we.toNat.testBit 8 = ente.hdr.fv := bool_eq_of (by rw [← fld1_iff]; exact HE.fv)
  have b9 : we.toNat.testBit 9 = ente.hdr.lp := bool_eq_of (by rw [← fld1_iff]; exact HE.lp)
  have b10 : we.toNat.testBit 10 = !st.resBit e := bool_eq_of (by
    rw [← fld1_iff, HE.nres]; cases st.resBit e <;> simp)
  have hB8 : (nresB dw).toNat.testBit 8 = false := by
    rcases nresB_cases dw with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> decide
  have hB9 : (nresB dw).toNat.testBit 9 = false := by
    rcases nresB_cases dw with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> decide
  have hB10 : (nresB dw).toNat.testBit 10 = decide (dw.toNat % 2 ^ 32 = 0) := by
    rcases nresB_cases dw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · rw [decide_eq_true h1]; decide
    · rw [decide_eq_false h1]; decide
  have hl : we.toNat % 2 ^ 32 / 65536 % 65536 = ente.hdr.lbr := by rw [← HE.lbr]; unfold fld; omega
  have hl' : ente.hdr.lbr < 65536 := by rw [← HE.lbr]; unfold fld; omega
  rw [hl] at ew
  generalize hO : we.toNat % 2 ^ 32 ||| (nresB dw).toNat = O at ew
  have hOb : ∀ j, j < 32 → O.testBit j = (we.toNat.testBit j || (nresB dw).toNat.testBit j) := by
    intro j hj
    rw [← hO, Nat.testBit_or, Nat.testBit_mod_two_pow]
    simp [hj]
  have bitO : ∀ j, (O / 2 ^ j % 2 = 1) = (O.testBit j = true) := fun j => by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hd' : (st.declOf sn != 0) = !decide (dw.toNat % 2 ^ 32 = 0) := by
    by_cases hz : dw.toNat % 2 ^ 32 = 0
    · simp [hz, hdw.mp hz]
    · have : st.declOf sn ≠ 0 := fun h => hz (hdw.mpr h)
      simp [hz, this]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show fld _ 0 8 = 11
    unfold fld
    rw [ew]
    omega
  · rw [show fld (hdrProj2 we dw) 8 1 = O / 2 ^ 8 % 2 by unfold fld; rw [ew]; omega, bitO,
      hOb 8 (by decide), b8, hB8, Bool.or_false]
  · rw [show fld (hdrProj2 we dw) 9 1 = O / 2 ^ 9 % 2 by unfold fld; rw [ew]; omega, bitO,
      hOb 9 (by decide), b9, hB9, Bool.or_false]
  · rw [show fld (hdrProj2 we dw) 10 1 = O / 2 ^ 10 % 2 by unfold fld; rw [ew]; omega, bitO,
      hOb 10 (by decide), b10, hB10, hd']
    cases st.resBit e <;> cases decide (dw.toNat % 2 ^ 32 = 0) <;> simp
  · show fld _ 16 16 = ente.hdr.lbr
    unfold fld
    rw [ew]
    omega

/-- **Bit 11 of a new proj node's header word is its child's bit 11** (`FvrW` of the node). -/
theorem hdrProj2_fvr (us : List (BitVec 32)) {sn i : Nat} (e : Nat) (dw : BitVec 64) :
    FvrW (hdrProj2 (hdrAt us e) dw) us (.e (.proj sn i e)) := by
  obtain ⟨k, hk, ew⟩ := hdrProj2_toNat (hdrAt us e) dw
  have hg : ((BitVec.setWidth 32 (hdrAt us e)).toNat ||| (nresB dw).toNat) / 2 ^ 8 % 2 ^ 4 < 16 :=
    Nat.mod_lt _ (by decide)
  have hB11 : decide ((nresB dw).toNat / 2 ^ 11 % 2 = 1) = false := by
    rcases nresB_cases dw with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> decide
  show decide (fld _ 11 1 = 1) = bit11 us e
  rw [ConLecheX86.Hand.F2.HdrMask5.fld11_of_toNat ew (by decide) hg, ConLecheX86.Hand.F2.HdrMask5.flags5_bit3,
    ConLecheX86.Hand.F2.HdrMask5.testBit11_or, hB11, Bool.or_false, setWidth_hdrAt]
  simp only [bit11, hdrAt, ConLecheX86.Hand.F2.HdrMask5.fld11_setWidth]

end ConLecheX86.F2.Prove.Store.MkProj
