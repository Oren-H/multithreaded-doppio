import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Store.BinLemmas
import ConLecheX86.Hand.F2.HdrMask5

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.F2.HdrBin5

def hdrBin5 (tag x y : BitVec 32) : BitVec 32 :=
  let p := if y &&& 4294901760#32 = 4294901760#32 then y &&& 4294901760#32
    else if BitVec.ult (y &&& 4294901760#32) 65536#32 = true then y &&& 4294901760#32
    else (y &&& 4294901760#32) - 65536#32
  let r := if BitVec.ult p (x &&& 4294901760#32) = true then x &&& 4294901760#32 else p
  let c := (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32) +
    4096#32
  let c' := if (61440#32).ult c = true then 61440#32 else c
  (((x ||| y) &&& 3840#32 ||| r) ||| c') ||| tag

theorem hdrBin5_eq (tag x y : BitVec 32) :
    hdrBin5 tag x y = (((x ||| y) &&& 3840#32 ||| hdrRB x y) ||| hdrC x y) ||| tag := rfl

theorem max_lt (x y : BitVec 32) :
    max (x.toNat / 65536 % 65536) (lbrPred (y.toNat / 65536 % 65536)) < 65536 := by
  have h1 : x.toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have h2 := lbrPred_lt (Nat.mod_lt (y.toNat / 65536) (by decide : 0 < 65536))
  rw [Nat.max_def]; split <;> omega

/-- The header unit as a sum of its fields. -/
theorem hdrBin5_toNat (tag : BitVec 32) (htg : tag.toNat < 256) (x y : BitVec 32) : ∃ k, k < 16 ∧
    ((hdrBin5 tag x y).setWidth 64).toNat = tag.toNat + 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4) +
      4096 * k + 65536 * max (x.toNat / 65536 % 65536) (lbrPred (y.toNat / 65536 % 65536)) := by
  obtain ⟨k, hk, ec⟩ := hdrC_toNat x y
  refine ⟨k, hk, ?_⟩
  rw [hdrBin5_eq]
  exact HdrMask5.word_toNat5 _ _ _ _ _ (hdrRB_toNat _ _) (max_lt x y) ec hk htg

theorem toNat_sw64 (u : BitVec 32) : (u.setWidth 64).toNat = u.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le u.isLt (by decide))

theorem hdrBin5_ok {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {x y : Nat}
    (hx : (st.decodeE x).isSome) (hy : (st.decodeE y).isSome) (v : Node) (tag : BitVec 32) (htg : tag.toNat < 8)
    (htag : tagOf v = tag.toNat)
    (hhdr : hdrOf st v =
      { lbr := max (st.hdrD x).lbr (lbrPred (st.hdrD y).lbr), fv := (st.hdrD x).fv || (st.hdrD y).fv,
        lp := (st.hdrD x).lp || (st.hdrD y).lp })
    (hres : st.resOf v = (st.resBit x && st.resBit y)) :
    HdrOK ((hdrBin5 tag (us.getD x 0) (us.getD y 0)).setWidth 64) v (hdrOf st v) (st.resOf v) := by
  obtain ⟨vf, hvf⟩ := live_of_decodeE hx
  obtain ⟨entf, hentf, -⟩ := node?_eq_some hvf
  obtain ⟨va, hva⟩ := live_of_decodeE hy
  obtain ⟨enta, henta, -⟩ := node?_eq_some hva
  have HF := (har.node x entf hentf).1
  have HA := (har.node y enta henta).1
  have hdf : st.hdrD x = entf.hdr := by unfold Store.hdrD Store.hdr?; rw [hentf]; rfl
  have hda : st.hdrD y = enta.hdr := by unfold Store.hdrD Store.hdr?; rw [henta]; rfl
  rw [hhdr, hres, hdf, hda]
  unfold hdrAt at HF HA
  generalize us.getD x 0 = ux at HF ⊢
  generalize us.getD y 0 = uy at HA ⊢
  obtain ⟨k, hk, e⟩ := hdrBin5_toNat tag (by omega) ux uy
  have tx := toNat_sw64 ux
  have ty := toNat_sw64 uy
  have bf8 : ux.toNat.testBit 8 = entf.hdr.fv := bool_eq_of (by rw [← tx, ← fld1_iff]; exact HF.fv)
  have ba8 : uy.toNat.testBit 8 = enta.hdr.fv := bool_eq_of (by rw [← ty, ← fld1_iff]; exact HA.fv)
  have bf9 : ux.toNat.testBit 9 = entf.hdr.lp := bool_eq_of (by rw [← tx, ← fld1_iff]; exact HF.lp)
  have ba9 : uy.toNat.testBit 9 = enta.hdr.lp := bool_eq_of (by rw [← ty, ← fld1_iff]; exact HA.lp)
  have bf10 : ux.toNat.testBit 10 = !st.resBit x := bool_eq_of (by
    rw [← tx, ← fld1_iff, HF.nres]; cases st.resBit x <;> simp)
  have ba10 : uy.toNat.testBit 10 = !st.resBit y := bool_eq_of (by
    rw [← ty, ← fld1_iff, HA.nres]; cases st.resBit y <;> simp)
  have hlf : ux.toNat / 65536 % 65536 = entf.hdr.lbr := by
    rw [← HF.lbr]; unfold fld; rw [tx]
  have hla : uy.toNat / 65536 % 65536 = enta.hdr.lbr := by
    rw [← HA.lbr]; unfold fld; rw [ty]
  have hmx : max entf.hdr.lbr (lbrPred enta.hdr.lbr) < 65536 := by
    have := max_lt ux uy
    rw [hlf, hla] at this
    exact this
  rw [hlf, hla] at e
  generalize hO : ux.toNat ||| uy.toNat = O at e
  have hOb : ∀ j, O.testBit j = (ux.toNat.testBit j || uy.toNat.testBit j) := by
    intro j
    rw [← hO, Nat.testBit_or]
  have bitO : ∀ j, (O / 2 ^ j % 2 = 1) = (O.testBit j = true) := fun j => by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  generalize hM : max entf.hdr.lbr (lbrPred enta.hdr.lbr) = Mx at e hmx
  have hg : O / 2 ^ 8 % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  generalize hgg : O / 2 ^ 8 % 2 ^ 4 = g at e hg
  have hg8 : O / 2 ^ 8 % 2 = g % 2 := by rw [← hgg]; omega
  have hg9 : O / 2 ^ 9 % 2 = g / 2 % 2 := by rw [← hgg]; omega
  have hg10 : O / 2 ^ 10 % 2 = g / 4 % 2 := by rw [← hgg]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [htag]
    unfold fld
    rw [e]
    omega
  · rw [show fld ((hdrBin5 tag ux uy).setWidth 64) 8 1 = O / 2 ^ 8 % 2 by unfold fld; rw [e, hg8]; omega, bitO,
      hOb 8, bf8, ba8]
  · rw [show fld ((hdrBin5 tag ux uy).setWidth 64) 9 1 = O / 2 ^ 9 % 2 by unfold fld; rw [e, hg9]; omega, bitO,
      hOb 9, bf9, ba9]
  · rw [show fld ((hdrBin5 tag ux uy).setWidth 64) 10 1 = O / 2 ^ 10 % 2 by unfold fld; rw [e, hg10]; omega, bitO,
      hOb 10, bf10, ba10]
    cases st.resBit x <;> cases st.resBit y <;> simp
  · show fld _ 16 16 = Mx
    unfold fld
    rw [e]
    omega

theorem hdrBin5_bit11 (tag : BitVec 32) (htg : tag.toNat < 256) (us : List (BitVec 32)) (x y : Nat) :
    decide (fld ((hdrBin5 tag (us.getD x 0) (us.getD y 0)).setWidth 64) 11 1 = 1) = (bit11 us x || bit11 us y) := by
  obtain ⟨k, hk, ec⟩ := hdrC_toNat (us.getD x 0) (us.getD y 0)
  rw [hdrBin5_eq, HdrMask5.fld11_word5 _ _ _ _ _ (hdrRB_toNat _ _) (max_lt _ _) ec hk htg]
  rfl

/-- **The height class of the binder header unit**: one more than the larger child's, at most 15. -/
theorem hdrBin5_cls (tag : BitVec 32) (htg : tag.toNat < 256) (us : List (BitVec 32)) (x y : Nat) :
    fld ((hdrBin5 tag (us.getD x 0) (us.getD y 0)).setWidth 64) 12 4 = min 15 (max (cls us x) (cls us y) + 1) := by
  rw [hdrBin5_eq, HdrMask5.fld12_word5 _ _ _ _ _ (hdrRB_toNat _ _) (max_lt _ _) (HdrMask5.hdrC_val _ _) (by omega) htg, cls_unit, cls_unit]

theorem hdrLam5_ok {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {x y : Nat}
    (hx : (st.decodeE x).isSome) (hy : (st.decodeE y).isSome) :
    HdrOK ((hdrBin5 6#32 (us.getD x 0) (us.getD y 0)).setWidth 64) (.e (.lam x y)) (hdrOf st (.e (.lam x y)))
      (st.resOf (.e (.lam x y))) :=
  hdrBin5_ok har hx hy _ 6#32 (by decide) rfl rfl rfl

theorem hdrPi5_ok {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {x y : Nat}
    (hx : (st.decodeE x).isSome) (hy : (st.decodeE y).isSome) :
    HdrOK ((hdrBin5 7#32 (us.getD x 0) (us.getD y 0)).setWidth 64) (.e (.forallE x y))
      (hdrOf st (.e (.forallE x y))) (st.resOf (.e (.forallE x y))) :=
  hdrBin5_ok har hx hy _ 7#32 (by decide) rfl rfl rfl

/-- The arena's clause of bits 11 to 15 (`FvrW`) for a new lam node. -/
theorem hdrLam5_fvr (us : List (BitVec 32)) (x y : Nat) :
    FvrW ((hdrBin5 6#32 (us.getD x 0) (us.getD y 0)).setWidth 64) us (.e (.lam x y)) :=
  ⟨hdrBin5_bit11 6#32 (by decide) us x y, hdrBin5_cls 6#32 (by decide) us x y⟩

/-- The arena's clause of bits 11 to 15 (`FvrW`) for a new forallE node. -/
theorem hdrPi5_fvr (us : List (BitVec 32)) (x y : Nat) :
    FvrW ((hdrBin5 7#32 (us.getD x 0) (us.getD y 0)).setWidth 64) us (.e (.forallE x y)) :=
  ⟨hdrBin5_bit11 7#32 (by decide) us x y, hdrBin5_cls 7#32 (by decide) us x y⟩

end ConLecheX86.Hand.F2.HdrBin5
