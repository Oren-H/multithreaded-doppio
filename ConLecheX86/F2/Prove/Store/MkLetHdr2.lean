import ConLecheX86.Prove.Store.BinLemmas
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.HdrMask5
import ConLecheX86.Hand.F2.FvrHigh

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.Store ConLecheX86.Prove

/-- The range part (bits 16-31) of a let header. -/
def rngLet (x y z : BitVec 32) : BitVec 32 :=
  let r := if BitVec.ult (x &&& 4294901760#32) (y &&& 4294901760#32) = true then y &&& 4294901760#32
    else x &&& 4294901760#32
  let p := if z &&& 4294901760#32 = 4294901760#32 then z &&& 4294901760#32
    else if BitVec.ult (z &&& 4294901760#32) 65536#32 = true then z &&& 4294901760#32
    else (z &&& 4294901760#32) - 65536#32
  if BitVec.ult r p = true then p else r

/-- The height-class part (bits 12-15) of a let header. -/
def hcLet (x y z : BitVec 32) : BitVec 32 :=
  let a := if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32
  let c := (if BitVec.ult a (z &&& 61440#32) = true then z &&& 61440#32 else a) + 4096#32
  if (61440#32).ult c = true then 61440#32 else c

/-- The header word (upper half zero) from the children's header words and the height class `c`. -/
def hdrLet (wt wv wb : BitVec 64) (c : BitVec 32) : BitVec 64 :=
  BitVec.setWidth 64 ((((BitVec.setWidth 32 wt ||| BitVec.setWidth 32 wv ||| BitVec.setWidth 32 wb) &&& 3840#32 |||
    rngLet (BitVec.setWidth 32 wt) (BitVec.setWidth 32 wv) (BitVec.setWidth 32 wb)) ||| c) ||| 8#32)

theorem rngLet_toNat (x y z : BitVec 32) :
    (rngLet x y z).toNat = 65536 * max (max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536))
      (lbrPred (z.toNat / 65536 % 65536)) := by
  have er := hdrR_toNat x y
  have ep := hdrP_toNat z
  unfold rngLet
  dsimp only
  generalize (if z &&& 4294901760#32 = 4294901760#32 then z &&& 4294901760#32
      else if BitVec.ult (z &&& 4294901760#32) 65536#32 = true then z &&& 4294901760#32
      else (z &&& 4294901760#32) - 65536#32) = p at ep ⊢
  have er' : (if BitVec.ult (x &&& 4294901760#32) (y &&& 4294901760#32) = true then y &&& 4294901760#32
      else x &&& 4294901760#32).toNat = 65536 * max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) := er
  generalize (if BitVec.ult (x &&& 4294901760#32) (y &&& 4294901760#32) = true then y &&& 4294901760#32
      else x &&& 4294901760#32) = r at er' ⊢
  split
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, er', ep] at h
    rw [ep, Nat.max_def]
    split <;> omega
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, er', ep] at h
    rw [er', Nat.max_def]
    split <;> omega

/-- The height class of a let header: a multiple of `0x1000` up to `0xF000`. -/
theorem hcLet_toNat (x y z : BitVec 32) : ∃ k, k < 16 ∧ (hcLet x y z).toNat = 4096 * k := by
  have hH : (61440#32).toNat = 61440 := by decide
  have h4 : (4096#32).toNat = 4096 := by decide
  have ex : (x &&& 61440#32).toNat = 4096 * (x.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have ey : (y &&& 61440#32).toNat = 4096 * (y.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have ez : (z &&& 61440#32).toNat = 4096 * (z.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have hp : x.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hq : y.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hr : z.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have ha : ∃ j, j < 16 ∧
      (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32).toNat =
        4096 * j := by
    split
    · exact ⟨_, hq, ey⟩
    · exact ⟨_, hp, ex⟩
  obtain ⟨j, hj, ej⟩ := ha
  unfold hcLet
  dsimp only
  generalize (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32
    else x &&& 61440#32) = a at ej
  have hb : ∃ j', j' < 16 ∧ (if BitVec.ult a (z &&& 61440#32) = true then z &&& 61440#32 else a).toNat =
      4096 * j' := by
    split
    · exact ⟨_, hr, ez⟩
    · exact ⟨_, hj, ej⟩
  obtain ⟨j', hj', ej'⟩ := hb
  generalize (if BitVec.ult a (z &&& 61440#32) = true then z &&& 61440#32 else a) = b at ej'
  have ec : (b + 4096#32).toNat = 4096 * (j' + 1) := by
    rw [BitVec.toNat_add, ej', h4]; omega
  split
  · exact ⟨15, by decide, by rw [hH]⟩
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hH, ec] at h
    exact ⟨j' + 1, by omega, ec⟩

theorem hdrLet_toNat (wt wv wb : BitVec 64) {c : BitVec 32} {k : Nat} (hc : c.toNat = 4096 * k) (hk : k < 16) :
    (hdrLet wt wv wb c).toNat = 8 + 256 * (((BitVec.setWidth 32 wt ||| BitVec.setWidth 32 wv).toNat |||
      (BitVec.setWidth 32 wb).toNat) / 2 ^ 8 % 2 ^ 4) + 4096 * k +
      65536 * max (max ((BitVec.setWidth 32 wt).toNat / 65536 % 65536) ((BitVec.setWidth 32 wv).toNat / 65536 % 65536))
        (lbrPred ((BitVec.setWidth 32 wb).toNat / 65536 % 65536)) := by
  have hm : max (max ((BitVec.setWidth 32 wt).toNat / 65536 % 65536) ((BitVec.setWidth 32 wv).toNat / 65536 % 65536))
      (lbrPred ((BitVec.setWidth 32 wb).toNat / 65536 % 65536)) < 65536 := by
    have h1 : (BitVec.setWidth 32 wt).toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have h2 : (BitVec.setWidth 32 wv).toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have h3 := lbrPred_lt (Nat.mod_lt ((BitVec.setWidth 32 wb).toNat / 65536) (by decide : 0 < 65536))
    rw [Nat.max_def, Nat.max_def]; split <;> split <;> omega
  exact ConLecheX86.Hand.F2.HdrMask5.word_toNat5 _ _ _ _ 8#32 (rngLet_toNat _ _ _) hm hc hk (by decide)

theorem hdrLet_lt (wt wv wb : BitVec 64) {c : BitVec 32} {k : Nat} (hc : c.toNat = 4096 * k) (hk : k < 16) :
    (hdrLet wt wv wb c).toNat < 2 ^ 32 := by
  have := (hdrLet_toNat wt wv wb hc hk)
  have h3 : ((BitVec.setWidth 32 wt ||| BitVec.setWidth 32 wv).toNat ||| (BitVec.setWidth 32 wb).toNat) / 2 ^ 8 %
    2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  have hm : max (max ((BitVec.setWidth 32 wt).toNat / 65536 % 65536) ((BitVec.setWidth 32 wv).toNat / 65536 % 65536))
      (lbrPred ((BitVec.setWidth 32 wb).toNat / 65536 % 65536)) < 65536 := by
    have h1 : (BitVec.setWidth 32 wt).toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have h2 : (BitVec.setWidth 32 wv).toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have h3 := lbrPred_lt (Nat.mod_lt ((BitVec.setWidth 32 wb).toNat / 65536) (by decide : 0 < 65536))
    rw [Nat.max_def, Nat.max_def]; split <;> split <;> omega
  omega

/-- The header word of a new let node stands for the node M1 interns. -/
theorem hdrLet_ok {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {ty v b : Nat}
    (ht : (st.decodeE ty).isSome) (hv : (st.decodeE v).isSome) (hb : (st.decodeE b).isSome)
    {c : BitVec 32} {k : Nat} (hc : c.toNat = 4096 * k) (hk : k < 16) :
    HdrOK (hdrLet (hdrAt us ty) (hdrAt us v) (hdrAt us b) c) (.e (.letE ty v b))
      (hdrOf st (.e (.letE ty v b))) (st.resOf (.e (.letE ty v b))) := by
  obtain ⟨vt, hvt⟩ := live_of_decodeE ht
  obtain ⟨entt, hentt, -⟩ := node?_eq_some hvt
  obtain ⟨vv, hvv⟩ := live_of_decodeE hv
  obtain ⟨entv, hentv, -⟩ := node?_eq_some hvv
  obtain ⟨vb, hvb⟩ := live_of_decodeE hb
  obtain ⟨entb, hentb, -⟩ := node?_eq_some hvb
  have HT := (har.node ty entt hentt).1
  have HV := (har.node v entv hentv).1
  have HB := (har.node b entb hentb).1
  have hdt : st.hdrD ty = entt.hdr := by unfold Store.hdrD Store.hdr?; rw [hentt]; rfl
  have hdv : st.hdrD v = entv.hdr := by unfold Store.hdrD Store.hdr?; rw [hentv]; rfl
  have hdb : st.hdrD b = entb.hdr := by unfold Store.hdrD Store.hdr?; rw [hentb]; rfl
  have hres : st.resOf (.e (.letE ty v b)) = (st.resBit ty && st.resBit v && st.resBit b) := rfl
  have hhdr : hdrOf st (.e (.letE ty v b)) =
      { lbr := max (max entt.hdr.lbr entv.hdr.lbr) (lbrPred entb.hdr.lbr),
        fv := entt.hdr.fv || entv.hdr.fv || entb.hdr.fv, lp := entt.hdr.lp || entv.hdr.lp || entb.hdr.lp } := by
    simp only [hdrOf, hdt, hdv, hdb]
  rw [hhdr, hres]
  generalize hdrAt us ty = wt at HT ⊢
  generalize hdrAt us v = wv at HV ⊢
  generalize hdrAt us b = wb at HB ⊢
  have e := hdrLet_toNat wt wv wb hc hk
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or] at e
  have bt8 : wt.toNat.testBit 8 = entt.hdr.fv := bool_eq_of (by rw [← fld1_iff]; exact HT.fv)
  have bv8 : wv.toNat.testBit 8 = entv.hdr.fv := bool_eq_of (by rw [← fld1_iff]; exact HV.fv)
  have bb8 : wb.toNat.testBit 8 = entb.hdr.fv := bool_eq_of (by rw [← fld1_iff]; exact HB.fv)
  have bt9 : wt.toNat.testBit 9 = entt.hdr.lp := bool_eq_of (by rw [← fld1_iff]; exact HT.lp)
  have bv9 : wv.toNat.testBit 9 = entv.hdr.lp := bool_eq_of (by rw [← fld1_iff]; exact HV.lp)
  have bb9 : wb.toNat.testBit 9 = entb.hdr.lp := bool_eq_of (by rw [← fld1_iff]; exact HB.lp)
  have bt10 : wt.toNat.testBit 10 = !st.resBit ty := bool_eq_of (by
    rw [← fld1_iff, HT.nres]; cases st.resBit ty <;> simp)
  have bv10 : wv.toNat.testBit 10 = !st.resBit v := bool_eq_of (by
    rw [← fld1_iff, HV.nres]; cases st.resBit v <;> simp)
  have bb10 : wb.toNat.testBit 10 = !st.resBit b := bool_eq_of (by
    rw [← fld1_iff, HB.nres]; cases st.resBit b <;> simp)
  have hlt : wt.toNat % 2 ^ 32 / 65536 % 65536 = entt.hdr.lbr := by rw [← HT.lbr]; unfold fld; omega
  have hlv : wv.toNat % 2 ^ 32 / 65536 % 65536 = entv.hdr.lbr := by rw [← HV.lbr]; unfold fld; omega
  have hlb : wb.toNat % 2 ^ 32 / 65536 % 65536 = entb.hdr.lbr := by rw [← HB.lbr]; unfold fld; omega
  have hmx : max (max entt.hdr.lbr entv.hdr.lbr) (lbrPred entb.hdr.lbr) < 65536 := by
    have h1 : entt.hdr.lbr < 65536 := by rw [← HT.lbr]; unfold fld; omega
    have h2 : entv.hdr.lbr < 65536 := by rw [← HV.lbr]; unfold fld; omega
    have h3 : lbrPred entb.hdr.lbr < 65536 := lbrPred_lt (by rw [← HB.lbr]; unfold fld; omega)
    rw [Nat.max_def, Nat.max_def]; split <;> split <;> omega
  rw [hlt, hlv, hlb] at e
  generalize hO : wt.toNat % 2 ^ 32 ||| wv.toNat % 2 ^ 32 ||| wb.toNat % 2 ^ 32 = O at e
  have hOb : ∀ j, j < 32 → O.testBit j = (wt.toNat.testBit j || wv.toNat.testBit j || wb.toNat.testBit j) := by
    intro j hj
    rw [← hO, Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_mod_two_pow]
    simp [hj]
  have bitO : ∀ j, (O / 2 ^ j % 2 = 1) = (O.testBit j = true) := fun j => by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  generalize hM : max (max entt.hdr.lbr entv.hdr.lbr) (lbrPred entb.hdr.lbr) = Mx at e hmx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show fld _ 0 8 = 8
    unfold fld
    rw [e]
    omega
  · rw [show fld (hdrLet wt wv wb c) 8 1 = O / 2 ^ 8 % 2 by unfold fld; rw [e]; omega, bitO,
      hOb 8 (by decide), bt8, bv8, bb8]
  · rw [show fld (hdrLet wt wv wb c) 9 1 = O / 2 ^ 9 % 2 by unfold fld; rw [e]; omega, bitO,
      hOb 9 (by decide), bt9, bv9, bb9]
  · rw [show fld (hdrLet wt wv wb c) 10 1 = O / 2 ^ 10 % 2 by unfold fld; rw [e]; omega, bitO,
      hOb 10 (by decide), bt10, bv10, bb10]
    cases st.resBit ty <;> cases st.resBit v <;> cases st.resBit b <;> simp
  · show fld _ 16 16 = Mx
    unfold fld
    rw [e]
    omega

/-- **Bit 11 of a new let node's header word is the OR of its three children's bit 11** (`FvrW` of the node). -/
theorem hdrLet_fvr (us : List (BitVec 32)) (ty v b : Nat) {c : BitVec 32} {k : Nat} (hc : c.toNat = 4096 * k)
    (hk : k < 16) : FvrW (hdrLet (hdrAt us ty) (hdrAt us v) (hdrAt us b) c) us (.e (.letE ty v b)) := by
  have e := hdrLet_toNat (hdrAt us ty) (hdrAt us v) (hdrAt us b) hc hk
  have hg : ((BitVec.setWidth 32 (hdrAt us ty) ||| BitVec.setWidth 32 (hdrAt us v)).toNat |||
      (BitVec.setWidth 32 (hdrAt us b)).toNat) / 2 ^ 8 % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  show decide (fld _ 11 1 = 1) = (bit11 us ty || bit11 us v || bit11 us b)
  rw [ConLecheX86.Hand.F2.HdrMask5.fld11_of_toNat e (by decide) hg, ConLecheX86.Hand.F2.HdrMask5.flags5_bit3,
    BitVec.toNat_or, ConLecheX86.Hand.F2.HdrMask5.testBit11_or, ConLecheX86.Hand.F2.HdrMask5.testBit11_or,
    setWidth_hdrAt, setWidth_hdrAt, setWidth_hdrAt]
  simp only [bit11, hdrAt, ConLecheX86.Hand.F2.HdrMask5.fld11_setWidth]

end ConLecheX86.F2.Prove.Store
