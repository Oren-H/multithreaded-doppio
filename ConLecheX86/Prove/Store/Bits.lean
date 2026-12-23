import ConLecheX86.Prove.Store.HotLemmas

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-! ## Masks on natural numbers -/

/-- A contiguous mask `(2^k - 1) << lo` keeps the field `[lo, lo+k)`. -/
theorem and_mask (z lo k : Nat) : z &&& ((2 ^ k - 1) <<< lo) = z / 2 ^ lo % 2 ^ k * 2 ^ lo := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : lo ≤ i
  · have e : lo + (i - lo) = i := by omega
    simp only [ge_iff_le, h, decide_true, Bool.true_and, e]
    exact Bool.and_comm _ _
  · simp only [ge_iff_le, h, decide_false, Bool.false_and, Bool.and_false]

/-- `rdx = rsi << 32 | rdi` is the key `pack f a`. -/
theorem key_regs {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32)
    (ha : a < 2 ^ 32) : y <<< 32 ||| x = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hx, hy, pack_toNat hf ha, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2 ^ 32 < 2 ^ 64), Nat.mul_comm a (2 ^ 32),
    ← Nat.two_pow_add_eq_or_of_lt hf]
  omega

/-- The shift count `movzbl 144(%r14), %ecx; shrq %cl, %rax` reads from the cell `62 - lg`. -/
theorem shamt {lg : Nat} (h1 : 1 ≤ lg) (h2 : lg ≤ 56) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
      (BitVec.ofNat 64 (62 - lg)))))).toNat &&& 63 = 62 - lg := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `andq $-4`. -/
theorem and_m4_toNat (y : BitVec 64) : (y &&& 18446744073709551612#64).toNat = 4 * (y.toNat / 4) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551612#64).toNat = (2 ^ 62 - 1) <<< 2 := by decide
  rw [hm, and_mask]
  have := y.isLt
  omega

/-- The home slot's byte offset. -/
theorem home_rax (t : HotImg) (k : BitVec 64) (h1 : 1 ≤ t.lg) (h2 : t.lg ≤ 56) :
    ((11400714819323198485#64 * k) >>> (62 - t.lg) &&& 18446744073709551612#64).toNat = 4 * t.home k := by
  unfold HotImg.home
  rw [and_m4_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have e : 2 ^ (62 - t.lg) * 4 = 2 ^ (64 - t.lg) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
    congr 1
    omega
  rw [e]
  rfl

/-- The probe's step: `addq $4, %rax; andq 136(%r14), %rax` (the mask cell `(n-1)*4`). -/
theorem wrap_toNat (t : HotImg) {r : BitVec 64} {i : Nat} (hr : r.toNat = 4 * i) (hi : i < t.n)
    (hlg : t.lg ≤ 56) :
    ((r + 4#64) &&& BitVec.ofNat 64 ((t.n - 1) * 4)).toNat = 4 * ((i + 1) % t.n) := by
  have hn : t.n = 2 ^ t.lg := rfl
  have hpow : 2 ^ t.lg ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hlg
  have hpos : 1 ≤ 2 ^ t.lg := Nat.one_le_two_pow
  rw [hn] at hi ⊢
  rw [BitVec.toNat_and, BitVec.toNat_add, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 : (4 * i + 4 % 2 ^ 64) % 2 ^ 64 = 4 * (i + 1) := by omega
  have e2 : (2 ^ t.lg - 1) * 4 % 2 ^ 64 = (2 ^ t.lg - 1) <<< 2 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [e1, e2, and_mask]
  have e3 : 4 * (i + 1) / 2 ^ 2 = i + 1 := by omega
  rw [e3, Nat.mul_comm]

/-- The word index of `8*r(%r15)`. -/
theorem idx8 {r : BitVec 64} {f : Nat} (hr : r.toNat = f) (hf : f < 2 ^ 32) : (r * 8#64).toNat / 8 = f := by
  rw [BitVec.toNat_mul, hr, BitVec.toNat_ofNat]
  omega

/-- The word index of `8(%r15,%rcx,8)` with `rcx` a zero-extended slot. -/
theorem idx8_slot (v : BitVec 32) : (BitVec.setWidth 64 v * 8#64 + 8#64).toNat / 8 = v.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := v.isLt
  omega

/-- The header word of a new app node, as the miss block of `st_mk_app` computes it
from the two children's header words: flags `(hf | ha) & 0x700`, loose-bvar range `max` of bits 16-31 (the
field `& 0xFFFF0000`), height class `min(max(class) + 1, 15)` computed in place on bits 12-15 (`& 0xF000`,
`+ 0x1000`, capped at `0xF000`), tag 5; the upper 32 bits zero. -/
def hdrApp (hf ha : BitVec 64) : BitVec 64 :=
  let x := BitVec.setWidth 32 hf
  let y := BitVec.setWidth 32 ha
  let r := if BitVec.ult (x &&& 4294901760#32) (y &&& 4294901760#32) = true then y &&& 4294901760#32
    else x &&& 4294901760#32
  let c := (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32) +
    4096#32
  let c' := if (61440#32).ult c = true then 61440#32 else c
  BitVec.setWidth 64 ((((x ||| y) &&& 1792#32 ||| r) ||| c') ||| 5#32)

/-- The range part of `hdrApp` (bits 16-31 of the larger child range). -/
def hdrR (x y : BitVec 32) : BitVec 32 :=
  if BitVec.ult (x &&& 4294901760#32) (y &&& 4294901760#32) = true then y &&& 4294901760#32
    else x &&& 4294901760#32

/-- The height-class part of `hdrApp`, in place on bits 12-15. -/
def hdrC (x y : BitVec 32) : BitVec 32 :=
  let c := (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32) +
    4096#32
  if (61440#32).ult c = true then 61440#32 else c

theorem hdrApp_eq (hf ha : BitVec 64) :
    hdrApp hf ha = BitVec.setWidth 64 ((((BitVec.setWidth 32 hf ||| BitVec.setWidth 32 ha) &&& 1792#32 |||
      hdrR (BitVec.setWidth 32 hf) (BitVec.setWidth 32 ha)) |||
      hdrC (BitVec.setWidth 32 hf) (BitVec.setWidth 32 ha)) ||| 5#32) := rfl

/-- The range field mask `0xFFFF0000` (bits 16-31). -/
theorem and_M (z : Nat) : z &&& 4294901760 = 65536 * (z / 65536 % 65536) := by
  have h : (4294901760 : Nat) = (2 ^ 16 - 1) <<< 16 := by decide
  rw [h, and_mask]
  omega

/-- The height field mask `0xF000` (bits 12-15). -/
theorem and_H (z : Nat) : z &&& 61440 = 4096 * (z / 4096 % 16) := by
  have h : (61440 : Nat) = (2 ^ 4 - 1) <<< 12 := by decide
  rw [h, and_mask]
  omega

theorem hdrR_toNat (x y : BitVec 32) :
    (hdrR x y).toNat = 65536 * max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) := by
  have hM : (4294901760#32).toNat = 4294901760 := by decide
  have ex : (x &&& 4294901760#32).toNat = 65536 * (x.toNat / 65536 % 65536) := by
    rw [BitVec.toNat_and, hM, and_M]
  have ey : (y &&& 4294901760#32).toNat = 65536 * (y.toNat / 65536 % 65536) := by
    rw [BitVec.toNat_and, hM, and_M]
  unfold hdrR
  split
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, ex, ey] at h
    rw [ey, Nat.max_def]
    split <;> omega
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, ex, ey] at h
    rw [ex, Nat.max_def]
    split <;> omega

/-- The height class: a multiple of `0x1000` up to `0xF000`. -/
theorem hdrC_toNat (x y : BitVec 32) : ∃ k, k < 16 ∧ (hdrC x y).toNat = 4096 * k := by
  have hH : (61440#32).toNat = 61440 := by decide
  have h4 : (4096#32).toNat = 4096 := by decide
  have ex : (x &&& 61440#32).toNat = 4096 * (x.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have ey : (y &&& 61440#32).toNat = 4096 * (y.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have hp : x.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hq : y.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hm : ∃ j, j < 16 ∧
      (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32).toNat =
        4096 * j := by
    split
    · exact ⟨_, hq, ey⟩
    · exact ⟨_, hp, ex⟩
  obtain ⟨j, hj, ej⟩ := hm
  unfold hdrC
  dsimp only
  generalize (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32
    else x &&& 61440#32) = a at ej
  have ec : (a + 4096#32).toNat = 4096 * (j + 1) := by
    rw [BitVec.toNat_add, ej, h4]; omega
  split
  · exact ⟨15, by decide, by rw [hH]⟩
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hH, ec] at h
    exact ⟨j + 1, by omega, ec⟩

/-- A header word of the makers' shape (flags, range at bits 16-31, height class at bits 12-15, tag below 8),
as a sum of its disjoint parts. -/
theorem word_toNat (x y r c tg : BitVec 32) {m k : Nat} (hr : r.toNat = 65536 * m) (hm : m < 65536)
    (hc : c.toNat = 4096 * k) (hk : k < 16) (htg : tg.toNat < 8) :
    (BitVec.setWidth 64 ((((x ||| y) &&& 1792#32 ||| r) ||| c) ||| tg)).toNat =
      tg.toNat + 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 3) + 4096 * k + 65536 * m := by
  have hlt := BitVec.isLt ((((x ||| y) &&& 1792#32 ||| r) ||| c) ||| tg)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.toNat_or, BitVec.toNat_and, hr, hc]
  have h1792 : (1792#32).toNat = (2 ^ 3 - 1) <<< 8 := by decide
  rw [h1792, and_mask]
  generalize hg : (x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 3 = g
  have hg8 : g < 8 := by rw [← hg]; exact Nat.mod_lt _ (by decide)
  generalize tg.toNat = q at htg ⊢
  have e0 : g * 2 ^ 8 ||| 65536 * m ||| 4096 * k = (65536 * m ||| 4096 * k) ||| g * 2 ^ 8 := by
    rw [Nat.or_assoc, Nat.or_comm]
  have e1 : 65536 * m ||| 4096 * k = 65536 * m + 4096 * k :=
    (Nat.two_pow_add_eq_or_of_lt (i := 16) (by omega) m).symm
  have e2 : 65536 * m + 4096 * k ||| g * 2 ^ 8 = 65536 * m + 4096 * k + g * 2 ^ 8 := by
    have e : 65536 * m + 4096 * k = 2 ^ 12 * (16 * m + k) := by omega
    rw [e]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 12) (by omega) _).symm
  have e3 : 65536 * m + 4096 * k + g * 2 ^ 8 = 2 ^ 3 * (8192 * m + 512 * k + 32 * g) := by omega
  rw [e0, e1, e2, e3, ← Nat.two_pow_add_eq_or_of_lt (by omega : q < 2 ^ 3)]
  omega

theorem hdrApp_toNat (wf wa : BitVec 64) : ∃ k, k < 16 ∧
    (hdrApp wf wa).toNat = 5 + 256 * (((BitVec.setWidth 32 wf).toNat ||| (BitVec.setWidth 32 wa).toNat)
      / 2 ^ 8 % 2 ^ 3) + 4096 * k + 65536 * max ((BitVec.setWidth 32 wf).toNat / 65536 % 65536)
      ((BitVec.setWidth 32 wa).toNat / 65536 % 65536) := by
  have hm : max ((BitVec.setWidth 32 wf).toNat / 65536 % 65536)
      ((BitVec.setWidth 32 wa).toNat / 65536 % 65536) < 65536 := by
    rw [Nat.max_def]; split <;> omega
  obtain ⟨k, hk, ec⟩ := hdrC_toNat (BitVec.setWidth 32 wf) (BitVec.setWidth 32 wa)
  refine ⟨k, hk, ?_⟩
  rw [hdrApp_eq]
  exact word_toNat _ _ _ _ 5#32 (hdrR_toNat _ _) hm ec hk (by decide)

theorem fld1_iff (w : BitVec 64) (i : Nat) : (fld w i 1 = 1) = (w.toNat.testBit i = true) := by
  unfold fld
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.pow_one]

theorem bool_eq_of {b c : Bool} (h : (b = true) = (c = true)) : b = c := by
  cases b <;> cases c <;> simp_all

/-- The header word of a new app node stands for the node M1 interns. -/
theorem hdrApp_ok {st : Store} {ws : List (BitVec 64)} (hwf : st.WF) (har : ArenaOK st ws) {f a : Nat}
    (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome) :
    HdrOK (hdrApp (ws.getD f 0) (ws.getD a 0)) (.e (.app f a)) (hdrOf st (.e (.app f a)))
      (st.resOf (.e (.app f a))) := by
  obtain ⟨vf, hvf⟩ := live_of_decodeE hf
  obtain ⟨entf, hentf, -⟩ := node?_eq_some hvf
  obtain ⟨va, hva⟩ := live_of_decodeE ha
  obtain ⟨enta, henta, -⟩ := node?_eq_some hva
  have HF := (har.node f entf hentf).1
  have HA := (har.node a enta henta).1
  have hdf : st.hdrD f = entf.hdr := by unfold Store.hdrD Store.hdr?; rw [hentf]; rfl
  have hda : st.hdrD a = enta.hdr := by unfold Store.hdrD Store.hdr?; rw [henta]; rfl
  generalize ws.getD f 0 = wf at HF ⊢
  generalize ws.getD a 0 = wa at HA ⊢
  obtain ⟨k, hk, e⟩ := hdrApp_toNat wf wa
  simp only [BitVec.toNat_setWidth] at e
  have bf8 : wf.toNat.testBit 8 = entf.hdr.fv := bool_eq_of (by rw [← fld1_iff]; exact HF.fv)
  have ba8 : wa.toNat.testBit 8 = enta.hdr.fv := bool_eq_of (by rw [← fld1_iff]; exact HA.fv)
  have bf9 : wf.toNat.testBit 9 = entf.hdr.lp := bool_eq_of (by rw [← fld1_iff]; exact HF.lp)
  have ba9 : wa.toNat.testBit 9 = enta.hdr.lp := bool_eq_of (by rw [← fld1_iff]; exact HA.lp)
  have bf10 : wf.toNat.testBit 10 = !st.resBit f := bool_eq_of (by
    rw [← fld1_iff, HF.nres]; cases st.resBit f <;> simp)
  have ba10 : wa.toNat.testBit 10 = !st.resBit a := bool_eq_of (by
    rw [← fld1_iff, HA.nres]; cases st.resBit a <;> simp)
  have hlf : wf.toNat % 2 ^ 32 / 65536 % 65536 = entf.hdr.lbr := by rw [← HF.lbr]; unfold fld; omega
  have hla : wa.toNat % 2 ^ 32 / 65536 % 65536 = enta.hdr.lbr := by rw [← HA.lbr]; unfold fld; omega
  have hmx : max entf.hdr.lbr enta.hdr.lbr < 65536 := by
    rw [← HF.lbr, ← HA.lbr, Nat.max_def]; unfold fld; split <;> omega
  rw [hlf, hla] at e
  generalize hO : wf.toNat % 2 ^ 32 ||| wa.toNat % 2 ^ 32 = O at e
  have hOb : ∀ j, j < 32 → O.testBit j = (wf.toNat.testBit j || wa.toNat.testBit j) := by
    intro j hj
    rw [← hO, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hj]
  have bitO : ∀ j, (O / 2 ^ j % 2 = 1) = (O.testBit j = true) := fun j => by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  generalize hM : max entf.hdr.lbr enta.hdr.lbr = Mx at e hmx
  have hres : st.resOf (.e (.app f a)) = (st.resBit f && st.resBit a) := rfl
  have hhdr : hdrOf st (.e (.app f a)) =
      { lbr := max entf.hdr.lbr enta.hdr.lbr, fv := entf.hdr.fv || enta.hdr.fv,
        lp := entf.hdr.lp || enta.hdr.lp } := by
    simp only [hdrOf, hdf, hda]
  rw [hhdr, hres]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show fld _ 0 8 = 5
    unfold fld
    rw [e]
    omega
  · rw [show fld (hdrApp wf wa) 8 1 = O / 2 ^ 8 % 2 by unfold fld; rw [e]; omega, bitO,
      hOb 8 (by decide), bf8, ba8]
  · rw [show fld (hdrApp wf wa) 9 1 = O / 2 ^ 9 % 2 by unfold fld; rw [e]; omega, bitO,
      hOb 9 (by decide), bf9, ba9]
  · rw [show fld (hdrApp wf wa) 10 1 = O / 2 ^ 10 % 2 by unfold fld; rw [e]; omega, bitO,
      hOb 10 (by decide), bf10, ba10]
    cases st.resBit f <;> cases st.resBit a <;> simp
  · show fld _ 16 16 = max entf.hdr.lbr enta.hdr.lbr
    rw [hM]
    unfold fld
    rw [e]
    omega

theorem ult_ofNat_iff {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 m).ult (BitVec.ofNat 64 n) = decide (m < n) := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt hn]

theorem ofNat_add_ofNat (m n : Nat) : BitVec.ofNat 64 m + BitVec.ofNat 64 n = BitVec.ofNat 64 (m + n) := by
  exact BitVec.ofNat_add_ofNat m n

end ConLecheX86.Prove.Store
