import ConLecheX86.F2.Compose.PinsF2MHsuppSplit
import ConLecheX86.F2.Compose.PinsF2MHsx
import ConLecheX86.F2.Compose.PinsF2MAreas

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pt64 inBlock_S toNat_eq_add_sub)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw RwApart)
open ConLecheX86.F2.Model.Layout
open ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.PinsM.HsuppPS

/-! ## Tools -/

/-- An address inside `[S + o, S + o + n)` of the state block with that range apart from the two `Fixed` words is
apart from them. -/
theorem apart_area (S x : BitVec 64) (o n : Nat) (ho : o + n ≤ 4096)
    (hx : (x - (S + BitVec.ofNat 64 o)).toNat < n)
    (h1 : o + n ≤ 1408 ∨ 1416 ≤ o) (h2 : o + n ≤ 520 ∨ 528 ≤ o) :
    8 ≤ (x - (S + 1408#64)).toNat ∧ 8 ≤ (x - (S + 520#64)).toNat := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> constructor <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A range of the state block apart from the two `Fixed` words is in `RgKw`. -/
theorem sarea_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o n : Nat)
    (ho : o + n ≤ 4096) (h1 : o + n ≤ 1408 ∨ 1416 ≤ o) (h2 : o + n ≤ 520 ∨ 528 ≤ o) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 o)).toNat < n → RgKw code ro k0 k1 a x (.rw b) := by
  intro x b hx
  refine ⟨?_, apart_area (Wof a) x o n ho hx h1 h2⟩
  show InBlock a.work a.wlen x.toNat
  refine inBlock_S hB x (o + (x - (Wof a + BitVec.ofNat 64 o)).toNat) (by lia) ?_
  rw [toNat_eq_add_sub x (Wof a + BitVec.ofNat 64 o), BitVec.toNat_add, BitVec.toNat_ofNat]
  have ho64 : o < 2 ^ 64 := by lia
  rw [Nat.mod_eq_of_lt ho64, Nat.mod_add_mod, Nat.add_assoc]

/-- The step from a word's byte `p + j` to its distance from `p`. -/
theorem off_j (p : BitVec 64) (j : Nat) (hj : j < 8) : (p + BitVec.ofNat 64 j - p).toNat < 8 := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **A 64-bit word of the state block** apart from the `Fixed` words is supported. -/
theorem supp_s64 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (ho : o + 8 ≤ 4096) (h1 : o + 8 ≤ 1408 ∨ 1416 ≤ o) (h2 : o + 8 ≤ 520 ∨ 528 ≤ o) (v : BitVec 64) :
    Supp (RgKw code ro k0 k1 a) ((Wof a + BitVec.ofNat 64 o) ↦₆₄ v) :=
  supp_pt64 _ _ fun j hj b => sarea_rgKw hB o 8 ho h1 h2 _ b (off_j _ j hj)

/-- **A 32-bit word of the state block** apart from the `Fixed` words is supported. -/
theorem supp_s32 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (ho : o + 4 ≤ 4096) (h1 : o + 4 ≤ 1408 ∨ 1416 ≤ o) (h2 : o + 4 ≤ 520 ∨ 528 ≤ o) (v : BitVec 32) :
    Supp (RgKw code ro k0 k1 a) ((Wof a + BitVec.ofNat 64 o) ↦₃₂ v) := by
  rw [pointsTo32_eq]
  exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes _ _ fun x b hx =>
    sarea_rgKw hB o 4 ho h1 h2 x b (by simpa using hx)

theorem supp_words32X {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 32)) (p : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 4 * vs.length → Q x (.rw b)) →
      Supp Q (X86WP.Heap.pointsToWords32 p vs)
  | [], p, _, _ => by
    show Supp Q (p ↦ₛ [])
    exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes p [] (fun _ _ hx => absurd hx (Nat.not_lt_zero _))
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (p + 4#64) vs)
    refine supp_sepConj ?_ (supp_words32X vs (p + 4#64) (by simp at hl; lia) fun x b hx =>
      hq x b (ConLecheX86.F2.Compose.PinsM.Hsx.words32_step x p vs.length (by simpa using hl) hx))
    rw [pointsTo32_eq]
    exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes p _ fun x b hx =>
      hq x b (by simpa using ConLecheX86.F2.Compose.PinsM.Hsx.words32_head x p vs.length (by simpa using hx))

/-- The arena and the three hot tables start above the state block. -/
theorem off_ge_st {a : CallArgs} (h : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arena ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tapp ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tlam ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tpi := by
  rcases ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is h with ⟨hf, -⟩ | ⟨hs, -, -⟩
  · rw [hf]; decide
  · rw [hs]
    simp only [small]
    have e1 : W_ARENA_SM = 10267656192 := rfl
    have e2 : W_TAPP_SM = 4294967296 := rfl
    have e3 : W_TLAM_SM = 3221225472 := rfl
    have e4 : W_TPI_SM = 3489660928 := rfl
    lia

/-- A top or fixed area `(o, n)` of `mapOf a` and every shorter prefix of it lies in `RgKw`. -/
theorem area_rgKw_le [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen)
    (o n m : Nat) (ho : 4096 ≤ o) (hmem : (o, n) ∈ areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
    (hm : m ≤ n) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 o)).toNat < m →
      RgKw code ro k0 k1 a x (.rw b) :=
  fun x b hx => ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hok hB hS o n ho hmem x b (by lia)

/-- An area of `mapOf a` fits in the address space. -/
theorem area_fits {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hS : SliceOk a.work a.wlen) (o n : Nat)
    (hmem : (o, n) ∈ areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)) : n ≤ 2 ^ 64 := by
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  have hin := hM.inside (o, n) hmem
  have hle := hM.endB_le
  have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
  have hL : ConLecheX86.Prove.F9.ClCheck.Lof a ≤ a.wlen := by
    show a.wlen - _ ≤ a.wlen; lia
  simp only at hin
  lia

/-- **A hot table at the entry image's base and log**, with its five words of the state block, whatever four of them hold. -/
theorem supp_hot [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen)
    (o0 : Nat) (ho0 : o0 + 40 ≤ 4096) (h1 : o0 + 40 ≤ 1408 ∨ 1416 ≤ o0) (h2 : o0 + 40 ≤ 520 ∨ 528 ≤ o0)
    (t : ConLecheX86.Prove.Store.HotImg) (ot mx : Nat) (hot : 4096 ≤ ot)
    (hmem : (ot, 4 * 2 ^ mx) ∈ areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
    (hbase : t.base = Wof a + BitVec.ofNat 64 ot) (hlg : t.lg ≤ mx) (hlen : t.slots.length = 2 ^ t.lg) :
    ∀ w1 w2 w3 w4 : BitVec 64, Supp (RgKw code ro k0 k1 a)
      (((Wof a + BitVec.ofNat 64 o0) ↦₆₄ t.base) ∗ ((Wof a + BitVec.ofNat 64 (o0 + 8)) ↦₆₄ w1) ∗
        ((Wof a + BitVec.ofNat 64 (o0 + 16)) ↦₆₄ w2) ∗ ((Wof a + BitVec.ofNat 64 (o0 + 24)) ↦₆₄ w3) ∗
        ((Wof a + BitVec.ofNat 64 (o0 + 32)) ↦₆₄ w4) ∗ ConLecheX86.Prove.Store.pointsToWords32 t.base t.slots) := by
  intro w1 w2 w3 w4
  have hpow : 2 ^ t.lg ≤ 2 ^ mx := Nat.pow_le_pow_right (by decide) hlg
  have hfit := area_fits hok hS ot _ hmem
  have hq : ∀ x b, (x - t.base).toNat < 4 * t.slots.length → RgKw code ro k0 k1 a x (.rw b) := by
    intro x b hx
    rw [hbase] at hx
    exact area_rgKw_le hok hB hS ot (4 * 2 ^ mx) (4 * t.slots.length) hot hmem (by lia) x b hx
  refine supp_sepConj (supp_s64 hB o0 (by lia) (by lia) (by lia) _) <|
    supp_sepConj (supp_s64 hB (o0 + 8) (by lia) (by lia) (by lia) _) <|
    supp_sepConj (supp_s64 hB (o0 + 16) (by lia) (by lia) (by lia) _) <|
    supp_sepConj (supp_s64 hB (o0 + 24) (by lia) (by lia) (by lia) _) <|
    supp_sepConj (supp_s64 hB (o0 + 32) (by lia) (by lia) (by lia) _) ?_
  first
    | exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_words32 _ _ (by lia) hq
    | exact supp_words32X _ _ (by lia) hq

/-! ## The three parts, at the ghost's own fields -/

/-! ## The three parts, at the fields `supp_VW` names (`(qOf154 a g).g0`) -/

end ConLecheX86.F2.Compose.PinsM.HsuppPS
