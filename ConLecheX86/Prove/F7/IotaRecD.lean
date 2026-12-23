import ConLecheX86.Prove.F7.IotaRecBase
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (hs BufCells BufAcc BufOK IsName)

namespace ConLecheX86.Prove.F7.IotaRecD

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaRec

/-! ## The model's values of region D -/

theorem pushRangeH_toList (args : Array Handle) :
    ∀ (m : Nat) (acc : Array Handle) (i j : Nat), j - i = m →
      (pushRangeH acc args i j).toList = acc.toList ++ ((args.toList.drop i).take (j - i)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro acc i j hm
    rw [pushRangeH]
    by_cases h : i < j ∧ i < args.size
    · rw [dif_pos h]
      rw [ih (j - (i + 1)) (by omega) (acc.push args[i]) (i + 1) j rfl]
      have hd : args.toList.drop i = args[i] :: args.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using h.2)]; simp
      rw [hd, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons]
      simp
    · rw [dif_neg h]
      have : (args.toList.drop i).take (j - i) = [] := by
        rcases Classical.not_and_iff_not_or_not.mp h with h1 | h1
        · rw [show j - i = 0 by omega]; rfl
        · rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt h1)]; simp
      rw [this, List.append_nil]

/-- `iotaValsH` as a list: `args[0:p]` then `margs[q:]`. -/
theorem iotaValsH_toList (args margs : Array Handle) (p q : Nat) :
    (iotaValsH args p margs q).toList = args.toList.take p ++ margs.toList.drop q := by
  unfold iotaValsH
  rw [pushRangeH_toList margs _ _ _ _ rfl, pushRangeH_toList args _ _ _ _ rfl]
  have he : (Array.emptyWithCapacity (α := Handle) (p + (margs.size - q))).toList = [] := rfl
  simp only [he, List.nil_append, List.drop_zero, Nat.sub_zero]
  congr 1
  rw [List.take_of_length_le]
  simp

theorem iotaValsH_eq (args margs : Array Handle) (p q : Nat) :
    iotaValsH args p margs q = (args.toList.take p ++ margs.toList.drop q).toArray := by
  rw [← iotaValsH_toList]

/-- The values the text copies, as u32 cells: `vs[0:p]` then `ms[q:]`. -/
theorem iotaValsH_cells (vs ms : List (BitVec 32)) (p q : Nat) :
    iotaValsH (hs vs).toArray p (hs ms).toArray q = ((vs.take p ++ ms.drop q).map BitVec.toNat).toArray := by
  rw [iotaValsH_eq]
  simp [hs, List.map_take, List.map_drop]

/-! ## Regions of the stack -/

section Mem

theorem words64_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact SepProp.entails_refl _
  | cons w ws ih =>
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 (8 * ws.length) (by simp only [List.length_cons] at h; omega)]
    exact sepConj_mono (pointsTo64_memRegion a w) (ih (a + 8#64) (by simp only [List.length_cons] at h; omega))

theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := hpick_region_of_pts32 (Q := (a ↦₃₂ v) ∗ emp) (F := emp) (SepProp.entails_refl _)
  rw [sepConj_emp, sepConj_emp] at h
  exact h

theorem words32_region (a : BitVec 64) (cs : List (BitVec 32)) (h : 4 * cs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a cs ⊢ memRegion a (4 * cs.length) := by
  induction cs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact SepProp.entails_refl _
  | cons w cs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons, show 4 * (cs.length + 1) = 4 + 4 * cs.length by omega,
      memRegion_split a 4 (4 * cs.length) (by simp only [List.length_cons] at h; omega)]
    exact sepConj_mono (pts32_region a w) (ih (a + 4#64) (by simp only [List.length_cons] at h; omega))

theorem region_cat {a c : BitVec 64} {i j : Nat} (hc : a + BitVec.ofNat 64 i = c) (hij : i + j ≤ 2 ^ 64) :
    memRegion a (i + j) = memRegion a i ∗ memRegion c j := by
  rw [← hc, memRegion_split a i j hij]

/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

end Mem

theorem exitS_exP {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {P : SepProp} {α : Type}
    {φ : α → Prop} {Q : α → SepProp} (hent : P ⊢ ∃∗ y, ⌜φ y⌝ ∗ Q y)
    (h : ∀ y, φ y → ExitS E a s (SepProp.Satisfies (Q y))) : ExitS E a s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hP, hk⟩ := hm
  obtain ⟨y, hy⟩ := hent hh hP
  dsimp only at hy
  rw [pure_sepConj] at hy
  exact h y hy.1 m ⟨hh, hy.2, hk⟩

/-- `anyHeap ∗ R` from a memory whose `∗`-spine ends in `R`. -/
macro "xanyR " h:term : tactic => `(tactic| first
  | exact any_frame $h
  | exact any_absorb (any_frame $h)
  | exact any_absorb (any_absorb (any_frame $h))
  | exact any_absorb (any_absorb (any_absorb (any_frame $h)))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_frame $h))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_frame $h)))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_frame $h))))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_frame $h)))))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
      (any_frame $h))))))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
      (any_absorb (any_frame $h))))))))))

/-! ## Facts of the store and the environment that region D reads -/

section Facts

theorem p_jbe {a b : BitVec 64} {mI rP : Nat} (ha : a.toNat = mI) (hb : b.toNat = rP) (h1 : mI + 1 < 2 ^ 64)
    (h : (a + 1#64).ult b = false) : b.toNat = min rP (mI + 1) := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

theorem p_lt {a b : BitVec 64} {mI rP : Nat} (ha : a.toNat = mI) (hb : b.toNat = rP) (h1 : mI + 1 < 2 ^ 64)
    (h : (a + 1#64).ult b = true) : (a + 1#64).toNat = min rP (mI + 1) := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- `andq $-16`: the multiple of 16 at or below. -/
theorem mask16 (a : BitVec 64) : (a &&& 18446744073709551600#64).toNat = 16 * (a.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hM : (18446744073709551600#64).toNat = 18446744073709551600 := rfl
  rw [hM]
  have h1 : (a.toNat &&& 18446744073709551600) % 2 ^ 4 = 0 := by
    rw [Nat.and_mod_two_pow]; simp
  have h2 : (a.toNat &&& 18446744073709551600) / 2 ^ 4 = a.toNat / 16 := by
    rw [Nat.and_div_two_pow, show (18446744073709551600 : Nat) / 2 ^ 4 = 2 ^ 60 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := a.isLt; omega
  omega

end Facts

/-! ## The frame relative to `rbp` -/

section Frame

variable [XHost]

/-- The frame's 256 bytes (the frame, the pushes, the return cell) are writable. -/
theorem frame_wr {lo r b : BitVec 64} (ha : StackArea lo r) (hb : b.toNat + 248 = r.toNat)
    (hl : lo.toNat ≤ b.toNat) : WrOK b 256 := by
  obtain ⟨_, h2, hw⟩ := ha
  refine hw.within ?_
  have := b.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]
  omega

end Frame

/-! ## The cut table of region D -/

/-- A live expression handle decodes (the store well formed). -/
theorem liveE_dec {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Region

end ConLecheX86.Prove.F7.IotaRecD
