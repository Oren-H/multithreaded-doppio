import ConLecheX86.Prove.F11.G2.CapsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.Caps

open ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf

/-! ## Helpers -/

theorem ro_eq {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    ROCells R = (ROCells R ∗ (a ↦₆₄ᵣ* rec)) := by
  ext hh
  exact ⟨fun h1 => ro_take h hh h1, fun h1 => ro_give h hh h1⟩

theorem frame5' {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

theorem or_w3 (A B : BitVec 32) :
    (BitVec.setWidth 64 A <<< 32 ||| BitVec.setWidth 64 B) = BitVec.ofNat 64 (B.toNat + 2 ^ 32 * A.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hA := A.isLt; have hB := B.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := A.toNat) (by lia), Nat.mod_eq_of_lt (a := B.toNat) (by lia)]
  have e1 : A.toNat <<< 32 % 2 ^ 64 = A.toNat <<< 32 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by lia)
  rw [e1, ← Nat.shiftLeft_add_eq_or_of_lt hB, Nat.shiftLeft_eq]
  lia

theorem sw32 (x : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x)) = BitVec.setWidth 32 x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem sub40' {r : BitVec 64} (h : 40 ≤ r.toNat) : (r - 40#64).toNat = r.toNat - 40 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- A give-up's memory: the caller's frame `R` out of anything. -/
theorem end_any' {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem round8_8 (m : Nat) : round8 (8 * m) = 8 * m := by unfold round8; lia

/-- A pure fact out of the memory of a WP goal. -/
theorem k0_wpure [XHost] {φ : Prop} {P P' : SepProp} {p : Program} {Qp : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ⌜φ⌝ ∗ P') (hw : φ → wpS p Qp E s (SepProp.Satisfies P')) : wpS p Qp E s (SepProp.Satisfies P) := by
  intro mm hmm
  obtain ⟨h, hP, hk⟩ := Satisfies.mono he hmm
  rw [pure_sepConj] at hP
  exact hw hP.1 mm ⟨h, hP.2, hk⟩

/-- The bytes `ib_alloc` gave, opened as words. -/
theorem k0_open [XHost] {P Q : SepProp} {a : BitVec 64} {n : Nat} {p : Program} {Qp : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    (hn : 8 * n ≤ 2 ^ 64) (he : P ⊢ memRegion a (8 * n) ∗ Q)
    (hw : ∀ ws : List (BitVec 64), ws.length = n → wpS p Qp E s (SepProp.Satisfies ((a ↦₆₄* ws) ∗ Q))) :
    wpS p Qp E s (SepProp.Satisfies P) := by
  intro mm hmm
  obtain ⟨h, hP, hk⟩ := Satisfies.mono (SepProp.entails_trans he (sepConj_mono_left (region_words a n hn))) hmm
  rw [sepExists_sepConj_left] at hP
  obtain ⟨ws, hws⟩ := hP
  have hws' : ((⌜ws.length = n⌝ ∗ (a ↦₆₄* ws)) ∗ Q).holds h := hws
  rw [sepConj_assoc, pure_sepConj] at hws'
  exact hw ws hws'.1 mm ⟨h, hws'.2, hk⟩

/-- The list's words after the last word zeroed and the count written: their number. -/
theorem k0_len (ws : List (BitVec 64)) (i : Nat) (v : BitVec 32) :
    ((ws.set i 0#64).set 0 (putW ((ws.set i 0#64).getD 0 0#64) 0 Width.W32 v)).length = ws.length := by
  simp only [List.length_set]

/-- ... and their u32 0, the count. -/
theorem k0_u0 (ws : List (BitVec 64)) (i : Nat) (v : BitVec 32) (h : 0 < ws.length) :
    u32At ((ws.set i 0#64).set 0 (putW ((ws.set i 0#64).getD 0 0#64) 0 Width.W32 v)) 0 = v := by
  unfold u32At lo32
  simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div]
  rw [getD_set', ite_eq_left ⟨rfl, by simpa using h⟩]
  exact lo_putW0 _ _

theorem shl_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x + 2#64) >>> 1 <<< 3 = BitVec.ofNat 64 (8 * ((x.toNat + 2) / 2)) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  lia

section Proof

variable [XHost] (T : TierI)

end Proof

end ConLecheX86.Prove.F11.G2.Caps
