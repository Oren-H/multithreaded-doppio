import ConLecheX86.Prove.F11.G2.CapsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.Caps

open ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf

/-! ## Tools -/

/-- A record of the chunks taken out, at the tenth place of a cut's chain. -/
theorem r_alld_take {Rr : RO} {ad : BitVec 64} {rec : List (BitVec 64)}
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 Q : SepProp} {m : Mem 64} (hin : InRO Rr ad rec)
    (hm : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ ROCells Rr ∗ Q) :
    m ⊨ (ad ↦₆₄ᵣ* rec) ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ ROCells Rr ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (ro_take hin))))))))))) ?_
  xent

/-- The record given back. -/
theorem r_alld_give {Rr : RO} {ad : BitVec 64} {rec : List (BitVec 64)}
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 Q : SepProp} {m : Mem 64} (hin : InRO Rr ad rec)
    (hm : m ⊨ (ad ↦₆₄ᵣ* rec) ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ ROCells Rr ∗ Q) :
    m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ ROCells Rr ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (ro_give hin)))))))))))
  xent

/-- A copy of a record of the chunks taken into the memory of a WP goal. -/
theorem r_alld_wtake [XHost] {Rr : RO} {ad : BitVec 64} {rec : List (BitVec 64)} (h : InRO Rr ad rec)
    {P Q : SepProp} {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ROCells Rr ∗ Q) (hw : wpS p Qp E s (SepProp.Satisfies ((ad ↦₆₄ᵣ* rec) ∗ (ROCells Rr ∗ Q)))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => Satisfies.mono (SepProp.entails_trans he
    (SepProp.entails_trans (sepConj_mono_left (ro_take h)) (by xent))) hm) hw

/-- Two copies given back. -/
theorem r_alld_give2 {Rr : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {P Q : SepProp} {m : Mem 64}
    (h1 : InRO Rr a1 r1) (h2 : InRO Rr a2 r2) (he : P ⊢ ROCells Rr ∗ Q) (he' : ROCells Rr ∗ Q ⊢ P)
    (hm : m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ (a2 ↦₆₄ᵣ* r2) ∗ P) : m ⊨ P := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right he)) ?_
  refine SepProp.entails_trans ?_ he'
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give h1))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give h2)))
  xent

/-- A pure fact out of the memory of a WP goal. -/
theorem r_csz_wpure [XHost] {φ : Prop} {P P' : SepProp} {p : Program} {Qp : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ⌜φ⌝ ∗ P') (hw : φ → wpS p Qp E s (SepProp.Satisfies P')) : wpS p Qp E s (SepProp.Satisfies P) := by
  intro mm hmm
  obtain ⟨h, hP, hk⟩ := Satisfies.mono he hmm
  rw [pure_sepConj] at hP
  exact hw hP.1 mm ⟨h, hP.2, hk⟩

/-- The bytes `ib_alloc` gave, opened as words. -/
theorem r_csz_open [XHost] {P Q : SepProp} {a : BitVec 64} {n : Nat} {p : Program} {Qp : MachineData → Prop}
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

/-- The argument of `ib_alloc`: `((n + 2) >> 1) << 3` bytes, the words of a counted u32 list of `n`. -/
theorem r_csz_rnd (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n + 2#64) >>> 1 <<< 3 = BitVec.ofNat 64 (8 * ((n + 2) / 2)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The `ctors` list's words after the last word zeroed and the count written: their number. -/
theorem r_csz_len (ws : List (BitVec 64)) (i : Nat) (v : BitVec 32) :
    ((ws.set i 0#64).set 0 (putW ((ws.set i 0#64).getD 0 0#64) 0 Width.W32 v)).length = ws.length := by
  simp only [List.length_set]

/-- ... and their u32 0, the count. -/
theorem r_csz_u0 (ws : List (BitVec 64)) (i : Nat) (v : BitVec 32) (h : 0 < ws.length) :
    u32At ((ws.set i 0#64).set 0 (putW ((ws.set i 0#64).getD 0 0#64) 0 Width.W32 v)) 0 = v := by
  unfold u32At lo32
  simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div]
  rw [getD_set', ite_eq_left ⟨rfl, by simpa using h⟩]
  exact lo_putW0 _ _

/-- A zero-extended u32, as a number. -/
theorem r_csz_u32 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

section Regions

variable [XHost] (T : TierI)

end Regions

end ConLecheX86.Prove.F11.G2.Caps
