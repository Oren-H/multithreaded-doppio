import ConLecheX86.Prove.F1.ObjKind

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

structure TyP (c : Cells) (o : Nat) (s : Nat) (t : IndTypeRec) : Prop where
  all : s.testBit 0 = true → ListAt rawR c.LA.b c.LA.W (c.IA.W.getD (o + 1) 0) (c.IA.W.getD (o + 2) 0) t.all ∧
    NatListBelow c.LA c.IA.W o 1
  ctors : s.testBit 1 = true → ListAt rawR c.LA.b c.LA.W (c.IA.W.getD (o + 3) 0) (c.IA.W.getD (o + 4) 0) t.ctors ∧
    NatListBelow c.LA c.IA.W o 3
  isRec : s.testBit 2 = true → wn c.IA.W (o + 5) = t.isRec.toNat
  isUnsafe : s.testBit 4 = true → wn c.IA.W (o + 7) = t.isUnsafe.toNat
  lps : s.testBit 5 = true →
    ListAt rawR c.LA.b c.LA.W (c.IA.W.getD (o + 8) 0) (c.IA.W.getD (o + 9) 0) t.cv.levelParams ∧
    NatListBelow c.LA c.IA.W o 8
  name : s.testBit 6 = true → wn c.IA.W (o + 10) = t.cv.name
  numIndices : s.testBit 7 = true → wn c.IA.W (o + 11) = t.numIndices
  numNested : s.testBit 8 = true → wn c.IA.W (o + 12) = t.numNested
  numParams : s.testBit 9 = true → wn c.IA.W (o + 13) = t.numParams
  type : s.testBit 10 = true → wn c.IA.W (o + 14) = t.cv.type
  isImp : t.isImpredicative.isSome = s.testBit 11 ∧ OptBoolAt (wn c.IA.W (o + 15)) t.isImpredicative
  isK : t.isK.isSome = s.testBit 12 ∧ OptBoolAt (wn c.IA.W (o + 16)) t.isK
  hasProj : t.hasProjections.isSome = s.testBit 13 ∧ OptBoolAt (wn c.IA.W (o + 17)) t.hasProjections
  hasEta : t.hasEta.isSome = s.testBit 14 ∧ OptBoolAt (wn c.IA.W (o + 18)) t.hasEta
  hasLE : t.hasLargeElim.isSome = s.testBit 15 ∧ OptBoolAt (wn c.IA.W (o + 19)) t.hasLargeElim

/-- The five flag bits of a word, as a number. -/
theorem and63488 (s : Nat) : s &&& 63488 = s / 2048 % 32 * 2048 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (63488 : Nat) = (2 ^ 5 - 1) * 2 ^ 11 by decide, show (2048 : Nat) = 2 ^ 11 by decide,
    show (32 : Nat) = 2 ^ 5 by decide]
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 11 ≤ i
  · rw [show i - 11 + 11 = i by omega]
    simp only [h, decide_true, Bool.true_and]
    exact Bool.and_comm ..
  · simp [h]

theorem flags_of {s : Nat} {t : IndTypeRec} (h11 : t.isImpredicative.isSome = s.testBit 11)
    (h12 : t.isK.isSome = s.testBit 12) (h13 : t.hasProjections.isSome = s.testBit 13)
    (h14 : t.hasEta.isSome = s.testBit 14) (h15 : t.hasLargeElim.isSome = s.testBit 15) :
    s &&& 63488 = flagsMask t := by
  rw [and63488]
  unfold flagsMask
  rw [h11, h12, h13, h14, h15]
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.reducePow]
  rcases Nat.mod_two_eq_zero_or_one (s / 2048) with a | a <;>
  rcases Nat.mod_two_eq_zero_or_one (s / 4096) with b | b <;>
  rcases Nat.mod_two_eq_zero_or_one (s / 8192) with c | c <;>
  rcases Nat.mod_two_eq_zero_or_one (s / 16384) with d | d <;>
  rcases Nat.mod_two_eq_zero_or_one (s / 32768) with e | e <;>
  simp [a, b, c, d, e] <;> omega

theorem tyP_init (c : Cells) (o : Nat) : TyP c o 0 (kindOf 1).init :=
  { all := fun h => absurd h (by decide),
    ctors := fun h => absurd h (by decide),
    isRec := fun h => absurd h (by decide),
    isUnsafe := fun h => absurd h (by decide),
    lps := fun h => absurd h (by decide),
    name := fun h => absurd h (by decide),
    numIndices := fun h => absurd h (by decide),
    numNested := fun h => absurd h (by decide),
    numParams := fun h => absurd h (by decide),
    type := fun h => absurd h (by decide),
    isImp := ⟨by decide, trivial⟩,
    isK := ⟨by decide, trivial⟩,
    hasProj := ⟨by decide, trivial⟩,
    hasEta := ⟨by decide, trivial⟩,
    hasLE := ⟨by decide, trivial⟩ }

theorem tyP_step {c : Cells} {o : Nat} : ∀ (s : Nat) (st : (kindOf 1).σ) (j : Nat) (v : Json)
    (f : Field (kindOf 1).σ) (st' : (kindOf 1).σ), TyP c o s st → j < (Desc.tabOf 1).m →
    (kindOf 1).fields (keyOf 1 j) = some f → s.testBit j = false → ValAt 1 c (rowOf 1 j) o v →
    f.read v st = some st' → TyP c o (s ||| 2 ^ j) st' := by
  intro s st j v f st' hp hj hf _hfree hv hr
  have hj' : j < 16 := hj
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨
      j = 13 ∨ j = 14 ∨ j = 15 := by omega
  ·
    rw [show keyOf 1 0 = .kAll by decide] at hf
    cases hf
    obtain ⟨xs, rfl, hl, hb⟩ := valAt3 rfl hv
    simp only [Field.of, natList?_numJ, Option.map_some] at hr
    cases hr
    exact { all := fun _ => ⟨hl, hb⟩,
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 1 = .kCtors by decide] at hf
    cases hf
    obtain ⟨xs, rfl, hl, hb⟩ := valAt3 rfl hv
    simp only [Field.of, natList?_numJ, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun _ => ⟨hl, hb⟩,
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 2 = .kIsRec by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun _ => hw,
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 3 = .kIsReflexive by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.check, Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 4 = .kIsUnsafe by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun _ => hw,
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 5 = .kLevelParams by decide] at hf
    cases hf
    obtain ⟨xs, rfl, hl, hb⟩ := valAt3 rfl hv
    simp only [Field.of, natList?_numJ, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun _ => ⟨hl, hb⟩,
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 6 = .kName by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun _ => hw,
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 7 = .kNumIndices by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun _ => hw,
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 8 = .kNumNested by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun _ => hw,
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 9 = .kNumParams by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun _ => hw,
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 10 = .kType by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun _ => hw,
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 11 = .kIsImpredicative by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := ⟨by rw [testBit_or_pow_eq]; rfl, hw⟩,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 12 = .kIsK by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := ⟨by rw [testBit_or_pow_eq]; rfl, hw⟩,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 13 = .kHasProjections by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := ⟨by rw [testBit_or_pow_eq]; rfl, hw⟩,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 14 = .kHasEta by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := ⟨by rw [testBit_or_pow_eq]; rfl, hw⟩,
            hasLE := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasLE }
  ·
    rw [show keyOf 1 15 = .kHasLargeElim by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact { all := fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
            ctors := fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
            isRec := fun h => hp.isRec (by rwa [testBit_or_pow_ne (by decide)] at h),
            isUnsafe := fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
            lps := fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
            name := fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
            numIndices := fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
            numNested := fun h => hp.numNested (by rwa [testBit_or_pow_ne (by decide)] at h),
            numParams := fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
            type := fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h),
            isImp := by rw [testBit_or_pow_ne (by decide)]; exact hp.isImp,
            isK := by rw [testBit_or_pow_ne (by decide)]; exact hp.isK,
            hasProj := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasProj,
            hasEta := by rw [testBit_or_pow_ne (by decide)]; exact hp.hasEta,
            hasLE := ⟨by rw [testBit_or_pow_eq]; rfl, hw⟩ }

theorem final_ty {c : Cells} {o : Nat} {kvs : List (String × Json)} {seen : UInt32} {st : (kindOf 1).σ}
    (h : decodeMembers (kindOf 1).fields kvs 0 (kindOf 1).init = .ok (seen, st)) (hm : MembersAt 1 c o kvs)
    (hreq : seen &&& (kindOf 1).req = (kindOf 1).req) (hw0 : wn (areaOf 1 c).W o = seen.toNat) :
    BlockAt 1 c.LA c.IA c.RA o ((kindOf 1).fin st) := by
  have hp : TyP c o seen.toNat st :=
    part_gen (k := 1) (by decide) (by decide) (TyP c o) tyP_step kvs 0 (kindOf 1).init seen st
      (tyP_init c o) h hm
  have hr' : seen.toNat &&& 2039 = 2039 := req_nat hreq
  have hw0' : wn c.IA.W o = seen.toNat := hw0
  have b0 := hp.all (testBit_of_req hr' (by decide))
  have b1 := hp.ctors (testBit_of_req hr' (by decide))
  have b5 := hp.lps (testBit_of_req hr' (by decide))
  show 1 = 1 ∧ TyBlk c.LA c.IA o st
  refine ⟨rfl, ?_, b0.2, b1.2, b5.2⟩
  exact {
    flags := by rw [hw0']; exact flags_of hp.isImp.1 hp.isK.1 hp.hasProj.1 hp.hasEta.1 hp.hasLE.1
    all := b0.1
    ctors := b1.1
    isRec := hp.isRec (testBit_of_req hr' (by decide))
    isUnsafe := hp.isUnsafe (testBit_of_req hr' (by decide))
    lps := b5.1
    name := (congrArg some (hp.name (testBit_of_req hr' (by decide)))).symm
    numIndices := hp.numIndices (testBit_of_req hr' (by decide))
    numNested := hp.numNested (testBit_of_req hr' (by decide))
    numParams := hp.numParams (testBit_of_req hr' (by decide))
    type := (congrArg some (hp.type (testBit_of_req hr' (by decide)))).symm
    isImpredicative := hp.isImp.2
    isK := hp.isK.2
    hasProjections := hp.hasProj.2
    hasEta := hp.hasEta.2
    hasLargeElim := hp.hasLE.2 }

end ConLecheX86.Prove.F1.Obj
