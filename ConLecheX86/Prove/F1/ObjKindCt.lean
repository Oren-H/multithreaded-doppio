import ConLecheX86.Prove.F1.ObjKind

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

structure CtP (c : Cells) (o : Nat) (s : Nat) (r : IndCtorRec) : Prop where
  cidx : s.testBit 0 = r.cidx.isSome ∧ OptNatAt (wn c.IA.W (o + 1)) r.cidx
  induct : s.testBit 1 = r.induct.isSome ∧ OptIdAt rawR (wn c.IA.W (o + 2)) r.induct
  isUnsafe : s.testBit 2 = true → wn c.IA.W (o + 3) = r.isUnsafe.toNat
  lps : s.testBit 3 = true →
    ListAt rawR c.LA.b c.LA.W (c.IA.W.getD (o + 4) 0) (c.IA.W.getD (o + 5) 0) r.cv.levelParams ∧
      NatListBelow c.LA c.IA.W o 4
  name : s.testBit 4 = true → wn c.IA.W (o + 6) = r.cv.name
  numFields : s.testBit 5 = true → wn c.IA.W (o + 7) = r.numFields
  numParams : s.testBit 6 = true → wn c.IA.W (o + 8) = r.numParams
  type : s.testBit 7 = true → wn c.IA.W (o + 9) = r.cv.type

theorem ctP_step {c : Cells} {o : Nat} : ∀ (s : Nat) (st : (kindOf 2).σ) (j : Nat) (v : Json)
    (f : Field (kindOf 2).σ) (st' : (kindOf 2).σ), CtP c o s st → j < (Desc.tabOf 2).m →
    (kindOf 2).fields (keyOf 2 j) = some f → s.testBit j = false → ValAt 2 c (rowOf 2 j) o v →
    f.read v st = some st' → CtP c o (s ||| 2 ^ j) st' := by
  intro s st j v f st' hp hj hf hfree hv hr
  have hj' : j < 8 := hj
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  ·
    rw [show keyOf 2 0 = .kCidx by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨⟨(testBit_or_pow_eq s 0).trans rfl, hw⟩,
      ⟨(testBit_or_pow_ne (by decide)).trans hp.induct.1, hp.induct.2⟩,
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numFields (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  ·
    rw [show keyOf 2 1 = .kInduct by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨⟨(testBit_or_pow_ne (by decide)).trans hp.cidx.1, hp.cidx.2⟩,
      ⟨(testBit_or_pow_eq s 1).trans rfl, congrArg some hw.symm⟩,
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numFields (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  ·
    rw [show keyOf 2 2 = .kIsUnsafe by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact ⟨⟨(testBit_or_pow_ne (by decide)).trans hp.cidx.1, hp.cidx.2⟩,
      ⟨(testBit_or_pow_ne (by decide)).trans hp.induct.1, hp.induct.2⟩,
      fun _ => hw,
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numFields (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  ·
    rw [show keyOf 2 3 = .kLevelParams by decide] at hf
    cases hf
    obtain ⟨xs, rfl, hl, hb⟩ := valAt3 rfl hv
    simp only [Field.of, natList?_numJ, Option.map_some] at hr
    cases hr
    exact ⟨⟨(testBit_or_pow_ne (by decide)).trans hp.cidx.1, hp.cidx.2⟩,
      ⟨(testBit_or_pow_ne (by decide)).trans hp.induct.1, hp.induct.2⟩,
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => ⟨hl, hb⟩,
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numFields (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  ·
    rw [show keyOf 2 4 = .kName by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨⟨(testBit_or_pow_ne (by decide)).trans hp.cidx.1, hp.cidx.2⟩,
      ⟨(testBit_or_pow_ne (by decide)).trans hp.induct.1, hp.induct.2⟩,
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.numFields (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  ·
    rw [show keyOf 2 5 = .kNumFields by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨⟨(testBit_or_pow_ne (by decide)).trans hp.cidx.1, hp.cidx.2⟩,
      ⟨(testBit_or_pow_ne (by decide)).trans hp.induct.1, hp.induct.2⟩,
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  ·
    rw [show keyOf 2 6 = .kNumParams by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨⟨(testBit_or_pow_ne (by decide)).trans hp.cidx.1, hp.cidx.2⟩,
      ⟨(testBit_or_pow_ne (by decide)).trans hp.induct.1, hp.induct.2⟩,
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numFields (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  ·
    rw [show keyOf 2 7 = .kType by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨⟨(testBit_or_pow_ne (by decide)).trans hp.cidx.1, hp.cidx.2⟩,
      ⟨(testBit_or_pow_ne (by decide)).trans hp.induct.1, hp.induct.2⟩,
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numFields (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw⟩

theorem final_ct {c : Cells} {o : Nat} {kvs : List (String × Json)} {seen : UInt32} {st : (kindOf 2).σ}
    (h : decodeMembers (kindOf 2).fields kvs 0 (kindOf 2).init = .ok (seen, st)) (hm : MembersAt 2 c o kvs)
    (hreq : seen &&& (kindOf 2).req = (kindOf 2).req) (hw0 : wn (areaOf 2 c).W o = seen.toNat) :
    BlockAt 2 c.LA c.IA c.RA o ((kindOf 2).fin st) := by
  have hp : CtP c o seen.toNat st :=
    part_gen (k := 2) (by decide) (by decide) (CtP c o) ctP_step kvs 0 (kindOf 2).init seen st
      ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩ h hm
  have hr : seen.toNat &&& 252 = 252 := req_nat hreq
  have hw0' : wn c.IA.W o = seen.toNat := hw0
  have hlps := hp.lps (testBit_of_req hr (by decide))
  refine ⟨rfl, ⟨?_, ?_, hp.cidx.2, hp.induct.2, hp.isUnsafe (testBit_of_req hr (by decide)), hlps.1,
    congrArg some (hp.name (testBit_of_req hr (by decide))).symm,
    hp.numFields (testBit_of_req hr (by decide)), hp.numParams (testBit_of_req hr (by decide)),
    congrArg some (hp.type (testBit_of_req hr (by decide))).symm⟩, hlps.2⟩
  · rw [hw0']; exact hp.cidx.1
  · rw [hw0']; exact hp.induct.1

end ConLecheX86.Prove.F1.Obj
