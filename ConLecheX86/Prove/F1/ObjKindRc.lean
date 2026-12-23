import ConLecheX86.Prove.F1.ObjKind

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

structure RcP (c : Cells) (o : Nat) (s : Nat) (r : IndRecRec) : Prop where
  all : s.testBit 0 = true → ListAt rawR c.LA.b c.LA.W (c.IA.W.getD (o + 1) 0) (c.IA.W.getD (o + 2) 0) r.all ∧
    NatListBelow c.LA c.IA.W o 1
  isUnsafe : s.testBit 1 = true → wn c.IA.W (o + 3) = r.isUnsafe.toNat
  k : s.testBit 2 = true → wn c.IA.W (o + 4) = r.k.toNat
  lps : s.testBit 3 = true →
    ListAt rawR c.LA.b c.LA.W (c.IA.W.getD (o + 5) 0) (c.IA.W.getD (o + 6) 0) r.cv.levelParams ∧
    NatListBelow c.LA c.IA.W o 5
  name : s.testBit 4 = true → wn c.IA.W (o + 7) = r.cv.name
  numIndices : s.testBit 5 = true → wn c.IA.W (o + 8) = r.numIndices
  numMinors : s.testBit 6 = true → wn c.IA.W (o + 9) = r.numMinors
  numMotives : s.testBit 7 = true → wn c.IA.W (o + 10) = r.numMotives
  numParams : s.testBit 8 = true → wn c.IA.W (o + 11) = r.numParams
  rules : s.testBit 9 = true → ∃ orr, ListIn c.RA.b c.RA.n 4 (c.IA.W.getD (o + 12) 0#64)
    (c.IA.W.getD (o + 13) 0#64) orr ∧ wn c.IA.W (o + 13) = r.rules.length ∧
    ∀ i (hi : i < r.rules.length), RuAt c.RA.W (orr + 4 * i) r.rules[i]
  type : s.testBit 10 = true → wn c.IA.W (o + 14) = r.cv.type

theorem rcP_step {c : Cells} {o : Nat} : ∀ (s : Nat) (st : (kindOf 3).σ) (j : Nat) (v : Json)
    (f : Field (kindOf 3).σ) (st' : (kindOf 3).σ), RcP c o s st → j < (Desc.tabOf 3).m →
    (kindOf 3).fields (keyOf 3 j) = some f → s.testBit j = false → ValAt 3 c (rowOf 3 j) o v →
    f.read v st = some st' → RcP c o (s ||| 2 ^ j) st' := by
  intro s st j v f st' hp hj hf hfree hv hr
  have hj' : j < 11 := hj
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  · rw [show keyOf 3 0 = .kAll by decide] at hf
    cases hf
    obtain ⟨xs, rfl, hl, hb⟩ := valAt3 rfl hv
    simp only [Field.of, natList?_numJ, Option.map_some] at hr
    cases hr
    exact ⟨fun _ => ⟨hl, hb⟩,
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 1 = .kIsUnsafe by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 2 = .kK by decide] at hf
    cases hf
    obtain ⟨b, rfl, hw⟩ := valAt2 rfl hv
    simp only [Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 3 = .kLevelParams by decide] at hf
    cases hf
    obtain ⟨xs, rfl, hl, hb⟩ := valAt3 rfl hv
    simp only [Field.of, natList?_numJ, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => ⟨hl, hb⟩,
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 4 = .kName by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 5 = .kNumIndices by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 6 = .kNumMinors by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 7 = .kNumMotives by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 8 = .kNumParams by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw,
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 9 = .kRules by decide] at hf
    cases hf
    obtain ⟨vs, os, ot, rfl, hmo, hin, hcnt, -, hblk⟩ := valAt4 rfl hv
    obtain ⟨ys, hy, hos⟩ := decodeList_of (s := 4) decodeK_ru hmo
    simp only [Field.of, hy, Option.map_some] at hr
    cases hr
    subst hos
    have hcnt' : wn c.IA.W (o + 13) = ys.length := by
      have := hcnt
      simp only [List.length_map] at this
      exact this
    have hrb : ∀ i (hi : i < ys.length), RuAt c.RA.W (ot + 4 * i) ys[i] := by
      intro i hi
      have := hblk i (by simpa using hi)
      simp only [List.getElem_map] at this
      exact this.2
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => ⟨ot, hin, hcnt', hrb⟩,
      fun h => hp.type (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 3 10 = .kType by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.all (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.isUnsafe (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.k (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.lps (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.name (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numIndices (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMinors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numMotives (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.numParams (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rules (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => hw⟩

theorem final_rc {c : Cells} {o : Nat} {kvs : List (String × Json)} {seen : UInt32} {st : (kindOf 3).σ}
    (h : decodeMembers (kindOf 3).fields kvs 0 (kindOf 3).init = .ok (seen, st)) (hm : MembersAt 3 c o kvs)
    (hreq : seen &&& (kindOf 3).req = (kindOf 3).req) (hw0 : wn (areaOf 3 c).W o = seen.toNat) :
    BlockAt 3 c.LA c.IA c.RA o ((kindOf 3).fin st) := by
  have hp : RcP c o seen.toNat st :=
    part_gen (k := 3) (by decide) (by decide) (RcP c o) rcP_step kvs 0 (kindOf 3).init seen st
      ⟨fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩ h hm
  have hr' : seen.toNat &&& 2047 = 2047 := req_nat hreq
  refine ⟨rfl, ⟨(hp.all (testBit_of_req hr' (by decide))).1, hp.isUnsafe (testBit_of_req hr' (by decide)),
    hp.k (testBit_of_req hr' (by decide)), (hp.lps (testBit_of_req hr' (by decide))).1, ?_,
    hp.numIndices (testBit_of_req hr' (by decide)), hp.numMinors (testBit_of_req hr' (by decide)),
    hp.numMotives (testBit_of_req hr' (by decide)), hp.numParams (testBit_of_req hr' (by decide)), ?_⟩,
    (hp.all (testBit_of_req hr' (by decide))).2, (hp.lps (testBit_of_req hr' (by decide))).2,
    hp.rules (testBit_of_req hr' (by decide))⟩
  · show some st.cv.name = some (wn c.IA.W (o + 7))
    rw [hp.name (testBit_of_req hr' (by decide))]
  · show some st.cv.type = some (wn c.IA.W (o + 14))
    rw [hp.type (testBit_of_req hr' (by decide))]

end ConLecheX86.Prove.F1.Obj
