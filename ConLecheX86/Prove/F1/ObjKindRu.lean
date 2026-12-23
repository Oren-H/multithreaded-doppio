import ConLecheX86.Prove.F1.ObjKind

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

structure RuP (c : Cells) (o : Nat) (s : Nat) (r : RuleRec) : Prop where
  ctor : s.testBit 0 = true → wn c.RA.W (o + 1) = r.ctor
  nfields : s.testBit 1 = true → wn c.RA.W (o + 2) = r.nfields
  rhs : s.testBit 2 = true → wn c.RA.W (o + 3) = r.rhs

theorem ruP_step {c : Cells} {o : Nat} : ∀ (s : Nat) (st : (kindOf 4).σ) (j : Nat) (v : Json)
    (f : Field (kindOf 4).σ) (st' : (kindOf 4).σ), RuP c o s st → j < (Desc.tabOf 4).m →
    (kindOf 4).fields (keyOf 4 j) = some f → s.testBit j = false → ValAt 4 c (rowOf 4 j) o v →
    f.read v st = some st' → RuP c o (s ||| 2 ^ j) st' := by
  intro s st j v f st' hp hj hf hfree hv hr
  have hA : areaOf 4 c = c.RA := rfl
  have hj' : j < 3 := hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · rw [show keyOf 4 0 = .kCtor by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨fun _ => hw, fun h => hp.nfields (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.rhs (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 4 1 = .kNfields by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.ctor (by rwa [testBit_or_pow_ne (by decide)] at h), fun _ => hw,
      fun h => hp.rhs (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  · rw [show keyOf 4 2 = .kRhs by decide] at hf
    cases hf
    obtain ⟨n, rfl, hw⟩ := valAt1 rfl hv
    simp only [Field.of, nat?_num, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.ctor (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.nfields (by rwa [testBit_or_pow_ne (by decide)] at h), fun _ => hw⟩

theorem final_ru {c : Cells} {o : Nat} {kvs : List (String × Json)} {seen : UInt32} {st : (kindOf 4).σ}
    (h : decodeMembers (kindOf 4).fields kvs 0 (kindOf 4).init = .ok (seen, st)) (hm : MembersAt 4 c o kvs)
    (hreq : seen &&& (kindOf 4).req = (kindOf 4).req) (_hw0 : wn (areaOf 4 c).W o = seen.toNat) :
    BlockAt 4 c.LA c.IA c.RA o ((kindOf 4).fin st) := by
  have hp : RuP c o seen.toNat st :=
    part_gen (k := 4) (by decide) (by decide) (RuP c o) ruP_step kvs 0 (kindOf 4).init seen st
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ h hm
  have hr := req_nat hreq
  have hr' : seen.toNat &&& 7 = 7 := hr
  exact ⟨rfl, hp.ctor (testBit_of_req hr' (by decide)), hp.nfields (testBit_of_req hr' (by decide)),
    hp.rhs (testBit_of_req hr' (by decide))⟩

end ConLecheX86.Prove.F1.Obj
