import ConLecheX86.Prove.F1.ObjKind

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

/-- The TYPE list of an IND block at `o` (words 8-9) stands for `ts`. -/
def TysF (c : Cells) (o : Nat) (ts : List IndTypeRec) : Prop :=
  ∃ ot, ListIn c.IA.b c.IA.n 20 (c.IA.W.getD (o + 8) 0#64) (c.IA.W.getD (o + 9) 0#64) ot ∧
    wn c.IA.W (o + 9) = ts.length ∧ ∀ i (hi : i < ts.length), TyBlk c.LA c.IA (ot + 20 * i) ts[i]

/-- The CTOR list of an IND block at `o` (words 3-4) stands for `cs`. -/
def CtsF (c : Cells) (o : Nat) (cs : List IndCtorRec) : Prop :=
  ∃ oc, ListIn c.IA.b c.IA.n 10 (c.IA.W.getD (o + 3) 0#64) (c.IA.W.getD (o + 4) 0#64) oc ∧
    wn c.IA.W (o + 4) = cs.length ∧ ∀ i (hi : i < cs.length), CtBlk c.LA c.IA (oc + 10 * i) cs[i]

/-- The REC list of an IND block at `o` (words 6-7) stands for `rs`. -/
def RcsF (c : Cells) (o : Nat) (rs : List IndRecRec) : Prop :=
  ∃ or, ListIn c.IA.b c.IA.n 15 (c.IA.W.getD (o + 6) 0#64) (c.IA.W.getD (o + 7) 0#64) or ∧
    wn c.IA.W (o + 7) = rs.length ∧ ∀ i (hi : i < rs.length), RcBlk c.LA c.IA c.RA (or + 15 * i) rs[i]

structure IndP (c : Cells) (o : Nat) (s : Nat) (x : List IndCtorRec × List IndRecRec × List IndTypeRec) :
    Prop where
  ctors : s.testBit 1 = true → CtsF c o x.1
  recs : s.testBit 3 = true → RcsF c o x.2.1
  types : s.testBit 4 = true → TysF c o x.2.2

theorem indP_step {c : Cells} {o : Nat} : ∀ (s : Nat) (st : (kindOf 5).σ) (j : Nat) (v : Json)
    (f : Field (kindOf 5).σ) (st' : (kindOf 5).σ), IndP c o s st → j < (Desc.tabOf 5).m →
    (kindOf 5).fields (keyOf 5 j) = some f → s.testBit j = false → ValAt 5 c (rowOf 5 j) o v →
    f.read v st = some st' → IndP c o (s ||| 2 ^ j) st' := by
  intro s st j v f st' hp hj hf hfree hv hr
  rcases st with ⟨cs0, rs0, ts0⟩
  have hj' : j < 5 := hj
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  ·
    rw [show keyOf 5 0 = .kAll by decide] at hf
    cases hf
    obtain ⟨xs, rfl, -, -⟩ := valAt3 rfl hv
    simp only [Field.check, Field.of, natList?_numJ, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.recs (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.types (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  ·
    rw [show keyOf 5 1 = .kCtors by decide] at hf
    cases hf
    obtain ⟨vs, os, ot, rfl, hmm, hin, hcnt, -, hblk⟩ := valAt4 rfl hv
    obtain ⟨ys, hy, hos⟩ := decodeList_of (s := 2) decodeK_ct hmm
    simp only [Field.of, hy, Option.map_some] at hr
    cases hr
    subst hos
    refine ⟨fun _ => ⟨ot, hin, ?_, fun i hi => ?_⟩,
      fun h => hp.recs (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.types (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
    · have e : wn (areaOf 5 c).W (o + (rowOf 5 1).off + 1) = (ys.map ObjRec.ct).length := hcnt
      rw [List.length_map] at e
      exact e
    · have hb := hblk i (by rw [List.length_map]; exact hi)
      simp only [List.getElem_map] at hb
      exact hb.2
  ·
    rw [show keyOf 5 2 = .kIsUnsafe by decide] at hf
    cases hf
    obtain ⟨b, rfl, -⟩ := valAt2 rfl hv
    simp only [Field.check, Field.of, Json.bool?, Option.map_some] at hr
    cases hr
    exact ⟨fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.recs (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.types (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
  ·
    rw [show keyOf 5 3 = .kRecs by decide] at hf
    cases hf
    obtain ⟨vs, os, ot, rfl, hmm, hin, hcnt, -, hblk⟩ := valAt4 rfl hv
    obtain ⟨ys, hy, hos⟩ := decodeList_of (s := 3) decodeK_rc hmm
    simp only [Field.of, hy, Option.map_some] at hr
    cases hr
    subst hos
    refine ⟨fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => ⟨ot, hin, ?_, fun i hi => ?_⟩,
      fun h => hp.types (by rwa [testBit_or_pow_ne (by decide)] at h)⟩
    · have e : wn (areaOf 5 c).W (o + (rowOf 5 3).off + 1) = (ys.map ObjRec.rc).length := hcnt
      rw [List.length_map] at e
      exact e
    · have hb := hblk i (by rw [List.length_map]; exact hi)
      simp only [List.getElem_map] at hb
      exact hb.2
  ·
    rw [show keyOf 5 4 = .kTypes by decide] at hf
    cases hf
    obtain ⟨vs, os, ot, rfl, hmm, hin, hcnt, -, hblk⟩ := valAt4 rfl hv
    obtain ⟨ys, hy, hos⟩ := decodeList_of (s := 1) decodeK_ty hmm
    simp only [Field.of, hy, Option.map_some] at hr
    cases hr
    subst hos
    refine ⟨fun h => hp.ctors (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun h => hp.recs (by rwa [testBit_or_pow_ne (by decide)] at h),
      fun _ => ⟨ot, hin, ?_, fun i hi => ?_⟩⟩
    · have e : wn (areaOf 5 c).W (o + (rowOf 5 4).off + 1) = (ys.map ObjRec.ty).length := hcnt
      rw [List.length_map] at e
      exact e
    · have hb := hblk i (by rw [List.length_map]; exact hi)
      simp only [List.getElem_map] at hb
      exact hb.2

theorem final_ind {c : Cells} {o : Nat} {kvs : List (String × Json)} {seen : UInt32} {st : (kindOf 5).σ}
    (h : decodeMembers (kindOf 5).fields kvs 0 (kindOf 5).init = .ok (seen, st)) (hm : MembersAt 5 c o kvs)
    (hreq : seen &&& (kindOf 5).req = (kindOf 5).req) (_hw0 : wn (areaOf 5 c).W o = seen.toNat) :
    BlockAt 5 c.LA c.IA c.RA o ((kindOf 5).fin st) := by
  have hp : IndP c o seen.toNat st :=
    part_gen (k := 5) (by decide) (by decide) (IndP c o) indP_step kvs 0 (kindOf 5).init seen st
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ h hm
  have hr := req_nat hreq
  have hr' : seen.toNat &&& 26 = 26 := hr
  rcases st with ⟨cs, rs, ts⟩
  exact ⟨rfl, hp.types (testBit_of_req hr' (by decide)), hp.ctors (testBit_of_req hr' (by decide)),
    hp.recs (testBit_of_req hr' (by decide))⟩

end ConLecheX86.Prove.F1.Obj
