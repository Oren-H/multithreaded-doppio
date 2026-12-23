import ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.Prove.F1.Canon

open ConLeche ConLeche.Json ConLeche.Frontend

/-- `{"in":` -/
def kIn : List UInt8 := [0x7B, 0x22, 0x69, 0x6E, 0x22, 0x3A]

/-- `,"str":{"pre":` -/
def kStrPre : List UInt8 := [0x2C, 0x22, 0x73, 0x74, 0x72, 0x22, 0x3A, 0x7B, 0x22, 0x70, 0x72, 0x65, 0x22, 0x3A]

/-- `,"str":"` -/
def kStrStr : List UInt8 := [0x2C, 0x22, 0x73, 0x74, 0x72, 0x22, 0x3A, 0x22]

def kStrEnd : List UInt8 := [0x22, 0x7D, 0x7D]

/-- `,"num":{"i":` -/
def kNumI : List UInt8 := [0x2C, 0x22, 0x6E, 0x75, 0x6D, 0x22, 0x3A, 0x7B, 0x22, 0x69, 0x22, 0x3A]

/-- `,"pre":` -/
def kPre : List UInt8 := [0x2C, 0x22, 0x70, 0x72, 0x65, 0x22, 0x3A]

/-- `{"const":{"name":` -/
def kConst : List UInt8 :=
  [0x7B, 0x22, 0x63, 0x6F, 0x6E, 0x73, 0x74, 0x22, 0x3A, 0x7B, 0x22, 0x6E, 0x61, 0x6D, 0x65, 0x22, 0x3A]

/-- `,"us":[` -/
def kUs : List UInt8 := [0x2C, 0x22, 0x75, 0x73, 0x22, 0x3A, 0x5B]

/-- `{"in":I,"str":{"pre":P,"str":"S"}}` -/
def strLine (sI sP sS : List UInt8) : List UInt8 := kIn ++ sI ++ kStrPre ++ sP ++ kStrStr ++ sS ++ kStrEnd

/-- `{"in":I,"num":{"i":K,"pre":P}}` -/
def numLine (sI sK sP : List UInt8) : List UInt8 := kIn ++ sI ++ kNumI ++ sK ++ kPre ++ sP ++ kEnd2

/-- `{"const":{"name":N,"us":[U]},"ie":I}` -/
def constLine (sN sU sI : List UInt8) : List UInt8 := kConst ++ sN ++ kUs ++ sU ++ 0x5D :: kIe ++ sI ++ kEnd1

theorem sIn : StringText (0x22 :: [0x69, 0x6E] ++ [0x22]) "in" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sStr : StringText (0x22 :: [0x73, 0x74, 0x72] ++ [0x22]) "str" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sNum : StringText (0x22 :: [0x6E, 0x75, 0x6D] ++ [0x22]) "num" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sPre : StringText (0x22 :: [0x70, 0x72, 0x65] ++ [0x22]) "pre" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sI1 : StringText (0x22 :: [0x69] ++ [0x22]) "i" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sConst : StringText (0x22 :: [0x63, 0x6F, 0x6E, 0x73, 0x74] ++ [0x22]) "const" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sUs : StringText (0x22 :: [0x75, 0x73] ++ [0x22]) "us" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)

theorem key_in : Key.ofString "in" = .kIn := by decide
theorem key_str : Key.ofString "str" = .kStr := by decide
theorem key_num : Key.ofString "num" = .kNum := by decide
theorem key_pre : Key.ofString "pre" = .kPre := by decide
theorem key_i : Key.ofString "i" = .kI := by decide
theorem key_const : Key.ofString "const" = .kConst := by decide
theorem key_us : Key.ofString "us" = .kUs := by decide

theorem strLine_record {sI sP sS : List UInt8} {i p : Nat} {x : String} (hI : NumberText sI (i : Int))
    (hP : NumberText sP (p : Int)) (hS : StringText (0x22 :: sS ++ [0x22]) x) :
    lineRecord (strLine sI sP sS) = some (.name i (.str p x)) := by
  rw [lineRecord_eq_some_iff]
  refine ⟨.obj [("in", .num (i : Int)), ("str", .obj [("pre", .num (p : Int)), ("str", .str x)])], ?_, ?_⟩
  · refine textBytes_of_eq (text_of_value (obj_value
      (members_cons (member sIn (ValueText.num hI))
        (MembersText.one (member sStr (obj_value
          (members_cons (member sPre (ValueText.num hP)) (MembersText.one (member sStr (ValueText.str hS)))))))))) ?_
    simp [strLine, kIn, kStrPre, kStrStr, kStrEnd]
  · simp [decodeLine, decodeLineMembers, decodeLineMember, key_in, key_str, key_pre, decodeStrName,
      decodeObject, decodeMembers, strNameFields, Field.of, Json.nat?, Json.str?, closeLine, LinePayload.isAbsent, bind,
      Except.bind, pure, Except.pure]

theorem numLine_record {sI sK sP : List UInt8} {i k p : Nat} (hI : NumberText sI (i : Int))
    (hK : NumberText sK (k : Int)) (hP : NumberText sP (p : Int)) :
    lineRecord (numLine sI sK sP) = some (.name i (.num p k)) := by
  rw [lineRecord_eq_some_iff]
  refine ⟨.obj [("in", .num (i : Int)), ("num", .obj [("i", .num (k : Int)), ("pre", .num (p : Int))])], ?_, ?_⟩
  · refine textBytes_of_eq (text_of_value (obj_value
      (members_cons (member sIn (ValueText.num hI))
        (MembersText.one (member sNum (obj_value
          (members_cons (member sI1 (ValueText.num hK)) (MembersText.one (member sPre (ValueText.num hP)))))))))) ?_
    simp [numLine, kIn, kNumI, kPre, kEnd2]
  · simp [decodeLine, decodeLineMembers, decodeLineMember, key_in, key_num, key_i, key_pre, decodeNumName,
      decodeObject, decodeMembers, numNameFields, Field.of, Json.nat?, closeLine, LinePayload.isAbsent, bind,
      Except.bind, pure, Except.pure]

/-! ## A list of numbers -/

/-- The text of a list's elements: number tokens with a comma between two of them, no whitespace. -/
inductive UsText : List UInt8 → List Nat → Prop
  | nil : UsText [] []
  | one {s : List UInt8} {u : Nat} : NumberText s (u : Int) → UsText s [u]
  | cons {s t : List UInt8} {u v : Nat} {us : List Nat} : NumberText s (u : Int) → UsText t (v :: us) →
      UsText (s ++ 0x2C :: t) (u :: v :: us)

/-- A natural number as a JSON value. -/
def numJ (u : Nat) : Json := .num (u : Int)

/-- One more element behind a list that is not empty. -/
theorem UsText.snoc {s t : List UInt8} {us : List Nat} {v : Nat} (h : UsText s us) (hne : us ≠ [])
    (hv : NumberText t (v : Int)) : UsText (s ++ 0x2C :: t) (us ++ [v]) := by
  induction h with
  | nil => exact absurd rfl hne
  | one hs => exact .cons hs (.one hv)
  | @cons s' t' u w us' hs ht ih =>
    have h1 := ih (by simp)
    simp only [List.append_assoc, List.cons_append]
    exact .cons hs h1

theorem UsText.elements {s : List UInt8} {us : List Nat} (h : UsText s us) (hne : us ≠ []) :
    ElementsText s (us.map numJ) := by
  induction h with
  | nil => exact absurd rfl hne
  | one hs => exact .one (.num hs)
  | @cons s' t' u w us' hs ht ih =>
    have h := ElementsText.cons (ValueText.num hs) ws_nil ws_nil (ih (by simp))
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at h
    exact h

theorem UsText.value {s : List UInt8} {us : List Nat} (h : UsText s us) :
    ValueText (0x5B :: s ++ [0x5D]) (.arr (us.map numJ)) := by
  by_cases hne : us = []
  · subst hne
    cases h
    exact ValueText.emptyArr ws_nil
  · have h1 := ValueText.arr ws_nil (h.elements hne) ws_nil
    simp only [List.append_nil, List.cons_append, List.nil_append] at h1
    exact h1

theorem natList_nums (us : List Nat) : Json.natList? (.arr (us.map numJ)) = some us := by
  unfold Json.natList?
  induction us with
  | nil => rfl
  | cons u us ih => simp_all [List.mapM_cons, Json.nat?, numJ]

theorem constLine_record {sN sU sI : List UInt8} {n i : Nat} {us : List Nat} (hN : NumberText sN (n : Int))
    (hU : UsText sU us) (hI : NumberText sI (i : Int)) :
    lineRecord (constLine sN sU sI) = some (.expr i (.const n us)) := by
  rw [lineRecord_eq_some_iff]
  refine ⟨.obj [("const", .obj [("name", .num (n : Int)), ("us", .arr (us.map numJ))]), ("ie", .num (i : Int))],
    ?_, ?_⟩
  · refine textBytes_of_eq (text_of_value (obj_value
      (members_cons (member sConst (obj_value
          (members_cons (member sName (ValueText.num hN)) (MembersText.one (member sUs hU.value)))))
        (MembersText.one (member sIe (ValueText.num hI)))))) ?_
    simp [constLine, kConst, kUs, kIe, kEnd1]
  · simp [decodeLine, decodeLineMembers, decodeLineMember, key_const, key_name, key_us, key_ie, decodeConst,
      decodeObject, decodeMembers, constFields, Field.of, Json.nat?, natList_nums, closeLine, LinePayload.isAbsent, bind,
      Except.bind, pure, Except.pure]

end ConLecheX86.Prove.F1.Canon
