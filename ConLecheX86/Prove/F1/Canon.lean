-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F1.LineSchema
import ConLeche.Verify.Scan.Proof.Line
import ConLeche.Json.Text
import ConLeche.Verify.Scan.Proof.JsonParseCorrect
import ConLeche.Verify.Scan.Spec.Line
import ConLeche.Frontend.Scan.Records

namespace ConLecheX86.Prove.F1.Canon

open ConLeche ConLeche.Json ConLeche.Frontend

/-! ## The byte pieces of the three line forms -/

/-- `{"app":{"arg":` -/
def kApp0 : List UInt8 :=
  [0x7B, 0x22, 0x61, 0x70, 0x70, 0x22, 0x3A, 0x7B, 0x22, 0x61, 0x72, 0x67, 0x22, 0x3A]

/-- `,"fn":` -/
def kApp1 : List UInt8 := [0x2C, 0x22, 0x66, 0x6E, 0x22, 0x3A]

/-- `},"ie":` -/
def kIe : List UInt8 := [0x7D, 0x2C, 0x22, 0x69, 0x65, 0x22, 0x3A]

def kEnd1 : List UInt8 := [0x7D]

/-- `{"ie":` -/
def kLam0 : List UInt8 := [0x7B, 0x22, 0x69, 0x65, 0x22, 0x3A]

/-- `,"lam":{"binderInfo":"` -/
def kLam1 : List UInt8 :=
  [0x2C, 0x22, 0x6C, 0x61, 0x6D, 0x22, 0x3A, 0x7B, 0x22, 0x62, 0x69, 0x6E, 0x64, 0x65, 0x72, 0x49, 0x6E,
   0x66, 0x6F, 0x22, 0x3A, 0x22]

/-- `","body":` -/
def kBody : List UInt8 := [0x22, 0x2C, 0x22, 0x62, 0x6F, 0x64, 0x79, 0x22, 0x3A]

/-- `,"name":` -/
def kName : List UInt8 := [0x2C, 0x22, 0x6E, 0x61, 0x6D, 0x65, 0x22, 0x3A]

/-- `,"type":` -/
def kType : List UInt8 := [0x2C, 0x22, 0x74, 0x79, 0x70, 0x65, 0x22, 0x3A]

def kEnd2 : List UInt8 := [0x7D, 0x7D]

/-- `{"forallE":{"binderInfo":"` -/
def kPi0 : List UInt8 :=
  [0x7B, 0x22, 0x66, 0x6F, 0x72, 0x61, 0x6C, 0x6C, 0x45, 0x22, 0x3A, 0x7B, 0x22, 0x62, 0x69, 0x6E, 0x64,
   0x65, 0x72, 0x49, 0x6E, 0x66, 0x6F, 0x22, 0x3A, 0x22]

/-- The bytes of a binder-info spelling, the JSON string's content without its quotes: `default`,
`implicit`, `strictImplicit`, `instImplicit`. -/
def biText : BinderInfoRec → List UInt8
  | .default => [0x64, 0x65, 0x66, 0x61, 0x75, 0x6C, 0x74]
  | .implicit => [0x69, 0x6D, 0x70, 0x6C, 0x69, 0x63, 0x69, 0x74]
  | .strictImplicit =>
    [0x73, 0x74, 0x72, 0x69, 0x63, 0x74, 0x49, 0x6D, 0x70, 0x6C, 0x69, 0x63, 0x69, 0x74]
  | .instImplicit => [0x69, 0x6E, 0x73, 0x74, 0x49, 0x6D, 0x70, 0x6C, 0x69, 0x63, 0x69, 0x74]

/-- `{"app":{"arg":A,"fn":F},"ie":I}` -/
def appLine (sA sF sI : List UInt8) : List UInt8 := kApp0 ++ sA ++ kApp1 ++ sF ++ kIe ++ sI ++ kEnd1

/-- `{"ie":I,"lam":{"binderInfo":"BI","body":B,"name":N,"type":T}}` -/
def lamLine (sI : List UInt8) (bi : BinderInfoRec) (sB sN sT : List UInt8) : List UInt8 :=
  kLam0 ++ sI ++ kLam1 ++ biText bi ++ kBody ++ sB ++ kName ++ sN ++ kType ++ sT ++ kEnd2

/-- `{"forallE":{"binderInfo":"BI","body":B,"name":N,"type":T},"ie":I}` -/
def piLine (bi : BinderInfoRec) (sB sN sT sI : List UInt8) : List UInt8 :=
  kPi0 ++ biText bi ++ kBody ++ sB ++ kName ++ sN ++ kType ++ sT ++ kIe ++ sI ++ kEnd1

/-! ## The grammar without whitespace -/

theorem ws_nil : Ws [] := fun _ h => nomatch h

/-- A string of plain characters (no escape) is its characters' UTF-8 bytes between quotes. -/
theorem stringText_plain (s : String) (bytes : List UInt8)
    (hb : s.toList.flatMap String.utf8EncodeChar = bytes) (hp : ∀ c ∈ s.toList, PlainChar c) :
    StringText (0x22 :: bytes ++ [0x22]) s := by
  have h := StringText.mk (strChars_flatMap s.toList hp)
  rw [hb, String.ofList_toList] at h
  exact h

/-- `key:value` with no whitespace. -/
theorem member {k s : List UInt8} {key : String} {v : Json} (hk : StringText k key) (hv : ValueText s v) :
    MemberText (k ++ 0x3A :: s) (key, v) := by
  have h := MemberText.mk hk ws_nil ws_nil hv
  simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at h
  exact h

/-- `member,members` with no whitespace. -/
theorem members_cons {s t : List UInt8} {kv : String × Json} {kvs : List (String × Json)}
    (hs : MemberText s kv) (ht : MembersText t kvs) : MembersText (s ++ 0x2C :: t) (kv :: kvs) := by
  have h := MembersText.cons hs ws_nil ws_nil ht
  simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at h
  exact h

/-- `{members}` with no whitespace. -/
theorem obj_value {s : List UInt8} {kvs : List (String × Json)} (h : MembersText s kvs) :
    ValueText (0x7B :: s ++ [0x7D]) (.obj kvs) := by
  have h := ValueText.obj ws_nil h ws_nil
  simp only [List.append_nil, List.cons_append, List.nil_append] at h
  exact h

/-- A value with no whitespace around it is a JSON text. -/
theorem text_of_value {s : List UInt8} {v : Json} (h : ValueText s v) : TextBytes s v := by
  have h := TextBytes.mk ws_nil h ws_nil
  simp only [List.append_nil, List.nil_append] at h
  exact h

theorem textBytes_of_eq {l l' : List UInt8} {v : Json} (h : TextBytes l v) (e : l = l') : TextBytes l' v :=
  e ▸ h

/-! ## The keys and the binder-info spellings -/

theorem sApp : StringText (0x22 :: [0x61, 0x70, 0x70] ++ [0x22]) "app" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sArg : StringText (0x22 :: [0x61, 0x72, 0x67] ++ [0x22]) "arg" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sFn : StringText (0x22 :: [0x66, 0x6E] ++ [0x22]) "fn" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sIe : StringText (0x22 :: [0x69, 0x65] ++ [0x22]) "ie" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sLam : StringText (0x22 :: [0x6C, 0x61, 0x6D] ++ [0x22]) "lam" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sForallE : StringText (0x22 :: [0x66, 0x6F, 0x72, 0x61, 0x6C, 0x6C, 0x45] ++ [0x22]) "forallE" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sBinderInfo :
    StringText (0x22 :: [0x62, 0x69, 0x6E, 0x64, 0x65, 0x72, 0x49, 0x6E, 0x66, 0x6F] ++ [0x22]) "binderInfo" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sBody : StringText (0x22 :: [0x62, 0x6F, 0x64, 0x79] ++ [0x22]) "body" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sName : StringText (0x22 :: [0x6E, 0x61, 0x6D, 0x65] ++ [0x22]) "name" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)
theorem sType : StringText (0x22 :: [0x74, 0x79, 0x70, 0x65] ++ [0x22]) "type" :=
  stringText_plain _ _ (by decide) (by unfold PlainChar; decide)

/-- The spelling of a binder info, as a string. -/
def biStr : BinderInfoRec → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

theorem sBi (bi : BinderInfoRec) : StringText (0x22 :: biText bi ++ [0x22]) (biStr bi) := by
  cases bi <;> exact stringText_plain _ _ (by decide) (by unfold PlainChar; decide)

theorem biStr_ofString (bi : BinderInfoRec) : BinderInfoRec.ofString? (biStr bi) = some bi := by
  cases bi <;> rfl

theorem key_app : Key.ofString "app" = .kApp := by decide
theorem key_arg : Key.ofString "arg" = .kArg := by decide
theorem key_fn : Key.ofString "fn" = .kFn := by decide
theorem key_ie : Key.ofString "ie" = .kIe := by decide
theorem key_lam : Key.ofString "lam" = .kLam := by decide
theorem key_forallE : Key.ofString "forallE" = .kForallE := by decide
theorem key_binderInfo : Key.ofString "binderInfo" = .kBinderInfo := by decide
theorem key_body : Key.ofString "body" = .kBody := by decide
theorem key_name : Key.ofString "name" = .kName := by decide
theorem key_type : Key.ofString "type" = .kType := by decide

/-! ## The three records -/

theorem appLine_record {sA sF sI : List UInt8} {a f i : Nat}
    (hA : NumberText sA (a : Int)) (hF : NumberText sF (f : Int)) (hI : NumberText sI (i : Int)) :
    lineRecord (appLine sA sF sI) = some (.expr i (.app f a)) := by
  rw [lineRecord_eq_some_iff]
  refine ⟨.obj [("app", .obj [("arg", .num (a : Int)), ("fn", .num (f : Int))]), ("ie", .num (i : Int))],
    ?_, ?_⟩
  · refine textBytes_of_eq (text_of_value (obj_value
      (members_cons (member sApp (obj_value
          (members_cons (member sArg (ValueText.num hA)) (MembersText.one (member sFn (ValueText.num hF))))))
        (MembersText.one (member sIe (ValueText.num hI)))))) ?_
    simp [appLine, kApp0, kApp1, kIe, kEnd1]
  · simp [decodeLine, decodeLineMembers, decodeLineMember, key_app, key_arg, key_fn, key_ie, decodeApp,
      decodeObject, decodeMembers, appFields, Field.of, Json.nat?, closeLine, LinePayload.isAbsent, bind,
      Except.bind, pure, Except.pure]

theorem lamLine_record {sI sB sN sT : List UInt8} {i b n t : Nat}
    (hI : NumberText sI (i : Int)) (hB : NumberText sB (b : Int)) (hN : NumberText sN (n : Int))
    (hT : NumberText sT (t : Int)) (bi : BinderInfoRec) :
    lineRecord (lamLine sI bi sB sN sT) = some (.expr i (.lam n bi t b)) := by
  rw [lineRecord_eq_some_iff]
  refine ⟨.obj [("ie", .num (i : Int)), ("lam", .obj [("binderInfo", .str (biStr bi)), ("body", .num (b : Int)),
    ("name", .num (n : Int)), ("type", .num (t : Int))])], ?_, ?_⟩
  · refine textBytes_of_eq (text_of_value (obj_value
      (members_cons (member sIe (ValueText.num hI))
        (MembersText.one (member sLam (obj_value
          (members_cons (member sBinderInfo (ValueText.str (sBi bi)))
            (members_cons (member sBody (ValueText.num hB))
              (members_cons (member sName (ValueText.num hN))
                (MembersText.one (member sType (ValueText.num hT)))))))))))) ?_
    simp [lamLine, kLam0, kLam1, kBody, kName, kType, kEnd2]
  · simp [decodeLine, decodeLineMembers, decodeLineMember, key_ie, key_lam, key_binderInfo, key_body,
      key_name, key_type, decodeLam, decodeObject, decodeMembers, binderFields, Field.of, Json.nat?,
      Json.binderInfo?, binderInfoOfString_spec, biStr_ofString, closeLine, LinePayload.isAbsent, bind, Except.bind, pure, Except.pure]

theorem piLine_record {sI sB sN sT : List UInt8} {i b n t : Nat}
    (hI : NumberText sI (i : Int)) (hB : NumberText sB (b : Int)) (hN : NumberText sN (n : Int))
    (hT : NumberText sT (t : Int)) (bi : BinderInfoRec) :
    lineRecord (piLine bi sB sN sT sI) = some (.expr i (.forallE n bi t b)) := by
  rw [lineRecord_eq_some_iff]
  refine ⟨.obj [("forallE", .obj [("binderInfo", .str (biStr bi)), ("body", .num (b : Int)),
    ("name", .num (n : Int)), ("type", .num (t : Int))]), ("ie", .num (i : Int))], ?_, ?_⟩
  · refine textBytes_of_eq (text_of_value (obj_value
      (members_cons (member sForallE (obj_value
          (members_cons (member sBinderInfo (ValueText.str (sBi bi)))
            (members_cons (member sBody (ValueText.num hB))
              (members_cons (member sName (ValueText.num hN))
                (MembersText.one (member sType (ValueText.num hT))))))))
        (MembersText.one (member sIe (ValueText.num hI)))))) ?_
    simp [piLine, kPi0, kBody, kName, kType, kIe, kEnd1]
  · simp [decodeLine, decodeLineMembers, decodeLineMember, key_ie, key_forallE, key_binderInfo, key_body,
      key_name, key_type, decodeForall, decodeObject, decodeMembers, binderFields, Field.of, Json.nat?,
      Json.binderInfo?, binderInfoOfString_spec, biStr_ofString, closeLine, LinePayload.isAbsent, bind, Except.bind, pure, Except.pure]

end ConLecheX86.Prove.F1.Canon
