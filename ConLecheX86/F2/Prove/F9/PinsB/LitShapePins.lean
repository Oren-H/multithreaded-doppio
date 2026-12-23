-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeVals
import ConLeche.Kernel.FEnv
import ConLeche.Verify.EnvPreds

open ConLeche

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape

/-! ## The pinned types -/

def eNat : Expr := .const natName []
def eSort1 : Expr := .sort (.succ .zero)
def eNatSucc : Expr := .forallE (.const natName []) (.const natName [])
def eStrOfBA : Expr :=
  .forallE (.const byteArrayName [])
    (.forallE (.app (.const byteArrayIsValidUTF8Name []) (.bvar 0)) (.const stringName []))
def eBAMk : Expr := .forallE (.app (.const arrayName [.zero]) (.const uint8Name [])) (.const byteArrayName [])
def eU8OfNat : Expr := .forallE (.const natName []) (.const uint8Name [])
def eList : Expr := .forallE (.sort (.succ (.param uN))) (.sort (.succ (.param uN)))
def eListNil : Expr := .forallE (.sort (.succ (.param uN))) (.app (.const listName [.param uN]) (.bvar 0))
def eListCons : Expr := .forallE (.sort (.succ (.param uN)))
  (.forallE (.bvar 0) (.forallE (.app (.const listName [.param uN]) (.bvar 1))
    (.app (.const listName [.param uN]) (.bvar 2))))
def eArrMk : Expr := .forallE (.sort (.succ (.param uN)))
  (.forallE (.app (.const listName [.param uN]) (.bvar 0)) (.app (.const arrayName [.param uN]) (.bvar 1)))

/-- **The table**: the rows `shapes` with the names and the types their slots hold. -/
def pinTbl : List ShapeV :=
  [⟨⟨3, 73, false⟩, natName, eSort1⟩, ⟨⟨4, 69, false⟩, natZeroName, eNat⟩, ⟨⟨5, 74, false⟩, natSuccName, eNatSucc⟩,
    ⟨⟨16, 73, false⟩, stringName, eSort1⟩, ⟨⟨100, 1704, false⟩, stringOfByteArrayName, eStrOfBA⟩,
    ⟨⟨18, 77, true⟩, listName, eList⟩, ⟨⟨19, 78, true⟩, listNilName, eListNil⟩,
    ⟨⟨20, 79, true⟩, listConsName, eListCons⟩, ⟨⟨94, 73, false⟩, byteArrayName, eSort1⟩,
    ⟨⟨95, 1696, false⟩, byteArrayMkName, eBAMk⟩, ⟨⟨96, 77, true⟩, arrayName, eList⟩,
    ⟨⟨97, 1697, true⟩, arrayMkName, eArrMk⟩, ⟨⟨98, 73, false⟩, uint8Name, eSort1⟩,
    ⟨⟨99, 1698, false⟩, uint8OfNatName, eU8OfNat⟩]

theorem pinTbl_rows : pinTbl.map (·.s) = shapes := rfl

/-! ## The checks at one name -/

theorem natSucc_k0 (v : ConstantVal) :
    natSuccOk (some (.ctorInfo v 0 1 natName)) = k0 v eNatSucc := by
  simp only [natSuccOk, k0]
  congr 1
  split
  · rename_i c1 c2 heq; rw [heq, Bool.eq_iff_iff]; simp [eNatSucc]
  · rename_i hne; symm; rw [beq_eq_false_iff_ne]; intro he; exact hne _ _ he

theorem baMk_k0 (v : ConstantVal) : byteArrayMkTyOk (some (.axiomInfo v)) = k0 v eBAMk := by
  simp only [byteArrayMkTyOk, k0, ConstantInfo.toConstantVal]
  congr 1
  split
  · rename_i a1 us1 u1 b1 heq; rw [heq, Bool.eq_iff_iff]; simp [eBAMk, and_assoc]
  · rename_i hne; symm; rw [beq_eq_false_iff_ne]; intro he; exact hne _ _ _ _ he

theorem u8OfNat_k0 (v : ConstantVal) : uint8OfNatTyOk (some (.axiomInfo v)) = k0 v eU8OfNat := by
  simp only [uint8OfNatTyOk, k0, ConstantInfo.toConstantVal]
  congr 1
  split
  · rename_i c1 c2 heq; rw [heq, Bool.eq_iff_iff]; simp [eU8OfNat]
  · rename_i hne; symm; rw [beq_eq_false_iff_ne]; intro he; exact hne _ _ he

theorem inst_eList (p : Name) : eList.instantiateLevelParams [uN] [.param p] =
    .forallE (.sort (.succ (.param p))) (.sort (.succ (.param p))) := rfl

theorem inst_eListNil (p : Name) : eListNil.instantiateLevelParams [uN] [.param p] =
    .forallE (.sort (.succ (.param p))) (.app (.const listName [.param p]) (.bvar 0)) := rfl

theorem inst_eListCons (p : Name) : eListCons.instantiateLevelParams [uN] [.param p] =
    .forallE (.sort (.succ (.param p)))
      (.forallE (.bvar 0) (.forallE (.app (.const listName [.param p]) (.bvar 1))
        (.app (.const listName [.param p]) (.bvar 2)))) := rfl

theorem inst_eArrMk (p : Name) : eArrMk.instantiateLevelParams [uN] [.param p] =
    .forallE (.sort (.succ (.param p)))
      (.forallE (.app (.const listName [.param p]) (.bvar 0)) (.app (.const arrayName [.param p]) (.bvar 1))) := rfl

theorem list_k1 (v : ConstantVal) : listTyOk (some (.axiomInfo v)) = k1 uN v eList := by
  simp only [listTyOk, k1, ConstantInfo.toConstantVal]
  generalize v.levelParams = ps
  rcases ps with _ | ⟨p, _ | ⟨q, l⟩⟩
  · rfl
  rotate_left
  · rfl
  dsimp only
  rw [inst_eList]
  split
  · rename_i u1 u2 heq; rw [heq, Bool.eq_iff_iff]; simp
  · rename_i hne; symm; rw [beq_eq_false_iff_ne]; intro he; exact hne _ _ he

theorem array_k1 (v : ConstantVal) : arrayTyOk (some (.axiomInfo v)) = k1 uN v eList := by
  simp only [arrayTyOk, k1, ConstantInfo.toConstantVal]
  generalize v.levelParams = ps
  rcases ps with _ | ⟨p, _ | ⟨q, l⟩⟩
  · rfl
  rotate_left
  · rfl
  dsimp only
  rw [inst_eList]
  split
  · rename_i u1 u2 heq; rw [heq, Bool.eq_iff_iff]; simp
  · rename_i hne; symm; rw [beq_eq_false_iff_ne]; intro he; exact hne _ _ he

theorem listNil_k1 (v : ConstantVal) : listNilTyOk (some (.axiomInfo v)) = k1 uN v eListNil := by
  simp only [listNilTyOk, k1, ConstantInfo.toConstantVal]
  generalize v.levelParams = ps
  rcases ps with _ | ⟨p, _ | ⟨q, l⟩⟩
  · rfl
  rotate_left
  · rfl
  dsimp only
  rw [inst_eListNil]
  split
  · rename_i u1 l12 us1 heq; rw [heq, Bool.eq_iff_iff]; simp [and_assoc]
  · rename_i hne; symm; rw [beq_eq_false_iff_ne]; intro he; exact hne _ _ _ he

theorem listCons_k1 (v : ConstantVal) : listConsTyOk (some (.axiomInfo v)) = k1 uN v eListCons := by
  simp only [listConsTyOk, k1, ConstantInfo.toConstantVal]
  generalize v.levelParams = ps
  rcases ps with _ | ⟨p, _ | ⟨q, l⟩⟩
  · rfl
  rotate_left
  · rfl
  dsimp only
  rw [inst_eListCons]
  split
  · rename_i u1 l12 us1 l2 us2 heq
    rw [heq, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, Expr.forallE.injEq, Expr.sort.injEq, Expr.app.injEq,
      Expr.const.injEq, and_true, true_and]
    constructor
    · intro hh; simp only [hh, and_self]
    · intro hh; simp only [hh, and_self]
  · rename_i hne; symm; rw [beq_eq_false_iff_ne]; intro he; exact hne _ _ _ _ _ he

theorem arrMk_k1 (v : ConstantVal) : arrayMkTyOk (some (.axiomInfo v)) = k1 uN v eArrMk := by
  simp only [arrayMkTyOk, k1, ConstantInfo.toConstantVal]
  generalize v.levelParams = ps
  rcases ps with _ | ⟨p, _ | ⟨q, l⟩⟩
  · rfl
  rotate_left
  · rfl
  dsimp only
  rw [inst_eArrMk]
  split
  · rename_i u1 l1 us1 a1 us2 heq
    rw [heq, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, Expr.forallE.injEq, Expr.sort.injEq, Expr.app.injEq,
      Expr.const.injEq, and_true]
    constructor
    · intro hh; simp only [hh, and_self]
    · intro hh; simp only [hh, and_self]
  · rename_i hne; symm; rw [beq_eq_false_iff_ne]; intro he; exact hne _ _ _ _ _ he

/-! ## The whole check -/

theorem litShapeOk_ite (v : ConstantVal) : litShapeOk (.axiomInfo v) =
    if v.name = natName then natIndOk (some (.indInfo v {}))
    else if v.name = natZeroName then natZeroOk (some (.ctorInfo v 0 0 natName))
    else if v.name = natSuccName then natSuccOk (some (.ctorInfo v 0 1 natName))
    else if v.name = stringName then stringTyOk (some (.axiomInfo v))
    else if v.name = stringOfByteArrayName then stringOfByteArrayTyOk (some (.axiomInfo v))
    else if v.name = listName then listTyOk (some (.axiomInfo v))
    else if v.name = listNilName then listNilTyOk (some (.axiomInfo v))
    else if v.name = listConsName then listConsTyOk (some (.axiomInfo v))
    else if v.name = byteArrayName then byteArrayTyOk (some (.axiomInfo v))
    else if v.name = byteArrayMkName then byteArrayMkTyOk (some (.axiomInfo v))
    else if v.name = arrayName then arrayTyOk (some (.axiomInfo v))
    else if v.name = arrayMkName then arrayMkTyOk (some (.axiomInfo v))
    else if v.name = uint8Name then uint8TyOk (some (.axiomInfo v))
    else if v.name = uint8OfNatName then uint8OfNatTyOk (some (.axiomInfo v))
    else true := rfl

/-- **con-leche's `litShapeOk` is the check of the table.** -/
theorem litShapeOk_eq (v : ConstantVal) : litShapeOk (.axiomInfo v) = shapeOkV uN pinTbl v := by
  rw [litShapeOk_ite]
  unfold shapeOkV pinTbl
  by_cases h1 : v.name = natName
  · rw [ite_eq_left h1, List.find?_cons_of_pos (by simp [h1])]; rfl
  rw [ite_eq_right h1, List.find?_cons_of_neg (by simpa using Ne.symm h1)]
  by_cases h2 : v.name = natZeroName
  · rw [ite_eq_left h2, List.find?_cons_of_pos (by simp [h2])]; rfl
  rw [ite_eq_right h2, List.find?_cons_of_neg (by simpa using Ne.symm h2)]
  by_cases h3 : v.name = natSuccName
  · rw [ite_eq_left h3, List.find?_cons_of_pos (by simp [h3])]; exact natSucc_k0 v
  rw [ite_eq_right h3, List.find?_cons_of_neg (by simpa using Ne.symm h3)]
  by_cases h4 : v.name = stringName
  · rw [ite_eq_left h4, List.find?_cons_of_pos (by simp [h4])]; rfl
  rw [ite_eq_right h4, List.find?_cons_of_neg (by simpa using Ne.symm h4)]
  by_cases h5 : v.name = stringOfByteArrayName
  · rw [ite_eq_left h5, List.find?_cons_of_pos (by simp [h5])]; rfl
  rw [ite_eq_right h5, List.find?_cons_of_neg (by simpa using Ne.symm h5)]
  by_cases h6 : v.name = listName
  · rw [ite_eq_left h6, List.find?_cons_of_pos (by simp [h6])]; exact list_k1 v
  rw [ite_eq_right h6, List.find?_cons_of_neg (by simpa using Ne.symm h6)]
  by_cases h7 : v.name = listNilName
  · rw [ite_eq_left h7, List.find?_cons_of_pos (by simp [h7])]; exact listNil_k1 v
  rw [ite_eq_right h7, List.find?_cons_of_neg (by simpa using Ne.symm h7)]
  by_cases h8 : v.name = listConsName
  · rw [ite_eq_left h8, List.find?_cons_of_pos (by simp [h8])]; exact listCons_k1 v
  rw [ite_eq_right h8, List.find?_cons_of_neg (by simpa using Ne.symm h8)]
  by_cases h9 : v.name = byteArrayName
  · rw [ite_eq_left h9, List.find?_cons_of_pos (by simp [h9])]; rfl
  rw [ite_eq_right h9, List.find?_cons_of_neg (by simpa using Ne.symm h9)]
  by_cases h10 : v.name = byteArrayMkName
  · rw [ite_eq_left h10, List.find?_cons_of_pos (by simp [h10])]; exact baMk_k0 v
  rw [ite_eq_right h10, List.find?_cons_of_neg (by simpa using Ne.symm h10)]
  by_cases h11 : v.name = arrayName
  · rw [ite_eq_left h11, List.find?_cons_of_pos (by simp [h11])]; exact array_k1 v
  rw [ite_eq_right h11, List.find?_cons_of_neg (by simpa using Ne.symm h11)]
  by_cases h12 : v.name = arrayMkName
  · rw [ite_eq_left h12, List.find?_cons_of_pos (by simp [h12])]; exact arrMk_k1 v
  rw [ite_eq_right h12, List.find?_cons_of_neg (by simpa using Ne.symm h12)]
  by_cases h13 : v.name = uint8Name
  · rw [ite_eq_left h13, List.find?_cons_of_pos (by simp [h13])]; rfl
  rw [ite_eq_right h13, List.find?_cons_of_neg (by simpa using Ne.symm h13)]
  by_cases h14 : v.name = uint8OfNatName
  · rw [ite_eq_left h14, List.find?_cons_of_pos (by simp [h14])]; exact u8OfNat_k0 v
  rw [ite_eq_right h14, List.find?_cons_of_neg (by simpa using Ne.symm h14)]
  rfl

end ConLecheX86.F2.Prove.F9.PinsB.LitShape
