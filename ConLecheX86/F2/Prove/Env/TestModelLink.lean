import ConLecheX86.F2.Prove.Env.TestModel
import ConLecheX86.M4a.LitTableLink
import ConLecheX86.M4a.PinnedLink

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Env.Tests

variable {st : Store} {V : EnvV} {env : Env}

/-! ## A stored constant -/

/-- The code of a constant's kind, on con-leche's record. -/
def kindC : ConstantInfo → Nat
  | .axiomInfo _ => 1
  | .defnInfo .. => 2
  | .thmInfo _ => 3
  | .indInfo .. => 4
  | .ctorInfo .. => 5
  | .recInfo .. => 6

/-- A record and its decode have the same kind. -/
theorem kind_dec {c : CInfoH} {C : ConstantInfo} (h : st.decCI c = some C) : kindM c = kindC C := by
  cases c <;>
    simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h; rfl

theorem find_dec (hV : EnvOKV st V env) {n : Handle} {N : Name} (hn : st.decodeN n = some N) :
    (V.findV st n = none ∧ env.find? N = none) ∨
      ∃ c C, V.findV st n = some c ∧ st.decCI c = some C ∧ env.find? N = some C := by
  have hf := hV.find n N hn
  cases hc : V.findV st n with
  | none => rw [hc] at hf; exact .inl ⟨rfl, hf.symm⟩
  | some c =>
    obtain ⟨C, hC⟩ := ProjH.findV_decCI hV hc
    rw [hc, Option.bind_some, hC] at hf
    exact .inr ⟨c, C, rfl, hC, hf.symm⟩

/-- **`shapeM` with the level parameters asked**, on con-leche's record: the kind, no level parameters, the type. -/
theorem shapeM_find (hwf : st.WF) (hV : EnvOKV st V env) {n t : Handle} {N : Name} {T : Expr}
    (hn : st.decodeN n = some N) (ht : st.decodeE t = some T) (kd : Nat) :
    shapeM st V n kd t 1 =
      (match env.find? N with
        | some C => (kd == 0 || kindC C == kd) && (C.toConstantVal.levelParams.isEmpty && C.toConstantVal.type == T)
        | none => false) := by
  rcases find_dec hV hn with ⟨h1, h2⟩ | ⟨c, C, h1, h2, h3⟩
  · unfold shapeM; rw [h1, h2]
  · unfold shapeM; rw [h1, h3]
    obtain ⟨-, hl, hty⟩ := ProjH.decCV_inv (ProjH.decCI_cv h2)
    have e1 : (C.toConstantVal.type == T) = (c.cv.type == t) := beq_decodeE hwf hty ht
    have e2 : C.toConstantVal.levelParams.isEmpty = c.cv.lps.isEmpty :=
      (isEmpty_of_length (ProjH.decNs_length hl))
    simp only [e1, e2, ← kind_dec h2]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, Nat.one_ne_zero,
      false_or]
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩

/-! ## The `Nat` literal's constants -/

theorem natIndOk_eq (o : Option ConstantInfo) :
    natIndOk o = (match o with
      | some C => (4 == 0 || kindC C == 4) &&
          (C.toConstantVal.levelParams.isEmpty && C.toConstantVal.type == .sort (.succ .zero))
      | none => false) := by
  rcases o with _ | C
  · rfl
  · cases C <;> simp [natIndOk, kindC, ConstantInfo.toConstantVal]

theorem natZeroOk_eq (o : Option ConstantInfo) :
    natZeroOk o = (match o with
      | some C => (5 == 0 || kindC C == 5) &&
          (C.toConstantVal.levelParams.isEmpty && C.toConstantVal.type == .const natName [])
      | none => false) := by
  rcases o with _ | C
  · rfl
  · cases C <;> simp [natZeroOk, kindC, ConstantInfo.toConstantVal]

/-- `natSuccOk` at a constructor: its match on the type is the compare with `Nat → Nat`. -/
theorem natSuccOk_ctor (cv : ConstantVal) (nP nF : Nat) (T : Name) :
    natSuccOk (some (.ctorInfo cv nP nF T)) =
      (cv.levelParams.isEmpty && cv.type == .forallE (.const natName []) (.const natName [])) := by
  simp only [natSuccOk]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq]
  split
  · rename_i c1 c2 h; rw [h]; simp
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    intro he
    exact h _ _ he

theorem natSuccOk_eq (o : Option ConstantInfo) :
    natSuccOk o = (match o with
      | some C => (5 == 0 || kindC C == 5) && (C.toConstantVal.levelParams.isEmpty &&
          C.toConstantVal.type == .forallE (.const natName []) (.const natName []))
      | none => false) := by
  rcases o with _ | C
  · rfl
  · cases C with
    | ctorInfo cv nP nF T =>
      rw [natSuccOk_ctor]
      simp [kindC, ConstantInfo.toConstantVal]
    | _ => simp [natSuccOk, kindC]

/-- **`Nat` as the inductive type of type `Sort 1`.** -/
theorem shapeM_natInd (hwf : st.WF) (hV : EnvOKV st V env) {n t : Handle} {N : Name}
    (hn : st.decodeN n = some N) (ht : st.decodeE t = some (.sort (.succ .zero))) :
    shapeM st V n 4 t 1 = natIndOk (env.find? N) := by
  rw [shapeM_find hwf hV hn ht, natIndOk_eq]

/-- **`Nat.zero` as a constructor of type `Nat`.** -/
theorem shapeM_natZero (hwf : st.WF) (hV : EnvOKV st V env) {n t : Handle} {N : Name}
    (hn : st.decodeN n = some N) (ht : st.decodeE t = some (.const natName [])) :
    shapeM st V n 5 t 1 = natZeroOk (env.find? N) := by
  rw [shapeM_find hwf hV hn ht, natZeroOk_eq]

/-- **`Nat.succ` as a constructor of type `Nat → Nat`.** -/
theorem shapeM_natSucc (hwf : st.WF) (hV : EnvOKV st V env) {n t : Handle} {N : Name}
    (hn : st.decodeN n = some N) (ht : st.decodeE t = some (.forallE (.const natName []) (.const natName []))) :
    shapeM st V n 5 t 1 = natSuccOk (env.find? N) := by
  rw [shapeM_find hwf hV hn ht, natSuccOk_eq]

/-- **`natLitM` is `natLitSupported`.** -/
theorem natLitM_eq (hwf : st.WF) (hV : EnvOKV st V env) {n z s t1 tz ts : Handle}
    (hn : st.decodeN n = some natName) (hz : st.decodeN z = some natZeroName) (hs : st.decodeN s = some natSuccName)
    (h1 : st.decodeE t1 = some (.sort (.succ .zero))) (h2 : st.decodeE tz = some (.const natName []))
    (h3 : st.decodeE ts = some (.forallE (.const natName []) (.const natName []))) :
    natLitM st V n z s t1 tz ts = natLitSupported env := by
  unfold natLitM natLitSupported
  rw [shapeM_natInd hwf hV hn h1, shapeM_natZero hwf hV hz h2, shapeM_natSucc hwf hV hs h3]

/-! ## The projection tables -/

/-- **The table entry found by handle and con-leche's**: both find nothing, or the entry found decodes to con-leche's
in its constructor, its counts and its level parameters, and in its body where the table has one. -/
theorem findProj_dec (hwf : st.WF) (hV : EnvOKV st V env) {T : Handle} {TN : Name} (hT : st.decodeN T = some TN)
    (i : Nat) :
    (V.findProjV st T i = none ∧ env.findProj? TN i = none) ∨
      ∃ e E, V.findProjV st T i = some e ∧ env.findProj? TN i = some E ∧ st.decodeN e.ctor = some E.ctor ∧
        e.numParams = E.numParams ∧ e.numFields = E.numFields ∧ st.decNs e.levelParams = some E.levelParams ∧
        ((∀ t, V.findTableV st T = some t → t.numFields ≤ t.bodies.size) → st.decodeE e.body = some E.body) := by
  cases hf : V.findProjV st T i with
  | none => exact .inl ⟨rfl, findProjV_none hwf hV hT hf⟩
  | some e =>
    refine .inr ?_
    unfold EnvV.findProjV at hf
    split at hf
    · rename_i t ht
      obtain ⟨TT, hTT, hdec⟩ := ProjH.findTableV_spec hwf hV hT ht
      obtain ⟨-, hlp, hnp, hct, hnf, hbs⟩ := ProjH.decPT_inv hdec
      split at hf
      · rename_i hi
        simp only [Option.some.injEq] at hf
        subst hf
        refine ⟨_, TT.entry i, rfl, ?_, hct, hnp, hnf, hlp, fun hB => ?_⟩
        · unfold Env.findProj?
          simp only [hTT, show i < TT.numFields by omega, ↓reduceIte]
        · have hit : i < t.bodies.size := Nat.lt_of_lt_of_le hi (hB t ht)
          have hb := ProjH.mapM_getElem? hbs i
          rw [Array.getElem?_toList, Array.getElem?_toList, Array.getElem?_eq_getElem hit, Option.bind_some] at hb
          have hd : (st.decodeE t.bodies[i]).isSome := by
            have hl := ProjH.mapM_length hbs
            rw [Array.length_toList, Array.length_toList] at hl
            rw [hb, Array.getElem?_eq_getElem (by omega)]; rfl
          obtain ⟨b, hbd⟩ := Option.isSome_iff_exists.mp hd
          rw [hbd] at hb
          show st.decodeE (t.bodies.getD i 0) = some (TT.bodies.getD i default)
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hit, ← hb]
          exact hbd
      · cases hf
    · cases hf

/-- **`tableM` on con-leche's entry.** -/
theorem tableM_find (hwf : st.WF) (hV : EnvOKV st V env) {T c : Handle} {TN cN : Name}
    (hT : st.decodeN T = some TN) (hc : st.decodeN c = some cN) (i m : Nat) :
    tableM st V T i c m =
      (match env.findProj? TN i with
        | some e => e.ctor == cN && e.numParams == 0 && e.numFields == m && e.levelParams.isEmpty
        | none => false) := by
  unfold tableM
  rcases findProj_dec hwf hV hT i with ⟨h1, h2⟩ | ⟨e, E, h1, h2, h3, h4, h5, h6, -⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only
    rw [beq_decodeN hwf h3 hc, h4, h5, isEmpty_of_length (ProjH.decNs_length h6)]

/-- **`tableM` at `String`, field 1, `String.ofByteArray`, two fields is `strTableOk`.** -/
theorem tableM_str (hwf : st.WF) (hV : EnvOKV st V env) {T c : Handle} (hT : st.decodeN T = some stringName)
    (hc : st.decodeN c = some stringOfByteArrayName) : tableM st V T 1 c 2 = strTableOk env :=
  tableM_find hwf hV hT hc 1 2

/-- `tableM` and the literal rules' own test of a table are the same function. -/
theorem tableM_litTableOkH (T : Handle) (i : Nat) (c : Handle) (m : Nat) :
    tableM st V T i c m = litTableOkH st V T i c m := rfl

/-! ## The type of a structure -/

/-- The body after the leading `∀`s decodes to con-leche's `piResult`. -/
theorem piResM_dec : ∀ (e : Expr) {h : Handle}, st.decodeE h = some e → st.decodeE (piResM st h) = some e.piResult := by
  intro e
  induction e with
  | forallE a b _ ihb =>
    intro h hd
    obtain ⟨ty, bh, hv, -, hlt, -, hb⟩ := decodeE_forallE_inv hd
    rw [piResM.eq_1, hv]
    simp only [hlt, ↓reduceDIte]
    exact ihb hb
  | _ =>
    intro h hd
    have hnp : ∀ ty b, st.viewE? h ≠ some (.forallE ty b) := by
      intro ty b hv
      rw [Store.decodeE.eq_def, hv] at hd
      simp only at hd
      split at hd
      · split at hd
        · simp only [opt2_eq_some, reduceCtorEq, and_false, exists_false] at hd
        · cases hd
      · cases hd
    have he : piResM st h = h := by
      rw [piResM.eq_1]
      split
      · rename_i ty b hv; exact absurd hv (hnp ty b)
      · rfl
    rw [he]; exact hd

/-- **`typeValuedM` is `structTypeValued`.** -/
theorem typeValuedM_eq (hV : EnvOKV st V env) {T : Handle} {N : Name} (hT : st.decodeN T = some N) :
    typeValuedM st V T = structTypeValued env N := by
  unfold typeValuedM structTypeValued
  rcases find_dec hV hT with ⟨h1, h2⟩ | ⟨c, C, h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h3]
    have hk := kind_dec h2
    obtain ⟨-, -, hty⟩ := ProjH.decCV_inv (ProjH.decCI_cv h2)
    cases c with
    | indInfo cv caps =>
      cases C with
      | indInfo cvT capsT =>
        simp only
        have hp := piResM_dec cvT.type hty
        unfold formerResSort
        cases hr : cvT.type.piResult with
        | sort s =>
          rw [hr] at hp
          obtain ⟨u, hv, -, hu⟩ := decodeE_sort_inv hp
          have hv' : st.viewE? (piResM st (CInfoH.indInfo cv caps).cv.type) = some (.sort u) := hv
          simp only [CInfoH.cv] at hv'
          rw [hv']
          simp only [hu]
        | _ =>
          rw [hr] at hp
          have hns : ∀ u, st.viewE? (piResM st cv.type) ≠ some (.sort u) := by
            intro u hv
            have hp' : st.decodeE (piResM st cv.type) = _ := hp
            rw [Store.decodeE.eq_def, hv] at hp'
            simp only [Option.map_eq_some_iff, below_eq_some, reduceCtorEq, and_false, exists_false] at hp'
          simp only
      | _ => exact absurd hk (by simp [kindM, kindC])
    | _ =>
      cases C with
      | indInfo _ _ => exact absurd hk (by simp [kindM, kindC])
      | _ => rfl

/-! ## Field 0 of a structure -/

/-- **`appOfConstM` is `appOfConst`.** -/
theorem appOfConstM_eq (hwf : st.WF) {b e : Handle} {B : Name} {E : Expr} (hb : st.decodeN b = some B)
    (he : st.decodeE e = some E) : appOfConstM st b e = appOfConst B E := by
  have hvE : ∀ v, st.viewE? e = some v → st.decodeE e = some E := fun _ _ => he
  unfold appOfConstM
  cases E with
  | app F A =>
    obtain ⟨f, a, hv, -, -, hf, -⟩ := decodeE_app_inv he
    rw [hv]
    simp only
    cases F with
    | const h us =>
      obtain ⟨c, u, hvf, -, -, hc, hu⟩ := decodeE_const_inv hf
      rw [hvf]
      simp only
      obtain ⟨hs, hvu, -, hl⟩ := decodeLs_inv hu
      rw [hvu, ← beq_decodeN hwf hc hb]
      cases us with
      | nil =>
        have : hs = [] := by
          cases hs with
          | nil => rfl
          | cons x xs =>
            have := decodeLList_length hl
            simp at this
        subst this
        simp [appOfConst]
      | cons x xs =>
        have hne : hs ≠ [] := by
          rintro rfl
          have := decodeLList_length hl
          simp at this
        have hb2 : ((some hs : Option (List Handle)) == some []) = false := by
          rw [beq_eq_false_iff_ne]
          intro h; exact hne (Option.some.inj h)
        rw [hb2, Bool.and_false]
        rfl
    | _ =>
      have hn : ∀ c u, st.viewE? f ≠ some (.const c u) := by
        intro c u hvf
        rw [Store.decodeE.eq_def, hvf] at hf
        simp only [opt2_eq_some, below_eq_some, reduceCtorEq, and_false, exists_false] at hf
      simp only [appOfConst]
  | _ =>
    have hn : ∀ f a, st.viewE? e ≠ some (.app f a) := by
      intro f a hv
      rw [Store.decodeE.eq_def, hv] at he
      simp only at he
      split at he
      · split at he
        · simp only [opt2_eq_some, reduceCtorEq, and_false, exists_false] at he
        · cases he
      · cases he
    simp only [appOfConst]

/-- Every projection table that the view finds has a body for each of its fields. -/
def BodiesOK (st : Store) (V : EnvV) : Prop :=
  ∀ T t, V.findTableV st T = some t → t.numFields ≤ t.bodies.size

/-- `fieldM` with a test of the field's type that agrees with con-leche's `body`. -/
theorem fieldM_of (hwf : st.WF) (hV : EnvOKV st V env) (hB : BodiesOK st V) {T : Handle} {N : Name}
    (hT : st.decodeN T = some N) (p b k : Nat) (body : Expr → Bool)
    (hbd : ∀ e E, st.decodeE e = some E → (if k = 0 then e == b else appOfConstM st b e) = body E) :
    fieldM st V T p b k = byteFieldOk env N p body := by
  unfold fieldM byteFieldOk
  rw [typeValuedM_eq hV hT]
  congr 1
  rcases findProj_dec hwf hV hT 0 with ⟨h1, h2⟩ | ⟨e, E, h1, h2, -, h4, -, h6, h7⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only
    rw [h4, isEmpty_of_length (ProjH.decNs_length h6), hbd _ _ (h7 (hB T))]

/-- **`fieldM` at a constant's name is `byteFieldOk` with `appOfConst`.** -/
theorem fieldM_app (hwf : st.WF) (hV : EnvOKV st V env) (hB : BodiesOK st V) {T b : Handle} {N B : Name}
    (hT : st.decodeN T = some N) (hb : st.decodeN b = some B) (p : Nat) {k : Nat} (hk : k ≠ 0) :
    fieldM st V T p b k = byteFieldOk env N p (appOfConst B) :=
  fieldM_of hwf hV hB hT p b k _ fun e E he => by rw [ite_eq_right_of_eq_false _ _ (eq_false hk), appOfConstM_eq hwf hb he]

/-- **`fieldM` at a term is `byteFieldOk` with the compare.** -/
theorem fieldM_term (hwf : st.WF) (hV : EnvOKV st V env) (hB : BodiesOK st V) {T b : Handle} {N : Name} {B : Expr}
    (hT : st.decodeN T = some N) (hb : st.decodeE b = some B) (p : Nat) :
    fieldM st V T p b 0 = byteFieldOk env N p (· == B) :=
  fieldM_of hwf hV hB hT p b 0 _ fun e E he => by
    show (if (0 : Nat) = 0 then e == b else appOfConstM st b e) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ← beq_decodeE hwf he hb]

/-- **`byteTowerM` is `byteTowerOk`.** -/
theorem byteTowerM_eq (hwf : st.WF) (hV : EnvOKV st V env) (hB : BodiesOK st V) {u b f n : Handle}
    (hu : st.decodeN u = some uint8Name) (hb : st.decodeN b = some bitVecName) (hf : st.decodeN f = some finName)
    (hn : st.decodeE n = some (.const natName [])) : byteTowerM st V u b f n = byteTowerOk env := by
  unfold byteTowerM byteTowerOk
  rw [fieldM_app hwf hV hB hu hb 0 (by decide), fieldM_app hwf hV hB hb hf 1 (by decide), fieldM_term hwf hV hB hf hn 1]

/-! ## The old string-literal rule's guard -/

/-- `shapeM` with the kind of a definition is the literal rules' test of a stored definition. -/
theorem shapeM_defn (n ty : Handle) : shapeM st V n 2 ty 1 = storedShapeH st V true n ty := by
  unfold shapeM storedShapeH
  cases V.findV st n with
  | none => rfl
  | some c =>
    cases c <;> simp only [kindM, CInfoH.cv] <;> rw [Bool.eq_iff_iff] <;>
      simp only [decide_eq_true_eq, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, Nat.one_ne_zero,
        Bool.not_true, Bool.false_eq_true, false_or, false_and, and_comm, Nat.reduceEqDiff, true_and, or_true]

/-- `shapeM` with any kind is the literal rules' test of a stored constant. -/
theorem shapeM_any (n ty : Handle) : shapeM st V n 0 ty 1 = storedShapeH st V false n ty := by
  unfold shapeM storedShapeH
  cases V.findV st n with
  | none => rfl
  | some c =>
    cases c <;> simp only [CInfoH.cv] <;> rw [Bool.eq_iff_iff] <;>
      simp only [decide_eq_true_eq, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, Nat.one_ne_zero,
        Bool.not_false, true_or, true_and, false_or, and_comm]

/-! ## The shape of the constant stored at a literal's name -/

/-- `litShapeOk` reads a constant's name, level parameters and type only. -/
theorem litShapeOk_axiom (C : ConstantInfo) : litShapeOk C = litShapeOk (.axiomInfo C.toConstantVal) := by
  have hnm : C.name = C.toConstantVal.name := rfl
  have hnm' : (ConstantInfo.axiomInfo C.toConstantVal).name = C.toConstantVal.name := rfl
  have hcv : (ConstantInfo.axiomInfo C.toConstantVal).toConstantVal = C.toConstantVal := rfl
  unfold litShapeOk stringTyOk stringOfByteArrayTyOk listTyOk listNilTyOk listConsTyOk byteArrayTyOk byteArrayMkTyOk
    arrayTyOk arrayMkTyOk uint8TyOk uint8OfNatTyOk
  simp only [hnm, hnm', hcv]

def nameOkM (st : Store) (V : EnvV) (n : Handle) : Option Bool :=
  match V.findV st n with
  | some c => litShapeOkH st c.cv
  | none => some false

/-- **`nameOkM` is `litShapeOk` of the constant stored at the name.** -/
theorem nameOkM_eq (hV : EnvOKV st V env) {n : Handle} {N : Name} (hn : st.decodeN n = some N) :
    nameOkM st V n = some (match env.find? N with | some C => litShapeOk C | none => false) := by
  unfold nameOkM
  rcases find_dec hV hn with ⟨h1, h2⟩ | ⟨c, C, h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h3]
    show litShapeOkH st c.cv = some (litShapeOk C)
    rw [litShapeOkH_eq (ProjH.decCI_cv h2), litShapeOk_axiom C]

/-! ## The byte array's constants -/

/-- The name of the constant that con-leche finds at `N` is `N`. -/
theorem find?_name {N : Name} {C : ConstantInfo} (h : env.find? N = some C) : C.name = N := by
  unfold Env.find? at h
  simpa using List.find?_some h

/-- **At a literal's name, `litShapeOk` of the constant stored there is the test of that name.** -/
theorem litShape_at {N : Name} {f : Option ConstantInfo → Bool} (hf0 : f none = false)
    (hf : ∀ C : ConstantInfo, C.name = N → litShapeOk C = f (some C)) :
    (match env.find? N with | some C => litShapeOk C | none => false) = f (env.find? N) := by
  cases h : env.find? N with
  | none => exact hf0.symm
  | some C => exact hf C (find?_name h)

theorem litShape_byteArray (C : ConstantInfo) (h : C.name = byteArrayName) : litShapeOk C = byteArrayTyOk (some C) := by
  unfold litShapeOk; rw [h]; rfl
theorem litShape_byteArrayMk (C : ConstantInfo) (h : C.name = byteArrayMkName) :
    litShapeOk C = byteArrayMkTyOk (some C) := by unfold litShapeOk; rw [h]; rfl
theorem litShape_array (C : ConstantInfo) (h : C.name = arrayName) : litShapeOk C = arrayTyOk (some C) := by
  unfold litShapeOk; rw [h]; rfl
theorem litShape_arrayMk (C : ConstantInfo) (h : C.name = arrayMkName) : litShapeOk C = arrayMkTyOk (some C) := by
  unfold litShapeOk; rw [h]; rfl
theorem litShape_uint8 (C : ConstantInfo) (h : C.name = uint8Name) : litShapeOk C = uint8TyOk (some C) := by
  unfold litShapeOk; rw [h]; rfl
theorem litShape_list (C : ConstantInfo) (h : C.name = listName) : litShapeOk C = listTyOk (some C) := by
  unfold litShapeOk; rw [h]; rfl
theorem litShape_listNil (C : ConstantInfo) (h : C.name = listNilName) : litShapeOk C = listNilTyOk (some C) := by
  unfold litShapeOk; rw [h]; rfl
theorem litShape_listCons (C : ConstantInfo) (h : C.name = listConsName) : litShapeOk C = listConsTyOk (some C) := by
  unfold litShapeOk; rw [h]; rfl

/-- The constant stored at `N` has the shape that a literal asks of it. -/
def nameOk (env : Env) (N : Name) : Bool :=
  match env.find? N with
  | some C => litShapeOk C
  | none => false

/-- **`byteArraySupported`, name by name.** -/
theorem byteArraySupported_eq (env : Env) :
    byteArraySupported env =
      (natLitSupported env && nameOk env byteArrayName && nameOk env byteArrayMkName && nameOk env arrayName &&
        nameOk env arrayMkName && nameOk env uint8Name && nameOk env listName && nameOk env listNilName &&
        nameOk env listConsName) := by
  unfold byteArraySupported nameOk
  rw [litShape_at (f := byteArrayTyOk) rfl litShape_byteArray, litShape_at (f := byteArrayMkTyOk) rfl litShape_byteArrayMk,
    litShape_at (f := arrayTyOk) rfl litShape_array, litShape_at (f := arrayMkTyOk) rfl litShape_arrayMk,
    litShape_at (f := uint8TyOk) rfl litShape_uint8, litShape_at (f := listTyOk) rfl litShape_list,
    litShape_at (f := listNilTyOk) rfl litShape_listNil, litShape_at (f := listConsTyOk) rfl litShape_listCons]

end ConLecheX86.F2.Prove.Env.Tests
