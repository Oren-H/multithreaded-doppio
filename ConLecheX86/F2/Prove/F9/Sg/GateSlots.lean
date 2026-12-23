import ConLecheX86.F2.Prove.F9.Sg.GatesModel
import ConLecheX86.M6.BiSlots
import ConLecheX86.M6.Pins

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Model.StrGate
open ConLecheX86.Model.Builtin
open ConLecheX86.Prove.F9.Pin (gH gRun gRun_some gN_wk)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws)
open ConLecheX86.F2.Prove.F9.PinsC.C16
open ConLecheX86.F2.Prove.F9.PinsC (wm_bind_ok)

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section

/-! ## The slots -/

/-- The pinned table's slots are those of its run on values. -/
theorem gH_run : ∃ g, runG biStrs biSteps ⟨emptyG, []⟩ = some g ∧ gH = g.H := by
  obtain ⟨g, hg, -, -⟩ := gRun_some
  refine ⟨g, hg, ?_⟩
  unfold gH; rw [hg]

/-- A statement record of the table is one of `StmtG`. -/
theorem stmtG_of {i : Nat} {q : CStmt} (hi : i + 16 ≤ 4096) (hl : q.tys.length ≤ 8) (h : StmtAt gH i q) : StmtG i q :=
  ⟨hi, hl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem strStmts_le : ∀ q ∈ strStmts, q.tys.length ≤ 8 := by decide
theorem ofListStmts_le : ∀ q ∈ ofListStmts, q.tys.length ≤ 8 := by decide
theorem charStmts_le : ∀ q ∈ charStmts, q.tys.length ≤ 8 := by decide

/-- **The slots that the string gates read.** -/
theorem gateSlots : GateSlots := by
  obtain ⟨g, hg, hH⟩ := gH_run
  have lit : ∀ {i : Nat} {e : Expr}, (i, BV.e e) ∈ litSlots → gE gH i = some e := fun h => by
    rw [hH]; exact gE_of_rdS (litSlot_at hg h)
  have gate : ∀ {i : Nat} {e : Expr}, (i, BV.e e) ∈ Link.gateSlots → gE gH i = some e := fun h => by
    rw [hH]; exact gE_of_rdS (gateSlot_at hg h)
  have gateN : ∀ {i : Nat} {n : Name}, (i, BV.n n) ∈ Link.gateSlots → gN gH i = some n := fun h => by
    rw [hH]; exact gN_of_rdS (gateSlot_at hg h)
  exact {
    nEq := gN_wk .eqName
    nOfList := gN_wk .stringOfListName
    nChar := gN_wk .charName
    nAdd := gN_wk .natAddName
    nBle := gN_wk .natBleName
    nDiv := gN_wk .natDivName
    nMod := gN_wk .natModName
    nBool := gN_wk .boolName
    nTrue := gN_wk .boolTrueName
    eNat := lit (by decide)
    eType := lit (by decide)
    eCharOfNat := lit (by decide)
    eOfList := lit (by decide)
    nU8OfNat := gN_wk .uint8OfNatName
    eU8OfNat := lit (by decide)
    nBitVec := gN_wk .bitVecName
    nFin := gN_wk .finName
    nValid := gN_wk .byteArrayIsValidUTF8Name
    eBytesL := gate (by decide)
    eBytesR := gate (by decide)
    nUtf8 := gateN (by decide)
    eValid := gate (by decide)
    nU32 := gateN (by decide)
    eU32 := gate (by decide)
    strS := fun j h => stmtG_of (by have h6 : strStmts.length = 6 := rfl; omega) (strStmts_le _ (List.getElem_mem h))
      (by rw [hH]; exact strStmt_at hg (List.getElem?_eq_getElem h))
    ofListS := fun j h => stmtG_of (by have h6 : ofListStmts.length = 6 := rfl; omega)
      (ofListStmts_le _ (List.getElem_mem h)) (by rw [hH]; exact ofListStmt_at hg (List.getElem?_eq_getElem h))
    charS := fun j h => stmtG_of (by have h2 : charStmts.length = 2 := rfl; omega) (charStmts_le _ (List.getElem_mem h))
      (by rw [hH]; exact charStmt_at hg (List.getElem?_eq_getElem h)) }

/-! ## The fields of a variant's record -/

/-- An element of a decoded list decodes. -/
theorem mapM_at {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {i : Nat} {y : β},
    l'[i]? = some y → ∃ x, l[i]? = some x ∧ f x = some y
  | [], l', h, i, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hy
  | a :: l, l', h, i, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy; exact ⟨a, rfl, hb⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hy ⊢
      exact mapM_at hbs hy

theorem getD_of {α : Type} {l : List α} {i : Nat} {x d : α} (h : l[i]? = some x) : l.getD i d = x := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

/-- What a variant's decode says of the fields 8, 9 and 10. -/
theorem decSet_gates {st : Store} {q : Pins.PinSetH} {ps : NatOpPinSet} (h : Pins.decSet st q = some ps) :
    st.decodeE (q.pins.getD 8 0) = some ps.stringPin ∧ st.decodeE (q.pins.getD 9 0) = some ps.ofListPin ∧
    (q.proofs.getD 8 []).mapM st.decodeE = some ps.stringProofs ∧
    (q.proofs.getD 9 []).mapM st.decodeE = some ps.ofListProofs ∧
    (q.proofs.getD 10 []).mapM st.decodeE = some ps.charOfNatProofs ∧
    (q.typePins.getD 8 []).mapM (fun p => opt2 Prod.mk (st.decodeN p.1) (st.decodeE p.2)) = some ps.stringTypePins ∧
    (q.typePins.getD 9 []).mapM (fun p => opt2 Prod.mk (st.decodeN p.1) (st.decodeE p.2)) = some ps.ofListTypePins ∧
    (q.typePins.getD 10 []).mapM (fun p => opt2 Prod.mk (st.decodeN p.1) (st.decodeE p.2)) =
      some ps.charOfNatTypePins := by
  unfold Pins.decSet at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨tc, -, pins, hp, proofs, hq, tps, ht, hm⟩ := h
  unfold Pins.mkSet at hm
  split at hm
  · injection hm with hm
    subst hm
    obtain ⟨p8, e8, d8⟩ := mapM_at hp (i := 8) rfl
    obtain ⟨p9, e9, d9⟩ := mapM_at hp (i := 9) rfl
    obtain ⟨q8, f8, g8⟩ := mapM_at hq (i := 8) rfl
    obtain ⟨q9, f9, g9⟩ := mapM_at hq (i := 9) rfl
    obtain ⟨q10, f10, g10⟩ := mapM_at hq (i := 10) rfl
    obtain ⟨t8, k8, l8⟩ := mapM_at ht (i := 8) rfl
    obtain ⟨t9, k9, l9⟩ := mapM_at ht (i := 9) rfl
    obtain ⟨t10, k10, l10⟩ := mapM_at ht (i := 10) rfl
    rw [getD_of e8, getD_of e9, getD_of f8, getD_of f9, getD_of f10, getD_of k8, getD_of k9, getD_of k10]
    exact ⟨d8, d9, g8, g9, g10, l8, l9, l10⟩
  · cases hm

/-- **Field 8**: the UTF-8 certificates' data. -/
theorem fld_str (k : Task) (hf : k.f = 8) : FldOK k strFld := by
  intro st q ps h
  obtain ⟨h1, -, h3, -, -, h6, -, -⟩ := decSet_gates h
  rw [hf]
  exact ⟨fun _ => h1, h3, h6⟩

/-- **Field 9**: the data of `String.ofList`'s certificates. -/
theorem fld_ofList (k : Task) (hf : k.f = 9) : FldOK k ofListFld := by
  intro st q ps h
  obtain ⟨-, h2, -, h4, -, -, h7, -⟩ := decSet_gates h
  rw [hf]
  exact ⟨fun _ => h2, h4, h7⟩

/-- **Field 10**: the data of `Char.ofNat`'s certificates, for a task without a stored value. -/
theorem fld_char (k : Task) (hf : k.f = 10) (hu : k.u = none) : FldOK k charFld := by
  intro st q ps h
  obtain ⟨-, -, -, -, h5, -, -, h8⟩ := decSet_gates h
  rw [hf]
  exact ⟨fun h => absurd hu h, h5, h8⟩

/-! ## The literal flags -/

/-- **`litFlagsH` gives the literal flags of the environment**, the state itself. -/
theorem litFlagsSpec {C : CoreI} (hL : CoreLaws C) : LitFlagsSpec C := by
  intro V s env hw hV
  have l1 : ([natName, natZeroName, natSuccName] : List Name) =
      [WkN.natName, WkN.natZeroName, WkN.natSuccName].map WkN.name := rfl
  have l2 : NatPins.byteLitNames =
      [WkN.natName, WkN.natZeroName, WkN.natSuccName, WkN.byteArrayName, WkN.byteArrayMkName, WkN.arrayName,
        WkN.arrayMkName, WkN.uint8Name, WkN.uint8OfNatName, WkN.listName, WkN.listNilName,
        WkN.listConsName].map WkN.name := rfl
  have l3 : ([stringName, stringOfByteArrayName, charOfNatName] : List Name) =
      [WkN.stringName, WkN.stringOfByteArrayName, WkN.charOfNatName].map WkN.name := rfl
  have hf : ∀ k : WkN, (V.findV (C.store s) (V.wk.get k)).isSome = (env.find? k.name).isSome := fun k =>
    findV_isSome_iff hV (hV.wk k)
  unfold NatPins.litFlagsHF2
  rw [l1, l2, l3, wm_bind_ok (DivModPinModel.allFoundH_self hL _ hw hV.wk),
    wm_bind_ok (DivModPinModel.allFoundH_self hL _ hw hV.wk), wm_bind_ok (DivModPinModel.allFoundH_self hL _ hw hV.wk)]
  simp only [List.all_cons, List.all_nil, Bool.and_true, hf, WkN.name]
  show Except.ok (_, s) = Except.ok (litFlOf env, s)
  unfold litFlOf strLitKept strLitStored byteLitStored natLitStored
  simp only [Bool.and_assoc]

end

end ConLecheX86.F2.Prove.F9.Sg
