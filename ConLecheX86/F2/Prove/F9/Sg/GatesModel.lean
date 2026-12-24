-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
import ConLecheX86.F2.Prove.F9.Sg.GatesIface
import ConLecheX86.F2.Prove.F9.Sg.Reads
import ConLecheX86.M4a.NatPinsLink
import ConLecheX86.M4a.PinnedLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Model.StrGate
open ConLecheX86.Prove.F9.Pin (gH)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws)
open ConLecheX86.F2.Prove.F9.PinsC.C16
open ConLecheX86.F2.Prove.F9.PinsC (wm_bind_ok)

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section

/-! ## The slots -/

/-- **What the pinned table holds at the slots of the string gates.** -/
structure GateSlots : Prop where
  nEq : gN gH 0 = some eqName
  nOfList : gN gH 17 = some stringOfListName
  nChar : gN gH 21 = some charName
  nAdd : gN gH 28 = some natAddName
  nBle : gN gH 33 = some natBleName
  nDiv : gN gH 34 = some natDivName
  nMod : gN gH 35 = some natModName
  nBool : gN gH 42 = some boolName
  nTrue : gN gH 43 = some boolTrueName
  eNat : gE gH 69 = some (.const natName [])
  eType : gE gH 73 = some (.sort (.succ .zero))
  eCharOfNat : gE gH 75 = some (.forallE (.const natName []) (.const charName []))
  eOfList : gE gH 76 = some (.forallE listCharTy (.const stringName []))
  nU8OfNat : gN gH 99 = some uint8OfNatName
  eU8OfNat : gE gH 1698 = some (.forallE (.const natName []) (.const uint8Name []))
  nBitVec : gN gH 1701 = some bitVecName
  nFin : gN gH 1702 = some finName
  nValid : gN gH 1703 = some byteArrayIsValidUTF8Name
  eBytesL : gE gH 3296 = some (ofListBytesEq (.const stringOfListName [])).1
  eBytesR : gE gH 3297 = some (ofListBytesEq (.const stringOfListName [])).2
  nUtf8 : gN gH 3298 = some listUtf8EncodeName
  eValid : gE gH 3299 = some (.forallE (.const byteArrayName []) (.sort .zero))
  nU32 : gN gH 3300 = some uint32Name
  eU32 : gE gH 3301 = some (.const uint32Name [])
  strS : ∀ j (h : j < strStmts.length), StmtG (3072 + 16 * j) strStmts[j]
  ofListS : ∀ j (h : j < ofListStmts.length), StmtG (3168 + 16 * j) ofListStmts[j]
  charS : ∀ j (h : j < charStmts.length), StmtG (3264 + 16 * j) charStmts[j]

/-- **The literal flags of a view that stands for an environment.** -/
def LitFlagsSpec (C : CoreI) : Prop :=
  ∀ (V : EnvV) (s : C.CS) (env : Env), (C.store s).WF → EnvOKV (C.store s) V env →
    NatPins.litFlagsHF2 C V s = .ok (litFlOf env, s)

/-! ## The stored constants at the view -/

/-- A stored constant without level parameters whose type is `E`. -/
def tyIs (E : Expr) : Option ConstantInfo → Bool
  | some ci => ci.toConstantVal.levelParams.isEmpty && ci.toConstantVal.type == E
  | none => false

theorem u8OfNat_tyIs (o : Option ConstantInfo) :
    uint8OfNatTyOk o = tyIs (.forallE (.const natName []) (.const uint8Name [])) o := by
  cases o with
  | none => rfl
  | some ci =>
    show (_ && _) = (_ && _)
    congr 1
    generalize ci.toConstantVal.type = ty
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq]
    constructor
    · intro h
      split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, h.2]
      · cases h
    · rintro rfl
      simp

theorem validUTF8_tyIs (o : Option ConstantInfo) :
    isValidUTF8TyOk o = tyIs (.forallE (.const byteArrayName []) (.sort .zero)) o := by
  cases o <;> rfl

theorem char_tyIs (o : Option ConstantInfo) : charTyOk o = tyIs (.sort (.succ .zero)) o := by
  cases o <;> rfl

theorem decNs_nil {st : Store} {l : List Handle} {ps : List Name} (h : st.decNs l = some ps) :
    ps.isEmpty = l.isEmpty := by
  unfold Store.decNs at h
  cases l with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | cons a l =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, -, bs, -, rfl⟩ := h
    rfl

theorem decCV_parts {st : Store} {cv : CValH} {c : ConstantVal} (h : st.decCV cv = some c) :
    st.decodeN cv.name = some c.name ∧ st.decNs cv.lps = some c.levelParams ∧ st.decodeE cv.type = some c.type := by
  unfold Store.decCV at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨n, h1, ls, h2, ty, h3, rfl⟩ := h
  exact ⟨h1, h2, h3⟩

section View

variable {st : Store} {V : EnvV} {env : Env}

/-- **The answer of `nat_shape(n, 0, t, 1)`** is `tyIs` at the environment. -/
theorem natShapeV_tyIs (hw : st.WF) (hV : EnvOKV st V env) {n t : Handle} {N : Name} {E : Expr}
    (hn : st.decodeN n = some N) (ht : st.decodeE t = some E) : natShapeV st V n 0 t 1 = tyIs E (env.find? N) := by
  have hf := hV.find n N hn
  unfold natShapeV
  cases h : V.findV st n with
  | none => rw [h] at hf; rw [← hf]; rfl
  | some ci =>
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (findV_decCI_isSome hV h)
    rw [h, Option.bind_some, hc] at hf
    rw [← hf]
    obtain ⟨-, h2, h3⟩ := decCV_parts (ConLecheX86.Link.NatPins.decCI_cv hc)
    have hl := decNs_nil h2
    have hty : ci.cv.type = t ↔ c.toConstantVal.type = E := by
      constructor
      · intro e; rw [e, ht] at h3; exact (Option.some.inj h3).symm
      · intro e; rw [e] at h3; exact decodeE_inj hw h3 ht
    show decide _ = (_ && _)
    rw [hl]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, hty, Nat.one_ne_zero, false_or, true_or,
      true_and]
    exact And.comm

/-- A name is found exactly where the environment has it. -/
theorem findV_has (hV : EnvOKV st V env) {n : Handle} {N : Name} (hn : st.decodeN n = some N) :
    (V.findV st n).isSome = (env.find? N).isSome := findV_isSome_iff hV hn

end View

/-! ## `sg_str_env` -/

/-- `List.utf8Encode` is stored as a definition without level parameters. -/
def utf8Def (o : Option ConstantInfo) : Bool :=
  match o with
  | some (.defnInfo cv _ _) => cv.levelParams.isEmpty
  | _ => false

theorem utf8Def_rec {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {k : Handle} {N : Name}
    (hd : st.decodeN k = some N) {c : CInfoH} (hf : V.findV st k = some c) :
    utf8Def (env.find? N) = decide (ConLecheX86.Prove.Env.ckOf c = 2 ∧ c.cv.lps.length = 0) := by
  obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp (findV_decCI_isSome hV hf)
  have h := hV.find k N hd
  rw [hf, Option.bind_some, hc] at h
  rw [← h]
  have hcv := ConLecheX86.Link.NatPins.decCI_cv hc
  have hl := decNs_nil (decCV_parts hcv).2.1
  have ht := ConLecheX86.Link.decCI_some hc
  have key : ∀ l : List Handle, l.isEmpty = decide (l.length = 0) := by intro l; cases l <;> simp
  cases c <;> cases c' <;> first
    | exact False.elim ht
    | exact (decide_eq_false (fun h => by simp [ConLecheX86.Prove.Env.ckOf] at h)).symm
    | exact Eq.trans hl ((key _).trans (decide_eq_decide.mpr ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩))

theorem utf8Def_none {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {k : Handle} {N : Name}
    (hd : st.decodeN k = some N) (hf : V.findV st k = none) : utf8Def (env.find? N) = false := by
  have h := hV.find k N hd
  rw [hf] at h
  rw [← h]; rfl

/-- **`strCertEnvGuard` in the order of the code.** -/
theorem strGuard_eq (env : Env) : strCertEnvGuard env =
    (byteArraySupported env && (uint8OfNatTyOk (env.find? uint8OfNatName) && ((env.find? natAddName).isSome &&
      ((env.find? natDivName).isSome && ((env.find? natModName).isSome && ((env.find? natBleName).isSome &&
      ((env.find? eqName).isSome && ((env.find? boolName).isSome && ((env.find? boolTrueName).isSome &&
      (isValidUTF8TyOk (env.find? byteArrayIsValidUTF8Name) && utf8Def (env.find? listUtf8EncodeName))))))))))) := by
  have e : strCertEnvGuard env = (((byteLitSupported env &&
      [natAddName, natDivName, natModName, natBleName, eqName, boolName, boolTrueName].all
        (fun n => (env.find? n).isSome)) && utf8Def (env.find? listUtf8EncodeName)) &&
      isValidUTF8TyOk (env.find? byteArrayIsValidUTF8Name)) := rfl
  rw [e]
  unfold byteLitSupported byteArraySupported
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  ac_rfl

section StrEnv

variable {C : CoreI} {V : EnvV} {env : Env} {s : C.CS}

/-- The guard is false: no value. -/
theorem strEnv_none (hV : EnvOKV (C.store s) V env) (h : strCertEnvGuard env = false) :
    (do if ← envTestH C V strCertEnvGuard then utf8StoredHF2 C V else pure none : WM C.CS (Option Handle)) s =
      .ok (none, s) := by
  rw [wm_bind_ok (envTestH_eq hV), h]
  rfl

/-- `utf8StoredH` at a view that has the definition. -/
theorem utf8Stored_some (hL : CoreLaws C) (hw : (C.store s).WF) {h : Handle}
    (hd : (C.store s).decodeN h = some listUtf8EncodeName) {cv : CValH} {v : Handle} {hh : ReducibilityHint}
    (hf : V.findV (C.store s) h = some (.defnInfo cv v hh)) : utf8StoredHF2 C V s = .ok (some v, s) := by
  unfold utf8StoredHF2
  rw [wm_bind_ok (DivModPinModel.findN_self hL hw hd), hf]
  rfl

/-- The guard is true: the value of the stored definition. -/
theorem strEnv_some (hL : CoreLaws C) (hw : (C.store s).WF) (hV : EnvOKV (C.store s) V env)
    (h : strCertEnvGuard env = true) {k : Handle} (hd : (C.store s).decodeN k = some listUtf8EncodeName) {cv : CValH}
    {v : Handle} {hh : ReducibilityHint} (hf : V.findV (C.store s) k = some (.defnInfo cv v hh)) :
    (do if ← envTestH C V strCertEnvGuard then utf8StoredHF2 C V else pure none : WM C.CS (Option Handle)) s =
      .ok (some v, s) := by
  rw [wm_bind_ok (envTestH_eq hV), h]
  exact utf8Stored_some hL hw hd hf

theorem strEnv_inv (hL : CoreLaws C) (hw : (C.store s).WF) (hV : EnvOKV (C.store s) V env)
    {k : Handle} (hd : (C.store s).decodeN k = some listUtf8EncodeName) {u : Handle} {s' : C.CS}
    (h : (do if ← envTestH C V strCertEnvGuard then utf8StoredHF2 C V else pure none : WM C.CS (Option Handle)) s =
      .ok (some u, s')) :
    strCertEnvGuard env = true ∧ utf8StoredHF2 C V s = .ok (some u, s) ∧ s' = s := by
  rw [wm_bind_ok (envTestH_eq hV)] at h
  cases hg : strCertEnvGuard env with
  | false =>
    rw [hg] at h
    have h' : (Except.ok (none, s) : Except Exit (Option Handle × C.CS)) = .ok (some u, s') := h
    injection h' with h'; injection h' with h1; cases h1
  | true =>
    rw [hg] at h
    have h' : utf8StoredHF2 C V s = .ok (some u, s') := h
    refine ⟨rfl, ?_⟩
    have h2 := h'
    unfold utf8StoredHF2 at h2
    rw [wm_bind_ok (DivModPinModel.findN_self hL hw hd)] at h2
    have hs : s' = s := by
      revert h2
      generalize V.findV (C.store s) k = o
      intro h2
      rcases o with _ | ci
      · injection h2 with h2; injection h2 with h3 h4; exact h4.symm
      · cases ci <;> (injection h2 with h2; injection h2 with h3 h4; exact h4.symm)
    exact ⟨hs ▸ h', hs⟩

end StrEnv

/-! ## `str_cert_pin` -/

section Gates

variable {C : CoreI} {V : EnvV} {env : Env} {s : C.CS} {pins : List NatOpPinSet} {pst : Pins.PinSt}
  {inl : Handle × Handle}

theorem strCertPin_run (hF : LitFlagsSpec C) (hw : (C.store s).WF) (hV : EnvOKV (C.store s) V env)
    (hg : strCertEnvGuard env = true) {u : Handle} (hu : utf8StoredHF2 C V s = .ok (some u, s)) :
    strCertPinHF2 C pins pst inl V s =
      gateLoopHF2 C V (litFlOf env) none strStmts (some u) strFld inl 0 pst pins s := by
  unfold strCertPinHF2
  rw [wm_bind_ok (envTestH_eq hV), hg]
  simp only [↓reduceIte]
  rw [wm_bind_ok hu]
  simp only
  rw [wm_bind_ok (hF V s env hw hV)]

/-! ## `of_list_gate` -/

/-- The record of a definition without level parameters decodes. -/
theorem decCI_defn0 {st : Store} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name} {Ty E : Expr}
    (hl : cv.lps = []) (hn : st.decodeN cv.name = some N) (ht : st.decodeE cv.type = some Ty)
    (hv : st.decodeE v = some E) :
    st.decCI (.defnInfo cv v hh) = some (.defnInfo ⟨N, [], Ty⟩ E hh) := by
  have h1 : st.decCV cv = some ⟨N, [], Ty⟩ := by
    unfold Store.decCV
    have h0 : st.decNs cv.lps = some [] := by rw [hl]; rfl
    simp only [hn, h0, ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp only [Store.decCI, h1, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The pure tests both arms of `of_list_gate` make: `Char : Type`, and the projections of its code point. -/
structure CharOK (env : Env) : Prop where
  ty : tyIs (.sort (.succ .zero)) (env.find? charName) = true
  f1 : byteFieldOk env charName 0 (· == .const uint32Name []) = true
  f2 : byteFieldOk env uint32Name 0 (appOfConst bitVecName) = true
  f3 : byteFieldOk env bitVecName 1 (appOfConst finName) = true
  f4 : byteFieldOk env finName 1 (· == .const natName []) = true

theorem CharOK.ok (h : CharOK env) : (charTyOk (env.find? charName) && charTowerOk env) = true := by
  unfold charTowerOk
  rw [char_tyIs, h.ty, h.f1, h.f2, h.f3, h.f4]
  rfl

theorem ofListEnv_ok (hw : (C.store s).WF) (hV : EnvOKV (C.store s) V env) {ci : CInfoH} {c : ConstantInfo}
    (hc : (C.store s).decCI ci = some c) (N : Name) :
    ofListEnvH C V (V.pushOvl ci) N s = .ok (ofListEnvOk env ⟨c :: env.consts, env.tables⟩ N, s) := by
  unfold ofListEnvH
  rw [hV.decode, (ConLecheX86.Link.NatPins.envOKV_pushOvl hw hV hc).decode]

/-- The pushed definition is what its name finds. -/
theorem find_pushed (hw : (C.store s).WF) (hV : EnvOKV (C.store s) V env) {ci : CInfoH} {c : ConstantInfo}
    (hc : (C.store s).decCI ci = some c) {N : Name} (hn : (C.store s).decodeN ci.cv.name = some N) :
    (⟨c :: env.consts, env.tables⟩ : Env).find? N = some c := by
  have h := (ConLecheX86.Link.NatPins.envOKV_pushOvl hw hV hc).find ci.cv.name N hn
  rw [DivModPinModel.findV_pushOvl_self, Option.bind_some, hc] at h
  exact h.symm

theorem ofList_run (hL : CoreLaws C) (hF : LitFlagsSpec C) (hw : (C.store s).WF) (hV : EnvOKV (C.store s) V env)
    {cv : CValH} {v : Handle} {hh : ReducibilityHint} {E : Expr} (hl : cv.lps = [])
    (hn : (C.store s).decodeN cv.name = some stringOfListName)
    (ht : (C.store s).decodeE cv.type = some (.forallE listCharTy (.const stringName [])))
    (hv : (C.store s).decodeE v = some E) (hch : CharOK env) (htb : strTableOk env = true)
    (hg : strCertEnvGuard env = true) {u : Handle} (hu : utf8StoredHF2 C V s = .ok (some u, s))
    {hL' hR : Handle} (hdl : (C.store s).decodeE hL' = some (ofListBytesEq (.const stringOfListName [])).1)
    {l : Handle} {s1 : C.CS} (hsb : C.liftStore (fun st => NatPins.substConst0HF2 cv.name v st hL') s = .ok (l, s1))
    (hw1 : (C.store s1).WF) (hdr : (C.store s1).decodeE hR = some (ofListBytesEq (.const stringOfListName [])).2)
    {s2 : C.CS} (hdq : C.defeq V 1 l hR s1 = .ok (true, s2)) :
    ofListGateHF2 C pins pst inl V (.defnInfo cv v hh) cv.name s =
      gateLoopHF2 C V (litFlOf env) (some (cv.name, v)) ofListStmts (some u) ofListFld inl 0 pst pins s2 := by
  have hc := decCI_defn0 (hh := hh) hl hn ht hv
  have hok : ofListEnvOk env ⟨.defnInfo ⟨stringOfListName, [], .forallE listCharTy (.const stringName [])⟩ E hh ::
      env.consts, env.tables⟩ stringOfListName = true := by
    unfold ofListEnvOk
    rw [hch.ok, find_pushed (ci := .defnInfo cv v hh) hw hV hc hn, htb, hg]
    simp [stringOfListOk]
  unfold ofListGateHF2
  rw [wm_bind_ok (DivModPinModel.nameOf_ok hn), wm_bind_ok (ofListEnv_ok hw hV hc _), hok]
  simp only [↓reduceIte]
  rw [wm_bind_ok DivModPinModel.findHd_ok, DivModPinModel.findV_pushOvl_defn]
  simp only
  rw [wm_bind_ok (hF V s env hw hV), wm_bind_ok hu]
  simp only
  have hst : stHF2 C (some (cv.name, v)) (ofListBytesEq (.const stringOfListName [])).1 s = .ok (l, s1) := by
    unfold stHF2
    rw [wm_bind_ok (DivModPinModel.exprH_hit hL hw hdl)]
    exact hsb
  rw [wm_bind_ok hst, wm_bind_ok (DivModPinModel.exprH_hit hL hw1 hdr), wm_bind_ok hdq]
  rfl

theorem charOfNat_run (hF : LitFlagsSpec C) (hw : (C.store s).WF) (hV : EnvOKV (C.store s) V env)
    {cv : CValH} {v : Handle} {hh : ReducibilityHint} {E : Expr} (hl : cv.lps = [])
    (hn : (C.store s).decodeN cv.name = some charOfNatName)
    (ht : (C.store s).decodeE cv.type = some (.forallE (.const natName []) (.const charName [])))
    (hv : (C.store s).decodeE v = some E) (hch : CharOK env) (hnl : natLitSupported env = true)
    (h1 : (env.find? natBleName).isSome = true) (h2 : (env.find? eqName).isSome = true)
    (h3 : (env.find? boolName).isSome = true) (h4 : (env.find? boolTrueName).isSome = true) :
    ofListGateHF2 C pins pst inl V (.defnInfo cv v hh) cv.name s =
      gateLoopHF2 C V (litFlOf env) (some (cv.name, v)) charStmts none charFld inl 0 pst pins s := by
  have hc := decCI_defn0 (hh := hh) hl hn ht hv
  have hne : charOfNatName ≠ stringOfListName := by decide
  have hok : ofListEnvOk env ⟨.defnInfo ⟨charOfNatName, [], .forallE (.const natName []) (.const charName [])⟩ E hh ::
      env.consts, env.tables⟩ charOfNatName = true := by
    unfold ofListEnvOk
    rw [hch.ok, find_pushed (ci := .defnInfo cv v hh) hw hV hc hn]
    simp [charOfNatOk, charOfNatEnvGuard, hnl, h1, h2, h3, h4, hne]
  unfold ofListGateHF2
  rw [wm_bind_ok (DivModPinModel.nameOf_ok hn), wm_bind_ok (ofListEnv_ok hw hV hc _), hok]
  simp only [↓reduceIte]
  rw [wm_bind_ok DivModPinModel.findHd_ok, DivModPinModel.findV_pushOvl_defn]
  simp only
  rw [wm_bind_ok (hF V s env hw hV)]
  simp only [hne, ↓reduceIte]

end Gates

theorem ofListNames_dec {st : Store} {wk : Wk} (hwk : WkOK st wk) {h : Handle} (hn : ofListGateNamesH wk h = true) :
    st.decodeN h = some stringOfListName ∨ st.decodeN h = some charOfNatName := by
  simp only [ofListGateNamesH, nameIn, nameIs, WkN.ofListGateNames, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn with rfl | rfl
  · exact .inl (hwk .stringOfListName)
  · exact .inr (hwk .charOfNatName)

theorem pinC_of {C : CoreI} {m m' : WM C.CS Pins.PinSt} {σ σ1 σ' : DS C} (h1 : σ1 = { σ with core := σ1.core })
    (h : m σ.core = m' σ1.core) (hr : pinC C m' σ1 = .ok ((), σ')) : pinC C m σ = .ok ((), σ') := by
  unfold pinC at hr ⊢
  rw [h]
  rw [h1] at hr
  exact hr

end

end ConLecheX86.F2.Prove.F9.Sg
