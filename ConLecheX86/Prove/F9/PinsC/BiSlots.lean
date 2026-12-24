import ConLecheX86.Prove.F9.PinClosed
import ConLecheX86.Prove.F9.PinsC.Iface

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.Prove.F9.PinsC

/-! ## The areas on values -/

def cvG (H : Nat → Option BV) (p : Nat) : Option ConstantVal := do
  let nm ← gN H (p + 1)
  let ty ← gE H (p + 2)
  let n ← gR H (p + 3)
  let lps ← if n ≤ 2 then (List.range n).mapM (fun j => gN H (p + 4 + j)) else none
  pure ⟨nm, lps, ty⟩

/-- An EQN area on values (`nat_op_certify`'s slots): the count at `b` (at most 7, the text's frame), equation `e`'s
left side at `b + 1 + 2 e`, its right side at `b + 2 + 2 e`. -/
def eqnG (H : Nat → Option BV) (b : Nat) : Option (List (Expr × Expr)) := do
  let n ← gR H b
  if n ≤ 7 then
    (List.range n).mapM fun e => do
      let l ← gE H (b + 1 + 2 * e)
      let r ← gE H (b + 2 + 2 * e)
      pure (l, r)
  else none

/-- The first slot of EQN area `k` (R0 `BI_EQN_*` = `8192 + 4 · eqnBase k`). -/
def eqnBase (k : Nat) : Nat := 1536 + 16 * k

/-- The name slots read (besides the operations'). -/
def siNameSlots : List Nat := [0, 3, 4, 5, 42, 43, 44, 57]

/-- Their names. -/
def siNames : List Name := [eqName, natName, natZeroName, natSuccName, boolName, boolTrueName, boolFalseName, reduceNatName]

/-- The term slots read. -/
def siExprSlots : List Nat := [69, 72, 73, 74, 81, 88, 89, 90, 91, 92, 93]

/-- Their terms. -/
def siExprs : List Expr :=
  [(.const natName []),
   (.sort .zero),
   (.sort (.succ .zero)),
   (.forallE (.const natName []) (.const natName [])),
   (.const boolName []),
   (reduceDeclPin reduceNatName),
   (reduceDeclPin reduceBoolName),
   (.forallE (.const natName []) (.forallE (.const natName []) (.const natName []))),
   (.forallE (.const natName []) (.forallE (.const natName []) (.const boolName []))),
   (reduceCertVar reduceNatName),
   (reduceCertVar reduceBoolName)]

/-- The pin records read (their first slots). -/
def siPinSlots : List Nat := [224, 1376, 1408, 1440]

/-- Their constant values. -/
def siPins : List ConstantVal := [natA.toConstantVal, boolCvA, (reduceOpCvA reduceNatName), (reduceOpCvA reduceBoolName)]

/-- The view of the slots, on values. -/
structure SIV where
  names : List Name
  ops : List Name
  exprs : List Expr
  pins : List ConstantVal
  eqns : List (List (Expr × Expr))
  certs : List (List (List Expr × Expr))
  deriving DecidableEq

/-- **The slots' view** of a ghost H. -/
def siG (H : Nat → Option BV) : Option SIV := do
  let ns ← siNameSlots.mapM (gN H)
  let os ← (List.range 15).mapM (fun j => gN H (27 + j))
  let es ← siExprSlots.mapM (gE H)
  let ps ← siPinSlots.mapM (cvG H)
  let qs ← (List.range 7).mapM (fun k => eqnG H (eqnBase k))
  let cs ← (List.range 8).mapM (fun c => certG H (certBase c))
  pure ⟨ns, os, es, ps, qs, cs⟩

/-- **What the slots must hold**: con-leche's terms, as the model interns them. -/
def siExpected : SIV :=
  ⟨siNames, natOpNames ++ natDivModNames, siExprs, siPins, natOpNames.map (natOpEquations 0),
    natDivModNames.map divModCertStmts⟩

/-- **THE SLOTS' FACT** (kernel `decide`, as `biTable_ok`): the ghost run of the pinned table succeeds and its slots
hold con-leche's terms. -/
theorem biSlots_ok : (runG biStrs biSteps ⟨emptyG, []⟩).bind (fun g => siG g.H) = some siExpected := by
  decide +kernel

/-- The view of `gH`. -/
theorem siG_gH : siG gH = some siExpected := by
  have h := biSlots_ok
  unfold gH
  unfold gRun
  cases hr : runG biStrs biSteps ⟨emptyG, []⟩ with
  | none => rw [hr] at h; simp at h
  | some g => rw [hr] at h; exact h

/-- The parts of the view. -/
theorem si_parts : siNameSlots.mapM (gN gH) = some siNames ∧
    (List.range 15).mapM (fun j => gN gH (27 + j)) = some (natOpNames ++ natDivModNames) ∧
    siExprSlots.mapM (gE gH) = some siExprs ∧ siPinSlots.mapM (cvG gH) = some siPins ∧
    (List.range 7).mapM (fun k => eqnG gH (eqnBase k)) = some (natOpNames.map (natOpEquations 0)) ∧
    (List.range 8).mapM (fun c => certG gH (certBase c)) = some (natDivModNames.map divModCertStmts) := by
  have h := siG_gH
  simp only [siG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨ns, hns, os, hos, es, hes, ps, hps, qs, hqs, cs, hcs, heq⟩ := h
  simp only [siExpected, SIV.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  exact ⟨hns, hos, hes, hps, hqs, hcs⟩

/-- A `mapM` in `Option`, read at an index whose two entries are known. -/
theorem mapM_at {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) {k : Nat}
    {a : α} {b : β} (ha : l[k]? = some a) (hb : r[k]? = some b) : f a = some b := by
  obtain ⟨b', hb', hr⟩ := mapM_getElem? h ha
  rw [hb] at hr; cases hr; exact hb'

/-! ## The areas' facts on values -/

def PinRecG (H : Nat → Option BV) (p : Nat) (cv : ConstantVal) : Prop :=
  gN H (p + 1) = some cv.name ∧ gE H (p + 2) = some cv.type ∧ gR H (p + 3) = some cv.levelParams.length ∧
    ∀ j n, cv.levelParams[j]? = some n → gN H (p + 4 + j) = some n

theorem cvG_spec {H : Nat → Option BV} {p : Nat} {cv : ConstantVal} (h : cvG H p = some cv) : PinRecG H p cv := by
  unfold cvG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨nm, hnm, ty, hty, n, hn, hl⟩ := h
  by_cases h2 : n ≤ 2
  · simp only [h2, ↓reduceIte, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨lps, hl, rfl⟩ := hl
    have hlen : lps.length = n := by
      have := ConLecheX86.Prove.F9.Pin.mapM_some_length hl
      simpa using this
    unfold PinRecG
    refine ⟨hnm, hty, by simpa [hlen] using hn, fun j x hj => ?_⟩
    replace hj : lps[j]? = some x := hj
    have hjn : j < n := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    obtain ⟨b, hb, hr⟩ := mapM_getElem? hl (List.getElem?_range hjn)
    rw [hj] at hr; cases hr; exact hb
  · simp [h2] at hl

/-- **An EQN area** at `b` holds the equations `eqs` (at most 7). -/
def EqnArea (H : Nat → Option BV) (b : Nat) (eqs : List (Expr × Expr)) : Prop :=
  eqs.length ≤ 7 ∧ gR H b = some eqs.length ∧
    ∀ e q, eqs[e]? = some q → gE H (b + 1 + 2 * e) = some q.1 ∧ gE H (b + 2 + 2 * e) = some q.2

theorem eqnG_spec {H : Nat → Option BV} {b : Nat} {eqs : List (Expr × Expr)} (h : eqnG H b = some eqs) :
    EqnArea H b eqs := by
  unfold eqnG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, hl⟩ := h
  by_cases h7 : n ≤ 7
  · simp only [h7, ↓reduceIte] at hl
    have hlen : eqs.length = n := by
      have := ConLecheX86.Prove.F9.Pin.mapM_some_length hl
      simpa using this
    unfold EqnArea
    refine ⟨by omega, by rw [hlen]; exact hn, fun e q hq => ?_⟩
    have hen : e < n := by
      have := (List.getElem?_eq_some_iff.mp hq).1
      omega
    obtain ⟨b', hb, hr⟩ := mapM_getElem? hl (List.getElem?_range hen)
    rw [hq] at hr; cases hr
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨l, hl', r, hr', rfl⟩ := hb
    exact ⟨hl', hr'⟩
  · simp [h7] at hl

/-- **A CERT area** at `b` holds the statements `cs` (M6's `certG`: at most 3; statement `s` at `q = b + 1 + 5 s`:
its hypothesis count (1 or 2) at `q`, the hypotheses from `q + 1`, the equation at `q + 3`). -/
def CertArea (H : Nat → Option BV) (b : Nat) (cs : List (List Expr × Expr)) : Prop :=
  cs.length ≤ 3 ∧ gR H b = some cs.length ∧
    ∀ s c, cs[s]? = some c → (c.1.length = 1 ∨ c.1.length = 2) ∧ gR H (b + 1 + 5 * s) = some c.1.length ∧
      (∀ j x, c.1[j]? = some x → gE H (b + 1 + 5 * s + 1 + j) = some x) ∧ gE H (b + 1 + 5 * s + 3) = some c.2

theorem certG_spec {H : Nat → Option BV} {b : Nat} {cs : List (List Expr × Expr)} (h : certG H b = some cs) :
    CertArea H b cs := by
  unfold certG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, hl⟩ := h
  by_cases h3 : n ≤ 3
  · simp only [h3, ↓reduceIte] at hl
    have hlen : cs.length = n := by
      have := ConLecheX86.Prove.F9.Pin.mapM_some_length hl
      simpa using this
    unfold CertArea
    refine ⟨by omega, by rw [hlen]; exact hn, fun s c hc => ?_⟩
    have hsn : s < n := by
      have := (List.getElem?_eq_some_iff.mp hc).1
      omega
    obtain ⟨b', hb, hr⟩ := mapM_getElem? hl (List.getElem?_range hsn)
    rw [hc] at hr; cases hr
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨nh, hnh, h1, hh1, hhs⟩ := hb
    by_cases n1 : nh = 1
    · subst n1
      simp only [↓reduceIte, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hhs
      obtain ⟨e, he, rfl⟩ := hhs
      refine ⟨Or.inl rfl, hnh, fun j x hj => ?_, he⟩
      cases j with
      | zero => simp at hj; subst hj; exact hh1
      | succ j => simp at hj
    · by_cases n2 : nh = 2
      · subst n2
        simp only [n1, ↓reduceIte, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hhs
        obtain ⟨h2, hh2, e, he, rfl⟩ := hhs
        refine ⟨Or.inr rfl, hnh, fun j x hj => ?_, he⟩
        match j, hj with
        | 0, hj => simp at hj; subst hj; exact hh1
        | 1, hj => simp at hj; subst hj; exact hh2
        | j + 2, hj => simp at hj
      · simp [n1, n2] at hhs
  · simp [h3] at hl

/-! ## The name slots -/

/-- `BI_N_EQ` (slot 0, byte 8192): `eqName`. Read by div_mod_pin: env_find(BI_N_EQ) (divModEnvGuardH: findN V2 eqName). -/
theorem slot_BI_N_EQ : gN gH 0 = some eqName := mapM_at si_parts.1 (k := 0) (a := 0) rfl rfl

/-- `BI_N_NAT` (slot 3, byte 8204): `natName`. Read by nat_op_guard (natIndOkH: findN V natName), reduce_pin (reduceElemOkH). -/
theorem slot_BI_N_NAT : gN gH 3 = some natName := mapM_at si_parts.1 (k := 1) (a := 3) rfl rfl

/-- `BI_N_NAT_ZERO` (slot 4, byte 8208): `natZeroName`. Read by nat_op_guard (natZeroOkH: findN V natZeroName). -/
theorem slot_BI_N_NAT_ZERO : gN gH 4 = some natZeroName := mapM_at si_parts.1 (k := 2) (a := 4) rfl rfl

/-- `BI_N_NAT_SUCC` (slot 5, byte 8212): `natSuccName`. Read by nat_op_guard (natSuccOkH: findN V natSuccName). -/
theorem slot_BI_N_NAT_SUCC : gN gH 5 = some natSuccName := mapM_at si_parts.1 (k := 3) (a := 5) rfl rfl

/-- `BI_N_BOOL` (slot 42, byte 8360): `boolName`. Read by nat_op_guard (natOpCodH: findN V boolName), reduce_pin (reduceElemOkH). -/
theorem slot_BI_N_BOOL : gN gH 42 = some boolName := mapM_at si_parts.1 (k := 4) (a := 42) rfl rfl

/-- `BI_N_BOOL_TRUE` (slot 43, byte 8364): `boolTrueName`. Read by nat_op_guard, div_mod_pin (boolCtorOkH / tyIs boolTrueName). -/
theorem slot_BI_N_BOOL_TRUE : gN gH 43 = some boolTrueName := mapM_at si_parts.1 (k := 5) (a := 43) rfl rfl

/-- `BI_N_BOOL_FALSE` (slot 44, byte 8368): `boolFalseName`. Read by nat_op_guard, div_mod_pin (boolCtorOkH / tyIs boolFalseName). -/
theorem slot_BI_N_BOOL_FALSE : gN gH 44 = some boolFalseName := mapM_at si_parts.1 (k := 6) (a := 44) rfl rfl

/-- **The operation name slots** 27 .. 41 (`nat_op_tbl`'s name and dependency slots): `natOpNames ++ natDivModNames`
in order. -/
theorem slot_ops {j : Nat} (hj : j < 15) : gN gH (27 + j) = (natOpNames ++ natDivModNames)[j]? := by
  obtain ⟨b, hb, hr⟩ := mapM_getElem? si_parts.2.1 (List.getElem?_range hj)
  have hb' : gN gH (27 + j) = some b := hb
  rw [hb', hr]

/-! ## The term slots -/

/-- `BI_NAT` (slot 69, byte 8468). Read by nat_op_guard (natZeroOkH's type), dm_cert_check (certAppliedH's natTy). -/
theorem slot_BI_NAT : gE gH 69 = some (.const natName []) := mapM_at si_parts.2.2.1 (k := 0) (a := 69) rfl rfl

/-- `BI_PROP` (slot 72, byte 8480). Read by dm_tp_check (typePinStoredH's absent case). -/
theorem slot_BI_PROP : gE gH 72 = some (.sort .zero) := mapM_at si_parts.2.2.1 (k := 1) (a := 72) rfl rfl

/-- `BI_TYPE` (slot 73, byte 8484). Read by nat_op_guard (natIndOkH's type; natOpCodH's Bool type). -/
theorem slot_BI_TYPE : gE gH 73 = some (.sort (.succ .zero)) := mapM_at si_parts.2.2.1 (k := 2) (a := 73) rfl rfl

/-- `BI_TY_NAT_SUCC` (slot 74, byte 8488). Read by nat_op_guard (natSuccOkH's type; natOpTyPinnedH of Nat.pred). -/
theorem slot_BI_TY_NAT_SUCC : gE gH 74 = some (.forallE (.const natName []) (.const natName [])) := mapM_at si_parts.2.2.1 (k := 3) (a := 74) rfl rfl

/-- `BI_BOOL` (slot 81, byte 8516). Read by nat_op_guard (boolCtorOkH), div_mod_pin (tyIs). -/
theorem slot_BI_BOOL : gE gH 81 = some (.const boolName []) := mapM_at si_parts.2.2.1 (k := 4) (a := 81) rfl rfl

/-- `BI_VAL_REDUCE_NAT` (slot 88, byte 8544). Read by reduce_pin (checkReducePinH's pin, Nat). -/
theorem slot_BI_VAL_REDUCE_NAT : gE gH 88 = some (reduceDeclPin reduceNatName) := mapM_at si_parts.2.2.1 (k := 5) (a := 88) rfl rfl

/-- `BI_VAL_REDUCE_BOOL` (slot 89, byte 8548). Read by reduce_pin (checkReducePinH's pin, Bool). -/
theorem slot_BI_VAL_REDUCE_BOOL : gE gH 89 = some (reduceDeclPin reduceBoolName) := mapM_at si_parts.2.2.1 (k := 6) (a := 89) rfl rfl

/-- `BI_TY_NAT_BIN` (slot 90, byte 8552). Read by nat_op_guard (natOpTyPinnedH of add sub mul pow and the natDivModNames). -/
theorem slot_BI_TY_NAT_BIN : gE gH 90 = some (.forallE (.const natName []) (.forallE (.const natName []) (.const natName []))) := mapM_at si_parts.2.2.1 (k := 7) (a := 90) rfl rfl

/-- `BI_TY_NAT_CMP` (slot 91, byte 8556). Read by nat_op_guard (natOpTyPinnedH of beq ble). -/
theorem slot_BI_TY_NAT_CMP : gE gH 91 = some (.forallE (.const natName []) (.forallE (.const natName []) (.const boolName []))) := mapM_at si_parts.2.2.1 (k := 8) (a := 91) rfl rfl

/-- `BI_CERTVAR_NAT` (slot 92, byte 8560). Read by reduce_pin (checkReducePinH's x, Nat). -/
theorem slot_BI_CERTVAR_NAT : gE gH 92 = some (reduceCertVar reduceNatName) := mapM_at si_parts.2.2.1 (k := 9) (a := 92) rfl rfl

/-- `BI_CERTVAR_BOOL` (slot 93, byte 8564). Read by reduce_pin (checkReducePinH's x, Bool). -/
theorem slot_BI_CERTVAR_BOOL : gE gH 93 = some (reduceCertVar reduceBoolName) := mapM_at si_parts.2.2.1 (k := 10) (a := 93) rfl rfl

/-! ## The pin records (`pin_matches`) -/

/-- `BI_PIN_NAT` (slot 224, byte 9088): `natA.toConstantVal`. Read by reduce_pin (reduceElemOkH, Nat: matchesPinH cvN natA.toConstantVal). -/
theorem pin_BI_PIN_NAT : PinRecG gH 224 natA.toConstantVal := cvG_spec (mapM_at si_parts.2.2.2.1 (k := 0) (a := 224) rfl rfl)

theorem lps_BI_PIN_NAT : natA.toConstantVal.levelParams = [] := by decide +kernel

/-- `BI_PIN_BOOL` (slot 1376, byte 13696): `boolCvA`. Read by reduce_pin (reduceElemOkH, Bool: matchesPinH cvB boolCvA). -/
theorem pin_BI_PIN_BOOL : PinRecG gH 1376 boolCvA := cvG_spec (mapM_at si_parts.2.2.2.1 (k := 1) (a := 1376) rfl rfl)

theorem lps_BI_PIN_BOOL : boolCvA.levelParams = [] := by decide +kernel

/-- `BI_PIN_REDUCE_NAT` (slot 1408, byte 13824): `(reduceOpCvA reduceNatName)`. Read by reduce_pin (reduceStoredOkH, Nat). -/
theorem pin_BI_PIN_REDUCE_NAT : PinRecG gH 1408 (reduceOpCvA reduceNatName) := cvG_spec (mapM_at si_parts.2.2.2.1 (k := 2) (a := 1408) rfl rfl)

theorem lps_BI_PIN_REDUCE_NAT : (reduceOpCvA reduceNatName).levelParams = [] := by decide +kernel

/-- `BI_PIN_REDUCE_BOOL` (slot 1440, byte 13952): `(reduceOpCvA reduceBoolName)`. Read by reduce_pin (reduceStoredOkH, Bool). -/
theorem pin_BI_PIN_REDUCE_BOOL : PinRecG gH 1440 (reduceOpCvA reduceBoolName) := cvG_spec (mapM_at si_parts.2.2.2.1 (k := 3) (a := 1440) rfl rfl)

theorem lps_BI_PIN_REDUCE_BOOL : (reduceOpCvA reduceBoolName).levelParams = [] := by decide +kernel

/-! ## The EQN areas (`nat_op_certify`) -/

/-- **EQN area `k`** (`nat_op_tbl` entry `k < 7`, its data slot): `natOpEquations 0 N` for the `k`-th name `N` of
`natOpNames`. -/
theorem eqn_area {k : Nat} {N : Name} (hN : natOpNames[k]? = some N) : EqnArea gH (eqnBase k) (natOpEquations 0 N) := by
  have hk : k < 7 := by
    have := (List.getElem?_eq_some_iff.mp hN).1
    simpa [natOpNames] using this
  exact eqnG_spec (mapM_at si_parts.2.2.2.2.1 (List.getElem?_range hk) (by simp [List.getElem?_map, hN]))

/-! ## The CERT areas (`div_mod_pin`, `dm_cert_check`) -/

/-- **CERT area `c`** (`nat_op_tbl` entry `7 + c`, its data slot): `divModCertStmts N` for the `c`-th name `N` of
`natDivModNames`. -/
theorem cert_area {c : Nat} {N : Name} (hN : natDivModNames[c]? = some N) :
    CertArea gH (certBase c) (divModCertStmts N) := by
  have hc : c < 8 := by
    have := (List.getElem?_eq_some_iff.mp hN).1
    simpa [natDivModNames] using this
  exact certG_spec (mapM_at si_parts.2.2.2.2.2 (List.getElem?_range hc) (by simp [List.getElem?_map, hN]))

/-! ## In the store: under the pin view, the cells decode to these values -/

variable {st : Store} {hs : List (BitVec 32)}

/-- An EQN area, in the store. -/
theorem dec_eqnArea (h : PinsOK st hs) (hc : st.ctx = []) {b : Nat} {eqs : List (Expr × Expr)} (ha : EqnArea gH b eqs) :
    eqs.length ≤ 7 ∧ hslot hs b = eqs.length ∧
      ∀ e q, eqs[e]? = some q → st.decodeE (hslot hs (b + 1 + 2 * e)) = some q.1 ∧
        st.decodeE (hslot hs (b + 2 + 2 * e)) = some q.2 :=
  ⟨ha.1, h.raw ha.2.1, fun e q hq => ⟨h.exprC hc (ha.2.2 e q hq).1, h.exprC hc (ha.2.2 e q hq).2⟩⟩

/-- A CERT area, in the store. -/
theorem dec_certArea (h : PinsOK st hs) (hc : st.ctx = []) {b : Nat} {cs : List (List Expr × Expr)} (ha : CertArea gH b cs) :
    cs.length ≤ 3 ∧ hslot hs b = cs.length ∧
      ∀ s c, cs[s]? = some c → (c.1.length = 1 ∨ c.1.length = 2) ∧ hslot hs (b + 1 + 5 * s) = c.1.length ∧
        (∀ j x, c.1[j]? = some x → st.decodeE (hslot hs (b + 1 + 5 * s + 1 + j)) = some x) ∧
        st.decodeE (hslot hs (b + 1 + 5 * s + 3)) = some c.2 :=
  ⟨ha.1, h.raw ha.2.1, fun s c hs =>
    ⟨(ha.2.2 s c hs).1, h.raw (ha.2.2 s c hs).2.1, fun j x hj => h.exprC hc ((ha.2.2 s c hs).2.2.1 j x hj),
      h.exprC hc (ha.2.2 s c hs).2.2.2⟩⟩

/-- The operation name slots, in the store. -/
theorem dec_ops (h : PinsOK st hs) {j : Nat} {N : Name} (hN : (natOpNames ++ natDivModNames)[j]? = some N) :
    st.decodeN (hslot hs (27 + j)) = some N := by
  have hj : j < 15 := by
    have := (List.getElem?_eq_some_iff.mp hN).1
    simpa [natOpNames, natDivModNames] using this
  exact h.name (by rw [slot_ops hj, hN])

theorem dec_BI_N_EQ (h : PinsOK st hs) : st.decodeN (hslot hs 0) = some eqName := h.name slot_BI_N_EQ
theorem dec_BI_N_NAT (h : PinsOK st hs) : st.decodeN (hslot hs 3) = some natName := h.name slot_BI_N_NAT
theorem dec_BI_N_NAT_ZERO (h : PinsOK st hs) : st.decodeN (hslot hs 4) = some natZeroName := h.name slot_BI_N_NAT_ZERO
theorem dec_BI_N_NAT_SUCC (h : PinsOK st hs) : st.decodeN (hslot hs 5) = some natSuccName := h.name slot_BI_N_NAT_SUCC
theorem dec_BI_N_BOOL (h : PinsOK st hs) : st.decodeN (hslot hs 42) = some boolName := h.name slot_BI_N_BOOL
theorem dec_BI_N_BOOL_TRUE (h : PinsOK st hs) : st.decodeN (hslot hs 43) = some boolTrueName := h.name slot_BI_N_BOOL_TRUE
theorem dec_BI_N_BOOL_FALSE (h : PinsOK st hs) : st.decodeN (hslot hs 44) = some boolFalseName := h.name slot_BI_N_BOOL_FALSE

theorem dec_BI_NAT (h : PinsOK st hs) :
    st.decodeE (hslot hs 69) = some (.const natName []) :=
  h.expr slot_BI_NAT
theorem dec_BI_PROP (h : PinsOK st hs) :
    st.decodeE (hslot hs 72) = some (.sort .zero) :=
  h.expr slot_BI_PROP
theorem dec_BI_TYPE (h : PinsOK st hs) :
    st.decodeE (hslot hs 73) = some (.sort (.succ .zero)) :=
  h.expr slot_BI_TYPE
theorem dec_BI_TY_NAT_SUCC (h : PinsOK st hs) :
    st.decodeE (hslot hs 74) = some (.forallE (.const natName []) (.const natName [])) :=
  h.expr slot_BI_TY_NAT_SUCC
theorem dec_BI_BOOL (h : PinsOK st hs) :
    st.decodeE (hslot hs 81) = some (.const boolName []) :=
  h.expr slot_BI_BOOL
theorem dec_BI_VAL_REDUCE_NAT (h : PinsOK st hs) :
    st.decodeE (hslot hs 88) = some (reduceDeclPin reduceNatName) :=
  h.expr slot_BI_VAL_REDUCE_NAT
theorem dec_BI_VAL_REDUCE_BOOL (h : PinsOK st hs) :
    st.decodeE (hslot hs 89) = some (reduceDeclPin reduceBoolName) :=
  h.expr slot_BI_VAL_REDUCE_BOOL
theorem dec_BI_TY_NAT_BIN (h : PinsOK st hs) :
    st.decodeE (hslot hs 90) = some (.forallE (.const natName []) (.forallE (.const natName []) (.const natName []))) :=
  h.expr slot_BI_TY_NAT_BIN
theorem dec_BI_TY_NAT_CMP (h : PinsOK st hs) :
    st.decodeE (hslot hs 91) = some (.forallE (.const natName []) (.forallE (.const natName []) (.const boolName []))) :=
  h.expr slot_BI_TY_NAT_CMP
theorem dec_BI_CERTVAR_NAT (h : PinsOK st hs) (hc : st.ctx = []) :
    st.decodeE (hslot hs 92) = some (reduceCertVar reduceNatName) :=
  h.exprC hc slot_BI_CERTVAR_NAT
theorem dec_BI_CERTVAR_BOOL (h : PinsOK st hs) (hc : st.ctx = []) :
    st.decodeE (hslot hs 93) = some (reduceCertVar reduceBoolName) :=
  h.exprC hc slot_BI_CERTVAR_BOOL

theorem dec_BI_PIN_NAT (h : PinsOK st hs) :
    st.decodeN (hslot hs 225) = some natA.toConstantVal.name ∧ st.decodeE (hslot hs 226) = some natA.toConstantVal.type ∧
      hslot hs 227 = 0 :=
  ⟨h.name (pin_BI_PIN_NAT).1, h.expr (pin_BI_PIN_NAT).2.1, (h.raw (pin_BI_PIN_NAT).2.2.1).trans (by simp [lps_BI_PIN_NAT])⟩
theorem dec_BI_PIN_BOOL (h : PinsOK st hs) :
    st.decodeN (hslot hs 1377) = some boolCvA.name ∧ st.decodeE (hslot hs 1378) = some boolCvA.type ∧
      hslot hs 1379 = 0 :=
  ⟨h.name (pin_BI_PIN_BOOL).1, h.expr (pin_BI_PIN_BOOL).2.1, (h.raw (pin_BI_PIN_BOOL).2.2.1).trans (by simp [lps_BI_PIN_BOOL])⟩
theorem dec_BI_PIN_REDUCE_NAT (h : PinsOK st hs) :
    st.decodeN (hslot hs 1409) = some (reduceOpCvA reduceNatName).name ∧ st.decodeE (hslot hs 1410) = some (reduceOpCvA reduceNatName).type ∧
      hslot hs 1411 = 0 :=
  ⟨h.name (pin_BI_PIN_REDUCE_NAT).1, h.expr (pin_BI_PIN_REDUCE_NAT).2.1, (h.raw (pin_BI_PIN_REDUCE_NAT).2.2.1).trans (by simp [lps_BI_PIN_REDUCE_NAT])⟩
theorem dec_BI_PIN_REDUCE_BOOL (h : PinsOK st hs) :
    st.decodeN (hslot hs 1441) = some (reduceOpCvA reduceBoolName).name ∧ st.decodeE (hslot hs 1442) = some (reduceOpCvA reduceBoolName).type ∧
      hslot hs 1443 = 0 :=
  ⟨h.name (pin_BI_PIN_REDUCE_BOOL).1, h.expr (pin_BI_PIN_REDUCE_BOOL).2.1, (h.raw (pin_BI_PIN_REDUCE_BOOL).2.2.1).trans (by simp [lps_BI_PIN_REDUCE_BOOL])⟩

end ConLecheX86.Prove.F9.PinsC
