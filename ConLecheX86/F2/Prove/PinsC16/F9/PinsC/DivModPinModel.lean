import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCuts
import ConLecheX86.Prove.F9.PinsC.CrGlue
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.Prove.F9.PinsC.SubstMemo
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Repair1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.PinsC.CrGlue
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.F2.Prove.F9.PinsC.InternHit
import ConLecheX86.F2.Prove.F9.PinsC.SubstMemo
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins ConLecheX86.Link ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Store (Tables2)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws MD RD loopM contA contG afterSps afterHits scaList rdOf prfOf)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

/-! ## The hypothesis of the entry -/

def guardM (C : CoreI) (V : EnvV) (ci : CInfoH) (N : Name) (c : Handle) : WM C.CS Bool := do
  let g ← natOpGuardHF2 C (V.pushOvl ci) N
  if g then natOpStoredOkHF2 C (V.pushOvl ci) N c else pure false

def GuardSpec (C : CoreI) (T : Tables2) : Prop :=
  ∀ (x : QX T) (a : NOGArgs) (s : C.CS) (N : Name), C.store s = x.st → QRep x →
    (∃ ent, x.st.nodes[a.cv.name]? = some ent) → (∃ ent, x.st.nodes[a.cv.type]? = some ent) →
    x.st.decodeN a.cv.name = some N → natOpGuardM x a = some true →
    guardM C x.V (.defnInfo a.cv a.v a.hh) N a.cv.name s = .ok (true, s)

/-! ## The monad's steps -/

section Steps

variable {C : CoreI}

theorem nameOf_ok {s : C.CS} {c : Handle} {N : Name} (h : (C.store s).decodeN c = some N) :
    nameOf C c s = .ok (N, s) := by
  simp only [nameOf, h]

theorem getSt_ok {s : C.CS} : getSt C s = .ok (C.store s, s) := rfl

theorem exprH_hit (hL : CoreLaws C) {s : C.CS} {T : Expr} {h : Handle} (hw : (C.store s).WF)
    (hd : (C.store s).decodeE h = some T) : exprHF2 C T s = .ok (h, s) := by
  simp only [exprHF2, CoreI.liftStore, ConLecheX86.F2.Prove.F9.PinsC.internExprT_hit hw hd, hL.ws]

theorem nameH_hit (hL : CoreLaws C) {s : C.CS} {N : Name} {h : Handle} (hw : (C.store s).WF)
    (hd : (C.store s).decodeN h = some N) : nameHF2 C N s = .ok (h, s) := by
  simp only [nameHF2, CoreI.liftStore, ConLecheX86.F2.Prove.F9.PinsC.internNameT_hit hw N hd, hL.ws]

theorem exprsH_hit (hL : CoreLaws C) {s : C.CS} {Ts : List Expr} {hs : List Handle} (hw : (C.store s).WF)
    (hd : (C.store s).decEs hs = some Ts) : C.liftStore (internExprsTF2 Ts) s = .ok (hs, s) := by
  simp only [CoreI.liftStore, ConLecheX86.F2.Prove.F9.PinsC.internExprsT_hit hw hd, hL.ws]

/-- `findN` of a name a handle already decodes to: the lookup by that handle, the state itself. -/
theorem findN_self (hL : CoreLaws C) {s : C.CS} {V : EnvV} {N : Name} {h : Handle}
    (hw : (C.store s).WF) (hd : (C.store s).decodeN h = some N) :
    ConLecheX86.Model.NatPins.findNF2 C V N s = .ok (V.findV (C.store s) h, s) := by
  simp only [ConLecheX86.Model.NatPins.findNF2]
  rw [wm_bind_ok (nameH_hit hL hw hd), wm_bind_ok getSt_ok]; rfl

theorem findHd_ok {s : C.CS} {V : EnvV} {c : Handle} : findHd C V c s = .ok (V.findV (C.store s) c, s) := by
  simp only [findHd]
  rw [wm_bind_ok getSt_ok]; rfl

theorem isExpr_hit (hL : CoreLaws C) {s : C.CS} {T : Expr} {h h' : Handle} (hw : (C.store s).WF)
    (hd : (C.store s).decodeE h = some T) : isExprF2 C h' T s = .ok (h' == h, s) := by
  simp only [isExprF2]
  rw [wm_bind_ok (exprH_hit hL hw hd)]; rfl

/-- `allFoundH` over well-known names: the lookups by the well-known handles, the state itself. -/
theorem allFoundH_self (hL : CoreLaws C) {V : EnvV} : ∀ (ks : List WkN) {s : C.CS}, (C.store s).WF →
    WkOK (C.store s) V.wk →
    allFoundHF2 C V (ks.map WkN.name) s = .ok (ks.all (fun k => (V.findV (C.store s) (V.wk.get k)).isSome), s)
  | [], s, _, _ => rfl
  | k :: ks, s, hwf, hwk => by
    simp only [List.map_cons, allFoundHF2, List.all_cons]
    rw [wm_bind_ok (findN_self hL (V := V) hwf (hwk k))]
    cases hb : (V.findV (C.store s) (V.wk.get k)).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rfl
    · simp only [↓reduceIte, Bool.true_and]
      exact allFoundH_self hL ks hwf hwk

/-- **`litFlagsH` is the triple of the view's literal flags, the state itself.** -/
theorem litFlagsH_self (hL : CoreLaws C) {V : EnvV} {s : C.CS} (hwf : (C.store s).WF)
    (hwk : WkOK (C.store s) V.wk) :
    ConLecheX86.Model.NatPins.litFlagsHF2 C V s =
      .ok ((natLitH (C.store s) V V.wk, ConLecheX86.Model.litFlagsH (C.store s) V V.wk), s) := by
  have l1 : ([natName, natZeroName, natSuccName] : List Name) =
      [WkN.natName, WkN.natZeroName, WkN.natSuccName].map WkN.name := rfl
  have l2 : ConLecheX86.Model.NatPins.byteLitNames =
      [WkN.natName, WkN.natZeroName, WkN.natSuccName, WkN.byteArrayName, WkN.byteArrayMkName, WkN.arrayName,
        WkN.arrayMkName, WkN.uint8Name, WkN.uint8OfNatName, WkN.listName, WkN.listNilName,
        WkN.listConsName].map WkN.name := rfl
  have l3 : ([stringName, stringOfByteArrayName, charOfNatName] : List Name) =
      [WkN.stringName, WkN.stringOfByteArrayName, WkN.charOfNatName].map WkN.name := rfl
  unfold ConLecheX86.Model.NatPins.litFlagsHF2
  rw [l1, l2, l3, wm_bind_ok (allFoundH_self hL _ hwf hwk),
    wm_bind_ok (allFoundH_self hL _ hwf hwk), wm_bind_ok (allFoundH_self hL _ hwf hwk),
    wm_pure_eq]
  simp only [natLitH, ConLecheX86.Model.litFlagsH, strLitH, byteLitH, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_assoc]

/-- A store function run in the core's state. -/
theorem liftStore_ok {α : Type} {f : Store → Option (α × Store)} {s : C.CS} {a : α} {st' : Store}
    (h : f (C.store s) = some (a, st')) : C.liftStore f s = .ok (a, C.withStore s st') := by
  simp only [CoreI.liftStore, h]

end Steps

/-! ## Small facts -/

theorem findV_pushOvl_self (st : Store) (V : EnvV) (ci : CInfoH) :
    (V.pushOvl ci).findV st ci.cv.name = some ci := by
  simp [EnvV.findV, EnvV.pushOvl]

/-- The same, for a definition record. -/
theorem findV_pushOvl_defn (st : Store) (V : EnvV) (cv : CValH) (v : Handle) (hh : ReducibilityHint) :
    (V.pushOvl (.defnInfo cv v hh)).findV st cv.name = some (.defnInfo cv v hh) :=
  findV_pushOvl_self st V (.defnInfo cv v hh)

/-- A lookup at the overlay by another name handle is the view's lookup. -/
theorem findV_pushOvl_ne (st : Store) (V : EnvV) (ci : CInfoH) {h : Handle} (hne : ci.cv.name ≠ h) :
    (V.pushOvl ci).findV st h = V.findV st h := by
  simp [EnvV.findV, EnvV.pushOvl, hne]

/-- Two handles with different decodes are different. -/
theorem ne_of_decodeN {st : Store} {a b : Handle} {A B : Name} (ha : st.decodeN a = some A)
    (hb : st.decodeN b = some B) (hne : A ≠ B) : a ≠ b := by
  rintro rfl
  rw [ha] at hb
  exact hne (Option.some.inj hb)

theorem eq_notin : eqName ∉ natDivModNames := by decide
theorem true_notin : boolTrueName ∉ natDivModNames := by decide
theorem false_notin : boolFalseName ∉ natDivModNames := by decide

/-- `nat_shape(n, 0, t, 0)` said `true`: the name is found at the view, its type is `t` by handle. -/
theorem natShapeM_true {T : Tables2} {x : QX T} {n t : Nat} (h : natShapeM x n 0 t 0 = true) :
    ∃ ci, x.V.findV x.st n = some ci ∧ ci.cv.type = t := by
  unfold natShapeM at h
  split at h
  · next ci hf =>
    refine ⟨ci, hf, ?_⟩
    simp only [decide_eq_true_eq] at h
    exact h.2.1
  · cases h

/-! ## (1) The entry: the environment guard as the callees answer it -/

section Entry

variable {C : CoreI}

/-- `guardM` said `true`: both of its parts said `true`. -/
theorem guardM_true {V : EnvV} {ci : CInfoH} {N : Name} {c : Handle} {s s' : C.CS}
    (h : guardM C V ci N c s = .ok (true, s')) :
    ∃ s₁, natOpGuardHF2 C (V.pushOvl ci) N s = .ok (true, s₁) ∧
      natOpStoredOkHF2 C (V.pushOvl ci) N c s₁ = .ok (true, s') := by
  unfold guardM at h
  cases h1 : natOpGuardHF2 C (V.pushOvl ci) N s with
  | error e => rw [wm_bind_err h1] at h; cases h
  | ok p =>
    obtain ⟨b, s₁⟩ := p
    rw [wm_bind_ok h1] at h
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
    | true => exact ⟨s₁, rfl, h⟩

theorem tyIs_found {T : Tables2} (x : QX T) (ci : CInfoH) {n t : Handle} (hne : ci.cv.name ≠ n)
    (hsh : natShapeM x n 0 t 0 = true) :
    ∃ ci', (x.V.pushOvl ci).findV x.st n = some ci' ∧ ci'.cv.type = t := by
  obtain ⟨ci', hf, hty⟩ := natShapeM_true hsh
  exact ⟨ci', by rw [findV_pushOvl_ne _ _ _ hne, hf], hty⟩

/-- **The environment guard said `true`**: `nat_op_guard`'s model said `true` (through `GuardSpec`), `env_find(BI_N_EQ)` found a record
at the view, `nat_shape(Bool.true | Bool.false, 0, BI_BOOL, 0)` said `true`; the state is the entry's. -/
theorem divModEnvGuardH_true (hL : CoreLaws C) {T : Tables2} (hG : GuardSpec C T) (x : QX T) (a : NOGArgs)
    {s : C.CS} {N : Name} {he hT hF hB : Handle} (hs : C.store s = x.st) (hR : QRep x) (hwf : x.st.WF2)
    (hn1 : ∃ ent, x.st.nodes[a.cv.name]? = some ent) (hn2 : ∃ ent, x.st.nodes[a.cv.type]? = some ent)
    (hN : x.st.decodeN a.cv.name = some N) (hNm : N ∈ natDivModNames) (hg : natOpGuardM x a = some true)
    (dE : x.st.decodeN he = some eqName) (hfE : (x.V.findV x.st he).isSome = true)
    (dT : x.st.decodeN hT = some boolTrueName) (hsT : natShapeM x hT 0 hB 0 = true)
    (dF : x.st.decodeN hF = some boolFalseName) (hsF : natShapeM x hF 0 hB 0 = true)
    (dB : x.st.decodeE hB = some (.const boolName [])) :
    divModEnvGuardHF2 C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) N a.cv.name s = .ok (true, s) := by
  have hne : ∀ {h : Handle} {M : Name}, x.st.decodeN h = some M → M ∉ natDivModNames → a.cv.name ≠ h :=
    fun hd hM => ne_of_decodeN hN hd (fun hNM => hM (hNM ▸ hNm))
  obtain ⟨s₁, h1, h2⟩ := guardM_true (hG x a s N hs hR hn1 hn2 hN hg)
  unfold divModEnvGuardHF2
  rw [wm_bind_ok h1]
  simp only [↓reduceIte]
  rw [wm_bind_ok h2]
  simp only [↓reduceIte]
  rw [wm_bind_ok (findN_self hL (V := x.V.pushOvl (.defnInfo a.cv a.v a.hh)) (hs ▸ hwf.toWF) (hs ▸ dE)), hs,
    findV_pushOvl_ne _ _ (.defnInfo a.cv a.v a.hh) (hne dE eq_notin), hfE]
  simp only [↓reduceIte]
  obtain ⟨c₁, f₁, t₁⟩ := tyIs_found x (.defnInfo a.cv a.v a.hh) (hne dT true_notin) hsT
  obtain ⟨c₂, f₂, t₂⟩ := tyIs_found x (.defnInfo a.cv a.v a.hh) (hne dF false_notin) hsF
  rw [bind_assoc, wm_bind_ok (findN_self hL (V := x.V.pushOvl (.defnInfo a.cv a.v a.hh)) (hs ▸ hwf.toWF) (hs ▸ dT)),
    hs, f₁]
  simp only
  rw [wm_bind_ok (isExpr_hit hL (hs ▸ hwf.toWF) (hs ▸ dB)), t₁]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [wm_bind_ok (findN_self hL (V := x.V.pushOvl (.defnInfo a.cv a.v a.hh)) (hs ▸ hwf.toWF) (hs ▸ dF)), hs, f₂]
  simp only
  rw [isExpr_hit hL (hs ▸ hwf.toWF) (hs ▸ dB), t₂]
  simp

/-- **The entry of the model** (the environment guard passed as the callees answered, the stored value read back
from the overlay, the flags computed at the entry's store): the rest is the statement loop from statement 0, then
the variant loop from round 0. -/
theorem checkDivModPinH_entry (hL : CoreLaws C) {T : Tables2} (hG : GuardSpec C T) (x : QX T) (a : NOGArgs)
    (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle)
    {s : C.CS} {N : Name} {he hT hF hB : Handle} (hs : C.store s = x.st) (hR : QRep x) (hwf : x.st.WF2)
    (hn1 : ∃ ent, x.st.nodes[a.cv.name]? = some ent) (hn2 : ∃ ent, x.st.nodes[a.cv.type]? = some ent)
    (hN : x.st.decodeN a.cv.name = some N) (hNm : N ∈ natDivModNames) (hg : natOpGuardM x a = some true)
    (dE : x.st.decodeN he = some eqName) (hfE : (x.V.findV x.st he).isSome = true)
    (dT : x.st.decodeN hT = some boolTrueName) (hsT : natShapeM x hT 0 hB 0 = true)
    (dF : x.st.decodeN hF = some boolFalseName) (hsF : natShapeM x hF 0 hB 0 = true)
    (dB : x.st.decodeE hB = some (.const boolName [])) :
    checkDivModPinHF2 C pins pst inl x.V (.defnInfo a.cv a.v a.hh) a.cv.name s =
      (stmtsSubstH.goF2 C a.cv.name a.v (divModCertStmts N) >>= fun tl =>
        divModLoopHF2 C x.V (natLitH x.st x.V x.V.wk, ConLecheX86.Model.litFlagsH x.st x.V x.V.wk) N a.cv.name a.v tl inl 0 pst
          pins) s := by
  unfold checkDivModPinHF2
  rw [wm_bind_ok (nameOf_ok (hs ▸ hN))]
  rw [wm_bind_ok (divModEnvGuardH_true hL hG x a hs hR hwf hn1 hn2 hN hNm hg dE hfE dT hsT dF hsF dB)]
  simp only [↓reduceIte]
  rw [wm_bind_ok findHd_ok, findV_pushOvl_defn]
  simp only
  rw [wm_bind_ok (litFlagsH_self hL (hs ▸ hwf.toWF) (hs ▸ hR.okv.wk)), hs]
  rfl

end Entry

/-! ## (2) The statement loop: `stmtsSubstH` as the code's `subst_const0` calls -/

section Stmts

variable {C : CoreI}

/-- One statement of `stmtsSubstH.go`: the hypotheses' slots decode to the statement's hypotheses, the equation's
slot to its equation (the model's interns are finds); `substConst0ListH` over the hypotheses answered `hs'` at
`st₁`, `substConst0H` of the equation answered `e'` at `st₂`. -/
theorem go_cons (hL : CoreLaws C) {β : Type} {s : C.CS} {c v he e' : Handle} {hs hs' : List Handle}
    {hyps : List Expr} {E : Expr} {Nc : Name} {Rv : Expr} {st₁ st₂ : Store}
    (rest : List (List Expr × Expr)) (k : List (List Handle × Handle) → WM C.CS β)
    (hwf : (C.store s).WF) (dc : (C.store s).decodeN c = some Nc) (dv : (C.store s).decodeE v = some Rv)
    (dhs : (C.store s).decEs hs = some hyps) (dE : (C.store s).decodeE he = some E)
    (r₁ : substConst0ListHF2 c v hs (C.store s) = some (hs', st₁))
    (r₂ : substConst0HF2 c v st₁ he = some (e', st₂)) :
    (stmtsSubstH.goF2 C c v ((hyps, E) :: rest) >>= k) s =
      (stmtsSubstH.goF2 C c v rest >>= fun tl => k ((hs', e') :: tl)) (C.withStore (C.withStore s st₁) st₂) := by
  obtain ⟨g₁, -⟩ := ConLecheX86.Link.NatPins.substConst0ListH_specF2 hs hwf dc dv dhs r₁
  obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
  simp only [stmtsSubstH.goF2, bind_assoc]
  rw [wm_bind_ok (exprsH_hit hL hwf dhs), wm_bind_ok (liftStore_ok r₁)]
  rw [wm_bind_ok (exprH_hit hL (by rw [hL.sw]; exact w₁) (by rw [hL.sw]; exact decodeE_ext x₁ dE))]
  rw [wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact r₂))]
  simp only [pure_bind]

/-- `substConst0ListH` of one hypothesis: the one `subst_const0` call's answer. -/
theorem substConst0ListH_one {c v h₁ h₁' : Handle} {st st₁ : Store}
    (r₁ : substConst0HF2 c v st h₁ = some (h₁', st₁)) : substConst0ListHF2 c v [h₁] st = some ([h₁'], st₁) := by
  simp only [substConst0ListHF2, r₁]

/-- `substConst0ListH` of two hypotheses: the two `subst_const0` calls' answers, in order. -/
theorem substConst0ListH_two {c v h₁ h₂ h₁' h₂' : Handle} {st st₁ st₂ : Store}
    (r₁ : substConst0HF2 c v st h₁ = some (h₁', st₁)) (r₂ : substConst0HF2 c v st₁ h₂ = some (h₂', st₂)) :
    substConst0ListHF2 c v [h₁, h₂] st = some ([h₁', h₂'], st₂) := by
  simp only [substConst0ListHF2, r₁, r₂]

/-- **A statement of one hypothesis** (the code: `subst_const0(c, v, hyp 1)` answered `h₁'` at `st₁`, then
`subst_const0(c, v, eq)` answered `e'` at `st₂`; the state the code's two calls leave). -/
theorem go_step1 (hL : CoreLaws C) {β : Type} {s : C.CS} {c v h₁ he h₁' e' : Handle} {H₁ E : Expr} {Nc : Name}
    {Rv : Expr} {st₁ st₂ : Store} (rest : List (List Expr × Expr)) (k : List (List Handle × Handle) → WM C.CS β)
    (hwf : (C.store s).WF) (dc : (C.store s).decodeN c = some Nc) (dv : (C.store s).decodeE v = some Rv)
    (d₁ : (C.store s).decodeE h₁ = some H₁) (dE : (C.store s).decodeE he = some E)
    (r₁ : substConst0HF2 c v (C.store s) h₁ = some (h₁', st₁)) (r₂ : substConst0HF2 c v st₁ he = some (e', st₂)) :
    (stmtsSubstH.goF2 C c v (([H₁], E) :: rest) >>= k) s =
      (stmtsSubstH.goF2 C c v rest >>= fun tl => k (([h₁'], e') :: tl)) (C.withStore (C.withStore s st₁) st₂) :=
  go_cons hL rest k hwf dc dv (by simp [Store.decEs, d₁]) dE (substConst0ListH_one r₁) r₂

/-- **A statement of two hypotheses** (the code: `subst_const0` of hyp 1, hyp 2, then eq, each on the store the
previous one left; the state the code's three calls leave). -/
theorem go_step2 (hL : CoreLaws C) {β : Type} {s : C.CS} {c v h₁ h₂ he h₁' h₂' e' : Handle} {H₁ H₂ E : Expr}
    {Nc : Name} {Rv : Expr} {st₁ st₂ st₃ : Store} (rest : List (List Expr × Expr))
    (k : List (List Handle × Handle) → WM C.CS β)
    (hwf : (C.store s).WF) (dc : (C.store s).decodeN c = some Nc) (dv : (C.store s).decodeE v = some Rv)
    (d₁ : (C.store s).decodeE h₁ = some H₁) (d₂ : (C.store s).decodeE h₂ = some H₂)
    (dE : (C.store s).decodeE he = some E)
    (r₁ : substConst0HF2 c v (C.store s) h₁ = some (h₁', st₁)) (r₂ : substConst0HF2 c v st₁ h₂ = some (h₂', st₂))
    (r₃ : substConst0HF2 c v st₂ he = some (e', st₃)) :
    (stmtsSubstH.goF2 C c v (([H₁, H₂], E) :: rest) >>= k) s =
      (stmtsSubstH.goF2 C c v rest >>= fun tl => k (([h₁', h₂'], e') :: tl))
        (C.withStore (C.withStore (C.withStore s st₁) st₂) st₃) := by
  rw [hL.ww s st₁ st₂]
  exact go_cons hL rest k hwf dc dv (by simp [Store.decEs, d₁, d₂]) dE (substConst0ListH_two r₁ r₂) r₃

/-- **The statement loop's end**: no statement left, the variant loop on the substituted statements. -/
theorem go_nil {β : Type} (c v : Handle) (k : List (List Handle × Handle) → WM C.CS β) :
    (stmtsSubstH.goF2 C c v [] >>= k) = k [] := by
  simp only [stmtsSubstH.goF2, pure_bind]

/-- A list's element at `s`: the drop at `s` is it, then the drop at `s + 1`. -/
theorem drop_of_getElem? {α : Type} {l : List α} {s : Nat} {a : α} (h : l[s]? = some a) :
    l.drop s = a :: l.drop (s + 1) := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hl, he]

end Stmts

/-! ## (3) A round's head: `pn_variant`, then the op block's handles -/

section Round

/-- An element of a list mapped to `some` by `mapM`: its image is the element of the result. -/
theorem mapM_getD {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' → ∀ {i : Nat} (d : α) (d' : β), i < l'.length →
      g (l.getD i d) = some (l'.getD i d')
  | [], l', h, i, d, d', hi => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hi
  | a :: l, l', h, i, d, d', hi => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases i with
    | zero => simpa using hb
    | succ i =>
      simp only [List.getD_cons_succ]
      exact mapM_getD hbs d d' (by simpa using hi)

/-- A type pin's decode, as `decSet` takes it (the name handle, the type handle). -/
abbrev tpDec (st : Store) (p : Handle × Handle) : Option (Name × Expr) := opt2 Prod.mk (st.decodeN p.1) (st.decodeE p.2)

/-- **The op block `f` of a decoding variant** (`decSet`, M6): its pin decodes to the variant's pin of the op, its
proofs to the op's certificate proofs, its type pins to the op's type pins (`f` the op's index in `natDivModNames`,
`opOrder`). -/
theorem decSet_op {st : Store} {q : Pins.PinSetH} {ps : NatOpPinSet} {f : Nat} {N : Name}
    (h : Pins.decSet st q = some ps) (hf : natDivModNames[f]? = some N) :
    st.decodeE (q.pins.getD f 0) = some (divModDeclPin ps N) ∧
      (q.proofs.getD f []).mapM st.decodeE = some (divModCertProofs ps N) ∧
      (q.typePins.getD f []).mapM (tpDec st) = some (divModTypePins ps N) := by
  simp only [Pins.decSet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨tc, -, lp, hp, lq, hq, lt, ht, hm⟩ := h
  have ht' : q.typePins.mapM (·.mapM (tpDec st)) = some lt := by
    rw [← ht]
  unfold Pins.mkSet at hm
  split at hm
  · next p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 =>
    simp only [Option.some.injEq] at hm
    subst hm
    have hf8 : f < 8 := by
      have := (List.getElem?_eq_some_iff.mp hf).1; simpa [natDivModNames] using this
    have ep := mapM_getD hp (i := f) 0 (.bvar 0) (by simp; omega)
    have eq' := mapM_getD hq (i := f) [] [] (by simp; omega)
    have et := mapM_getD ht' (i := f) [] [] (by simp; omega)
    match f, hf with
    | 0, hf => simp [natDivModNames] at hf; subst hf; exact ⟨ep, eq', et⟩
    | 1, hf => simp [natDivModNames] at hf; subst hf; exact ⟨ep, eq', et⟩
    | 2, hf => simp [natDivModNames] at hf; subst hf; exact ⟨ep, eq', et⟩
    | 3, hf => simp [natDivModNames] at hf; subst hf; exact ⟨ep, eq', et⟩
    | 4, hf => simp [natDivModNames] at hf; subst hf; exact ⟨ep, eq', et⟩
    | 5, hf => simp [natDivModNames] at hf; subst hf; exact ⟨ep, eq', et⟩
    | 6, hf => simp [natDivModNames] at hf; subst hf; exact ⟨ep, eq', et⟩
    | 7, hf => simp [natDivModNames] at hf; subst hf; exact ⟨ep, eq', et⟩
    | n + 8, _ => omega
  · cases hm

variable {C : CoreI}

/-- **The type pins' interns are finds** (each pair's handles decode to the pin's name and type). -/
theorem typePinsInternH_hit (hL : CoreLaws C) {s : C.CS} (hwf : (C.store s).WF) :
    ∀ (tps : List (Handle × Handle)) {L : List (Name × Expr)}, tps.mapM (tpDec (C.store s)) = some L →
      typePinsInternHF2 C L s = .ok (tps, s)
  | [], L, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | (hn, ht) :: tps, L, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨p, hp, L', hL', rfl⟩ := h
    simp only [tpDec] at hp
    cases hdn : (C.store s).decodeN hn with
    | none => rw [hdn] at hp; cases hp
    | some n =>
      cases hde : (C.store s).decodeE ht with
      | none => rw [hdn, hde] at hp; cases hp
      | some T =>
        rw [hdn, hde] at hp
        simp only [opt2, Option.some.injEq] at hp
        subst hp
        simp only [typePinsInternHF2]
        rw [wm_bind_ok (nameH_hit hL hwf hdn), wm_bind_ok (exprH_hit hL hwf hde),
          wm_bind_ok (typePinsInternH_hit hL hwf tps hL')]
        rfl

/-- `pnVariantW` of the model when `pn_variant` (M6's `pnVariant`) answered. -/
theorem pnVariantW_ok {inl : Handle × Handle} {k : Nat} {pst pst₁ : Pins.PinSt} {s : C.CS}
    {r : Option Pins.PinSetH} {st₁ : Store}
    (h : Pins.pnVariantF2 inl.1 inl.2 k (C.store s) pst = .ok (r, st₁, pst₁)) :
    pnVariantWF2 C inl k pst s = .ok ((r, pst₁), C.withStore s st₁) := by
  simp only [pnVariantWF2, h]

/-- **A round's head** (`pn_variant(k)` answered the variant `q` at `st₁`, the pin state `pst₁`): the round's
`exprH` of the op's pin, `typePinsInternH` of its type pins and the interns of its proofs are finds of the op
block `f`'s handles (`pnVariant_spec`: `q` decodes to the pin list's element `k`; `decSet_op`); the rest is
`afterHits` of round `k` at the state `pn_variant` left. -/
theorem round_some (hL : CoreLaws C) (d : MD) {k : Nat} {pst pst₁ : Pins.PinSt} {pins : List NatOpPinSet}
    {s : C.CS} {q : Pins.PinSetH} {st₁ : Store} {f : Nat}
    (hwf : (C.store s).WF) (hin : InlineOK (C.store s) d.inl.1 d.inl.2) (hI : PinInv (C.store s) pst)
    (hP : pins = Pins.pinsOfBuf pst.buf) (hf : natDivModNames[f]? = some d.N)
    (hpv : Pins.pnVariantF2 d.inl.1 d.inl.2 k (C.store s) pst = .ok (some q, st₁, pst₁)) :
    loopM C d k pst (pins.drop k) s =
      afterHits C d (rdOf k pst₁ (pins.drop (k + 1)) q f) (prfOf q f) (C.withStore s st₁) := by
  obtain ⟨w₁, -, -, -, ps₀, hk, hdec⟩ := pnVariant_specF2 hwf hin hI hpv
  obtain ⟨dp, dq, dt⟩ := decSet_op hdec hf
  rw [← hP] at hk
  have w₁' : (C.store (C.withStore s st₁)).WF := by rw [hL.sw]; exact w₁
  unfold loopM
  rw [drop_of_getElem? hk]
  simp only [divModLoopHF2]
  rw [wm_bind_ok (pnVariantW_ok hpv)]
  simp only
  rw [wm_bind_ok (exprH_hit hL w₁' (by rw [hL.sw]; exact dp))]
  rw [wm_bind_ok (typePinsInternH_hit hL w₁' _ (by rw [hL.sw]; exact dt))]
  rw [wm_bind_ok (exprsH_hit hL w₁' (by rw [hL.sw]; exact dq))]
  rfl

end Round

/-! ## (4) The subst loop: the code's `subst_const_all` calls are the model's one walk -/

section Subst

variable {n r : Handle} {Nn : Name} {Rr : Expr}

/-- The code's chain of empty-memo walks over a list is the memo-free list walk (so `substConstAllListH`). -/
theorem scaList_eq_F : ∀ (es : List Handle) {st : Store}, st.WF → st.decodeN n = some Nn →
    st.decodeE r = some Rr → scaList n r es st = substAllFList n r es st
  | [], st, _, _, _ => rfl
  | e :: es, st, hwf, hn, hr => by
    simp only [scaList, substAllFList]
    have he : scaM n r st e = substAllF n r st e := scaM'_eq_F hwf hn hr e
    rw [he]
    cases hF : substAllF n r st e with
    | none => rfl
    | some p =>
      obtain ⟨e', st₁⟩ := p
      obtain ⟨w₁, x₁⟩ := (substAllF_grows hwf hn hr hF).wf_ext hwf
      simp only
      rw [scaList_eq_F es w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr)]
      cases substAllFList n r es st₁ with
      | none => rfl
      | some q => rfl

variable {C : CoreI}

end Subst

/-! ## (5) The guards in the code's order -/

section Guards

variable {C : CoreI}

/-- The round's end after the guards said `false`: the next round. -/
theorem contG_false (d : MD) (rd : RD) (sps : List Handle) :
    contG C d rd sps false = loopM C d (rd.k + 1) rd.pst rd.rest := rfl

/-- **`pin_term_guard(pin)` said `false`**: the next round, at the state the guard left. -/
theorem guards_term_false (d : MD) (rd : RD) (sps : List Handle) {s s₁ : C.CS}
    (h : termGuardH C d.V d.fl rd.pin s = .ok (false, s₁)) :
    afterSps C d rd sps s = loopM C d (rd.k + 1) rd.pst rd.rest s₁ := by
  unfold afterSps divModPinGuardHF2
  rw [bind_assoc, bind_assoc, wm_bind_ok h]
  rfl

/-- **`pin_term_guard(pin)` said `true`, `dm_tp_guard(A)` said `false`**: the next round. -/
theorem guards_tp_false (d : MD) (rd : RD) (sps : List Handle) {s s₁ s₂ : C.CS}
    (h₁ : termGuardH C d.V d.fl rd.pin s = .ok (true, s₁))
    (h₂ : typePinsGuardHF2 C d.V d.fl rd.tps s₁ = .ok (false, s₂)) :
    afterSps C d rd sps s = loopM C d (rd.k + 1) rd.pst rd.rest s₂ := by
  unfold afterSps divModPinGuardHF2
  rw [bind_assoc, bind_assoc, wm_bind_ok h₁]
  simp only [↓reduceIte]
  rw [wm_bind_ok h₂]
  rfl

/-- **Both said `true`**: the certificate guard loop from certificate 0 (DM's cut `cg` at `i = 0`). -/
theorem guards_tp_true (d : MD) (rd : RD) (sps : List Handle) {s s₁ s₂ : C.CS}
    (h₁ : termGuardH C d.V d.fl rd.pin s = .ok (true, s₁))
    (h₂ : typePinsGuardHF2 C d.V d.fl rd.tps s₁ = .ok (true, s₂)) :
    afterSps C d rd sps s = (certsGuardH C d.V d.fl ((d.stS.zip sps).drop 0) >>= contG C d rd sps) s₂ := by
  unfold afterSps divModPinGuardHF2
  rw [bind_assoc, bind_assoc, wm_bind_ok h₁]
  simp only [↓reduceIte]
  rw [wm_bind_ok h₂]
  rfl

/-- **`dm_cert_guard(SP[i], ST[i])` said `true`**: the loop at `i + 1`, at the state the guard left. -/
theorem cg_true {β : Type} {V : EnvV} {fl : Bool × Bool × Bool} {l : List ((List Handle × Handle) × Handle)} {i : Nat}
    {hy : List Handle} {e sp : Handle} {s s₁ : C.CS} (k : Bool → WM C.CS β) (hi : l[i]? = some ((hy, e), sp))
    (h : divModCertGuardH C V fl hy e sp s = .ok (true, s₁)) :
    (certsGuardH C V fl (l.drop i) >>= k) s = (certsGuardH C V fl (l.drop (i + 1)) >>= k) s₁ := by
  rw [drop_of_getElem? hi]
  simp only [certsGuardH, bind_assoc]
  rw [wm_bind_ok h]
  rfl

/-- **`dm_cert_guard(SP[i], ST[i])` said `false`**: the guards' answer is `false`. -/
theorem cg_false {β : Type} {V : EnvV} {fl : Bool × Bool × Bool} {l : List ((List Handle × Handle) × Handle)} {i : Nat}
    {hy : List Handle} {e sp : Handle} {s s₁ : C.CS} (k : Bool → WM C.CS β) (hi : l[i]? = some ((hy, e), sp))
    (h : divModCertGuardH C V fl hy e sp s = .ok (false, s₁)) :
    (certsGuardH C V fl (l.drop i) >>= k) s = k false s₁ := by
  rw [drop_of_getElem? hi]
  simp only [certsGuardH, bind_assoc]
  rw [wm_bind_ok h]
  rfl

/-- **Every certificate guarded** (`i` at the zip's length, `min ns np`): the guards' answer is `true`. -/
theorem cg_stop {β : Type} {V : EnvV} {fl : Bool × Bool × Bool} {l : List ((List Handle × Handle) × Handle)} {i : Nat}
    {s : C.CS} (k : Bool → WM C.CS β) (hi : l.length ≤ i) :
    (certsGuardH C V fl (l.drop i) >>= k) s = k true s := by
  rw [List.drop_eq_nil_of_le hi]
  rfl

/-- The zip's element `i`: the statement `i` and the proof `i`. -/
theorem zip_getElem? {α β : Type} {l₁ : List α} {l₂ : List β} {i : Nat} {a : α} {b : β}
    (h₁ : l₁[i]? = some a) (h₂ : l₂[i]? = some b) : (l₁.zip l₂)[i]? = some (a, b) := by
  rw [List.getElem?_zip_eq_some]; exact ⟨h₁, h₂⟩

end Guards

/-! ### The glue: the code's guard models are the model's guards -/

section GuardGlue

variable {T : Tables2} {C : CoreI} {env : Env}

/-- **`pin_term_guard`'s answer** (`termGuardM`, a `qC` callee: the state unchanged) is the model's `termGuardH`
at the cells' view with the model's flags (equal to the view's environment's literal flags). -/
theorem termGuardH_of (x : QX T) {s : C.CS} {fl : Bool × Bool × Bool} {e : Handle} {b : Bool} (hs : C.store s = x.st)
    (hwf : x.st.WF2) (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st)
    (hfl : fl = (natLitStored env, strLitKept env, byteLitStored env)) (hb : termGuardM x e = some b) :
    termGuardH C x.V fl e s = .ok (b, s) := by
  rw [termGuardH_glue_fl x C hs hwf henv hR hfl e, hb]

/-- `consts_resolve`'s answer (`crM`) is the model's `constsResolveH`. -/
theorem constsResolveH_of (x : QX T) {s : C.CS} {fl : Bool × Bool × Bool} {e : Handle} {b : Bool} (hs : C.store s = x.st)
    (hwf : x.st.WF2) (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st)
    (hfl : fl = (natLitStored env, strLitKept env, byteLitStored env)) (hb : crM x e = some b) :
    constsResolveH C x.V fl e s = .ok (b, s) := by
  rw [crM_glue_fl x C hs hwf henv hR hfl e, hb]

/-- **`crAllM` is the model's `allResolveH`** (in order; the state unchanged). -/
theorem allResolveH_of (x : QX T) {s : C.CS} {fl : Bool × Bool × Bool} (hs : C.store s = x.st)
    (hwf : x.st.WF2) (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st)
    (hfl : fl = (natLitStored env, strLitKept env, byteLitStored env)) :
    ∀ (l : List Handle) {b : Bool}, crAllM x l = some b → allResolveH C x.V fl l s = .ok (b, s)
  | [], b, hb => by
    simp only [crAllM, Option.some.injEq] at hb
    subst hb; rfl
  | h :: l, b, hb => by
    simp only [crAllM] at hb
    simp only [allResolveH]
    cases hc : crM x h with
    | none => rw [hc] at hb; cases hb
    | some c =>
      rw [hc] at hb
      rw [wm_bind_ok (constsResolveH_of x hs hwf henv hR hfl hc)]
      cases c with
      | false =>
        simp only [Option.some.injEq] at hb
        subst hb; rfl
      | true =>
        simp only [↓reduceIte]
        exact allResolveH_of x hs hwf henv hR hfl l hb

theorem divModCertGuardH_of (x : QX T) {s : C.CS} {fl : Bool × Bool × Bool} (a : DCArgs) {b : Bool}
    (hs : C.store s = x.st) (hwf : x.st.WF2) (henv : EnvOKV x.st x.V env)
    (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st) (hfl : fl = (natLitStored env, strLitKept env, byteLitStored env))
    (hb : dmCertGuardM x a = some b) :
    divModCertGuardH C x.V fl (dcHyps a) a.eq.toNat a.sp s = .ok (b, s) := by
  unfold dmCertGuardM at hb
  unfold divModCertGuardH
  cases ht : termGuardM x a.sp with
  | none => rw [ht] at hb; cases hb
  | some t =>
    rw [ht] at hb
    rw [wm_bind_ok (termGuardH_of x hs hwf henv hR hfl ht)]
    cases t with
    | false =>
      simp only [Option.some.injEq] at hb
      subst hb; rfl
    | true =>
      simp only [↓reduceIte]
      cases hc : crAllM x (dcHyps a) with
      | none => rw [hc] at hb; cases hb
      | some c =>
        rw [hc] at hb
        rw [wm_bind_ok (allResolveH_of x hs hwf henv hR hfl _ hc)]
        cases c with
        | false =>
          simp only [Option.some.injEq] at hb
          subst hb; rfl
        | true =>
          simp only [↓reduceIte]
          exact constsResolveH_of x hs hwf henv hR hfl hb

/-- **`tpGoM` is the model's `typePinsGuardH`** (in order; the state unchanged). -/
theorem typePinsGuardH_of (x : QX T) {s : C.CS} {fl : Bool × Bool × Bool} (hs : C.store s = x.st)
    (hwf : x.st.WF2) (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st)
    (hfl : fl = (natLitStored env, strLitKept env, byteLitStored env)) :
    ∀ (tps : List (Handle × Handle)) {b : Bool}, tpGoM x tps = some b → typePinsGuardHF2 C x.V fl tps s = .ok (b, s)
  | [], b, hb => by
    simp only [tpGoM, Option.some.injEq] at hb
    subst hb; rfl
  | (hn, ht) :: tps, b, hb => by
    simp only [tpGoM] at hb
    simp only [typePinsGuardHF2, bind_assoc]
    rw [wm_bind_ok findHd_ok, hs]
    cases hf : x.V.findV x.st hn with
    | none =>
      rw [hf] at hb
      simp only [Option.some.injEq] at hb
      subst hb
      rfl
    | some ci =>
      rw [hf] at hb
      simp only [Option.isSome_some, ↓reduceIte, typePinStoredHF2, bind_assoc]
      rw [wm_bind_ok findHd_ok, hs, hf]
      simp only [pure_bind]
      rw [wm_bind_ok (rfl : noFvarH C ci.cv.type s = .ok (!(C.store s).hasFV ci.cv.type, s)), hs]
      by_cases h1 : x.st.hasFV ci.cv.type = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hb
        simp only [Bool.not_eq_true] at h1
        simp only [h1, Bool.not_false, ↓reduceIte]
        by_cases h2 : x.st.lbr ht = satLbr
        · simp only [h2, ↓reduceIte] at hb; cases hb
        · simp only [h2, ↓reduceIte] at hb
          rw [bind_assoc, wm_bind_ok (closed0H_val C (by rw [hs]; exact h2)), hs]
          by_cases h3 : x.st.lbr ht = 0
          · simp only [h3, ↓reduceIte] at hb
            simp only [h3, BEq.rfl, ↓reduceIte]
            rw [bind_assoc, wm_bind_ok (rfl : noFvarH C ht s = .ok (!(C.store s).hasFV ht, s)), hs]
            by_cases h4 : x.st.hasFV ht = true
            · simp only [h4, ↓reduceIte, Option.some.injEq] at hb
              subst hb
              simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rfl
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hb
              simp only [Bool.not_eq_true] at h4
              simp only [h4, Bool.not_false, ↓reduceIte]
              cases hc : crM x ht with
              | none => rw [hc] at hb; cases hb
              | some c =>
                rw [hc] at hb
                rw [wm_bind_ok (constsResolveH_of x hs hwf henv hR hfl hc)]
                cases c with
                | false =>
                  simp only [Option.some.injEq] at hb
                  subst hb; rfl
                | true =>
                  simp only [↓reduceIte]
                  exact typePinsGuardH_of x hs hwf henv hR hfl tps hb
          · simp only [h3, ↓reduceIte, Option.some.injEq] at hb
            subst hb
            have : (x.st.lbr ht == 0) = false := beq_eq_false_iff_ne.mpr h3
            simp only [this, Bool.false_eq_true, ↓reduceIte]
            rfl

theorem dmTpGuardM_go {x : QX T} {a : DTArgs} {b : Bool} (h : dmTpGuardM x a = some b) :
    tpGoM x (dtPins a) = some b := by
  unfold dmTpGuardM at h
  split at h
  · cases h
  · exact h

/-- **The model's flags at a later state** (`flOf A x` is the entry's `litFlagsH`): the view decodes to the same
environment at a grown store, so the flags are that environment's literal flags. -/
theorem flags_eq {st₀ st : Store} {V : EnvV} {env₀ env : Env} (hwf : st₀.WF) (h₀ : EnvOKV st₀ V env₀)
    (h : EnvOKV st V env) (hx : Store.Ext st₀ st) :
    (natLitH st₀ V V.wk, ConLecheX86.Model.litFlagsH st₀ V V.wk) =
      (natLitStored env, strLitKept env, byteLitStored env) := by
  have e : env₀ = env := by
    have := ConLecheX86.Link.EnvV.decode_ext hx h₀.decode
    rw [h.decode] at this
    exact (Option.some.inj this).symm
  subst e
  rw [natLitH_eq hwf h₀.wk h₀, ConLecheX86.Link.litFlagsH_eq hwf h₀.wk h₀]

end GuardGlue

/-! ## One certificate's check, and the `amC` forms -/

/-- **One certificate's check** (one step of `checkDivModCertsH`; `dm_cert_check`'s model `dmCertCheckM` is this,
lifted, at the call's view and flags: `dmCertCheckM_eq`). -/
def certStep (C : CoreI) (V : EnvV) (fl : Bool × Bool × Bool) (hyps' : List Handle) (eqE' sp : Handle) : WM C.CS Bool := do
  if ← divModCertGuardH C V fl hyps' eqE' sp then
    let ap ← certAppliedHF2 C sp hyps'
    let tp ← C.infer V 4 ap
    C.defeq V 4 tp eqE'
  else pure false

/-! ## (6) The attempt -/

section Attempt

variable {C : CoreI}

/-- The round's end after the attempt said `false`: the next round. -/
theorem contA_false (d : MD) (rd : RD) : contA C d rd false = loopM C d (rd.k + 1) rd.pst rd.rest := rfl

/-- **`dm_tp_check(A)` said `false`**: the next round. -/
theorem att_tp_false (d : MD) (rd : RD) (sps : List Handle) {s s₁ : C.CS}
    (h : checkTypePinsHF2 C d.V rd.tps s = .ok (false, s₁)) :
    contG C d rd sps true s = loopM C d (rd.k + 1) rd.pst rd.rest s₁ := by
  simp only [contG, ↓reduceIte, checkDivModPinAtHF2, bind_assoc]
  rw [wm_bind_ok h]
  rfl

/-- **`dm_tp_check(A)` said `true`, `defeq(value', pin, 0)` said `false`**: the next round. -/
theorem att_df_false (d : MD) (rd : RD) (sps : List Handle) {s s₁ s₂ : C.CS}
    (h₁ : checkTypePinsHF2 C d.V rd.tps s = .ok (true, s₁)) (h₂ : C.defeq d.V 0 d.val rd.pin s₁ = .ok (false, s₂)) :
    contG C d rd sps true s = loopM C d (rd.k + 1) rd.pst rd.rest s₂ := by
  simp only [contG, ↓reduceIte, checkDivModPinAtHF2, bind_assoc]
  rw [wm_bind_ok h₁]
  simp only [↓reduceIte, bind_assoc]
  rw [wm_bind_ok h₂]
  rfl

/-- **Both said `true`**: the certificate check loop from certificate 0 (DM's cut `cc` at `i = 0`). -/
theorem att_df_true (d : MD) (rd : RD) (sps : List Handle) {s s₁ s₂ : C.CS}
    (h₁ : checkTypePinsHF2 C d.V rd.tps s = .ok (true, s₁)) (h₂ : C.defeq d.V 0 d.val rd.pin s₁ = .ok (true, s₂)) :
    contG C d rd sps true s = (checkDivModCertsHF2 C d.V d.fl (d.stS.drop 0) (sps.drop 0) >>= contA C d rd) s₂ := by
  simp only [contG, ↓reduceIte, checkDivModPinAtHF2, bind_assoc]
  rw [wm_bind_ok h₁]
  simp only [↓reduceIte, bind_assoc]
  rw [wm_bind_ok h₂]
  rfl

/-- One step of `checkDivModCertsH` is `certStep` (`dm_cert_check`'s model), then the rest on `true`. -/
theorem certs_cons (V : EnvV) (fl : Bool × Bool × Bool) (hy : List Handle) (e sp : Handle)
    (sr : List (List Handle × Handle)) (pr : List Handle) :
    checkDivModCertsHF2 C V fl ((hy, e) :: sr) (sp :: pr) =
      (certStep C V fl hy e sp >>= fun b => if b then checkDivModCertsHF2 C V fl sr pr else pure false) := by
  simp only [checkDivModCertsHF2, certStep, bind_assoc]
  congr 1
  funext g
  cases g <;> simp [bind_assoc]

/-- **`dm_cert_check(SP[i], ST[i])` said `true`**: the loop at `i + 1`. -/
theorem cc_true {β : Type} {V : EnvV} {fl : Bool × Bool × Bool} {stS : List (List Handle × Handle)}
    {sps : List Handle} {i : Nat} {hy : List Handle} {e sp : Handle} {s s₁ : C.CS} (k : Bool → WM C.CS β)
    (hs : stS[i]? = some (hy, e)) (hp : sps[i]? = some sp) (h : certStep C V fl hy e sp s = .ok (true, s₁)) :
    (checkDivModCertsHF2 C V fl (stS.drop i) (sps.drop i) >>= k) s =
      (checkDivModCertsHF2 C V fl (stS.drop (i + 1)) (sps.drop (i + 1)) >>= k) s₁ := by
  rw [drop_of_getElem? hs, drop_of_getElem? hp, certs_cons, bind_assoc, wm_bind_ok h]
  rfl

/-- **`dm_cert_check(SP[i], ST[i])` said `false`**: the check's answer is `false`. -/
theorem cc_false {β : Type} {V : EnvV} {fl : Bool × Bool × Bool} {stS : List (List Handle × Handle)}
    {sps : List Handle} {i : Nat} {hy : List Handle} {e sp : Handle} {s s₁ : C.CS} (k : Bool → WM C.CS β)
    (hs : stS[i]? = some (hy, e)) (hp : sps[i]? = some sp) (h : certStep C V fl hy e sp s = .ok (false, s₁)) :
    (checkDivModCertsHF2 C V fl (stS.drop i) (sps.drop i) >>= k) s = k false s₁ := by
  rw [drop_of_getElem? hs, drop_of_getElem? hp, certs_cons, bind_assoc, wm_bind_ok h]
  rfl

end Attempt

section Lift

open ConLecheX86.Model.Arms

/-- **An `amC` callee's `liftC`**: the core call answered on the state's core, the state's other fields kept. -/
theorem liftC_ok {C : CoreI} {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α}
    (h : liftC C m σ = .ok (a, σ')) : m σ.core = .ok (a, σ'.core) ∧ σ' = { σ with core := σ'.core } := by
  unfold liftC at h
  split at h
  · next a' c' hm =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hm, rfl⟩
  · cases h

theorem pinC_of {C : CoreI} {m : WM C.CS Pins.PinSt} {σ : DS C} {p : Pins.PinSt} {c' : C.CS}
    (h : m σ.core = .ok (p, c')) : pinC C m σ = .ok ((), { σ with core := c', pst := p }) := by
  simp only [pinC, h]

end Lift

section Arms

open ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms

variable [X86WP.XHost] (A : ArmsIR)

/-- **`dm_cert_check`'s model is `certStep`, lifted** (at the call's view and flags). -/
theorem dmCertCheckM_eq (x : AArgsR A DCArgs) :
    dmCertCheckMR A x = liftC A.C (certStep A.C (fvxR A x) (flOfR A x) (dcHyps x.a) x.a.eq.toNat x.a.sp) x.σ := rfl

/-- **The flags of a later callee's ghost are the loop's flags** (`flOf A x` at the entry; `x'` a later call's ghost
at the same view, its store grown from the entry's). -/
theorem flOf_eq {α β : Type} (x : AArgsR A α) (x' : AArgsR A β) {env₀ env : Env} (hV : fvxR A x' = fvxR A x)
    (hwf₀ : (stOR A x.σ).WF) (hwf : (stOR A x'.σ).WF) (h₀ : EnvOKV (stOR A x.σ) (fvxR A x) env₀)
    (h : EnvOKV (stOR A x'.σ) (fvxR A x) env) (hx : Store.Ext (stOR A x.σ) (stOR A x'.σ)) :
    flOfR A x' = flOfR A x := by
  unfold flOfR
  rw [hV, flags_eq hwf h h (Store.Ext.refl _), flags_eq hwf₀ h₀ h hx]

theorem whole_entry (hL : CoreLaws A.C) {T : Tables2} (hG : GuardSpec A.C T) (x : AArgsR A RecK) (q : QX T)
    (a : NOGArgs) {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name} {he hT hF hB : Handle}
    (hcv : a.cv = cv) (hv : a.v = v) (hhh : a.hh = hh)
    (hst : q.st = stOR A x.σ) (hV : q.V = fvxR A x) (hR : QRep q) (hwf : q.st.WF2)
    (hn1 : ∃ ent, q.st.nodes[a.cv.name]? = some ent) (hn2 : ∃ ent, q.st.nodes[a.cv.type]? = some ent)
    (hN : q.st.decodeN a.cv.name = some N) (hNm : N ∈ natDivModNames) (hg : natOpGuardM q a = some true)
    (dE : q.st.decodeN he = some eqName) (hfE : (q.V.findV q.st he).isSome = true)
    (dT : q.st.decodeN hT = some boolTrueName) (hsT : natShapeM q hT 0 hB 0 = true)
    (dF : q.st.decodeN hF = some boolFalseName) (hsF : natShapeM q hF 0 hB 0 = true)
    (dB : q.st.decodeE hB = some (.const boolName [])) :
    DivModPin.Whole A x cv v hh =
      (NatPins.stmtsSubstH.goF2 A.C cv.name v ((divModCertStmts N).drop 0) >>= fun tl =>
        NatPins.divModLoopHF2 A.C (fvxR A x) (flOfR A x) N cv.name v ([] ++ tl) x.σ.inl 0 x.σ.pst x.σ.pins)
        x.σ.core := by
  subst hcv hv hhh
  have e := checkDivModPinH_entry hL hG q a x.σ.pins x.σ.pst x.σ.inl (s := x.σ.core) hst.symm hR hwf hn1 hn2 hN
    hNm hg dE hfE dT hsT dF hsF dB
  rw [hst, hV] at e
  simp only [List.drop_zero, List.nil_append]
  exact e

/-- DM's cut `stmt`'s model form at statement `s`, the core `c₀`, the statements done `done`. -/
abbrev StmtW (x : AArgsR A RecK) (cv : CValH) (v : Handle) (N : Name) (s : Nat)
    (done : List (List Handle × Handle)) (c₀ : A.C.CS) : Except Exit (Pins.PinSt × A.C.CS) :=
  (NatPins.stmtsSubstH.goF2 A.C cv.name v ((divModCertStmts N).drop s) >>= fun tl =>
    NatPins.divModLoopHF2 A.C (fvxR A x) (flOfR A x) N cv.name v (done ++ tl) x.σ.inl 0 x.σ.pst x.σ.pins) c₀

/-- **Cut `stmt` `s` to `s + 1`, a statement of one hypothesis** (the CERT area's statement `s`: `nh = 1`, the
slots `h₁` and `he` decoding to its hypothesis and equation; `subst_const0` answered `h₁'` at `st₁`, then `e'` at
`st₂`). -/
theorem stmt_step1 (hL : CoreLaws A.C) (x : AArgsR A RecK) {cv : CValH} {v : Handle} {N : Name} {s : Nat}
    {done : List (List Handle × Handle)} {c₀ : A.C.CS} {h₁ he h₁' e' : Handle} {H₁ E : Expr} {Rv : Expr}
    {st₁ st₂ : Store} (hS : (divModCertStmts N)[s]? = some ([H₁], E))
    (hwf : (A.C.store c₀).WF) (dc : (A.C.store c₀).decodeN cv.name = some N)
    (dv : (A.C.store c₀).decodeE v = some Rv)
    (d₁ : (A.C.store c₀).decodeE h₁ = some H₁) (dE : (A.C.store c₀).decodeE he = some E)
    (r₁ : substConst0HF2 cv.name v (A.C.store c₀) h₁ = some (h₁', st₁))
    (r₂ : substConst0HF2 cv.name v st₁ he = some (e', st₂)) :
    StmtW A x cv v N s done c₀ =
      StmtW A x cv v N (s + 1) (done ++ [([h₁'], e')]) (A.C.withStore (A.C.withStore c₀ st₁) st₂) := by
  unfold StmtW
  rw [drop_of_getElem? hS, go_step1 hL _ _ hwf dc dv d₁ dE r₁ r₂]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **Cut `stmt` `s` to `s + 1`, a statement of two hypotheses** (`nh = 2`: `subst_const0` of hyp 1, hyp 2, eq). -/
theorem stmt_step2 (hL : CoreLaws A.C) (x : AArgsR A RecK) {cv : CValH} {v : Handle} {N : Name} {s : Nat}
    {done : List (List Handle × Handle)} {c₀ : A.C.CS} {h₁ h₂ he h₁' h₂' e' : Handle} {H₁ H₂ E : Expr}
    {Rv : Expr} {st₁ st₂ st₃ : Store} (hS : (divModCertStmts N)[s]? = some ([H₁, H₂], E))
    (hwf : (A.C.store c₀).WF) (dc : (A.C.store c₀).decodeN cv.name = some N)
    (dv : (A.C.store c₀).decodeE v = some Rv)
    (d₁ : (A.C.store c₀).decodeE h₁ = some H₁) (d₂ : (A.C.store c₀).decodeE h₂ = some H₂)
    (dE : (A.C.store c₀).decodeE he = some E)
    (r₁ : substConst0HF2 cv.name v (A.C.store c₀) h₁ = some (h₁', st₁))
    (r₂ : substConst0HF2 cv.name v st₁ h₂ = some (h₂', st₂))
    (r₃ : substConst0HF2 cv.name v st₂ he = some (e', st₃)) :
    StmtW A x cv v N s done c₀ =
      StmtW A x cv v N (s + 1) (done ++ [([h₁', h₂'], e')])
        (A.C.withStore (A.C.withStore (A.C.withStore c₀ st₁) st₂) st₃) := by
  unfold StmtW
  rw [drop_of_getElem? hS, go_step2 hL _ _ hwf dc dv d₁ d₂ dE r₁ r₂ r₃]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **Cut `stmt` at the statement count to cut `variant` 0** (every statement done: the variant loop on `done`
from round 0, the entry's pin state and pin list). -/
theorem stmt_end (x : AArgsR A RecK) {cv : CValH} {v : Handle} {N : Name} {s : Nat}
    {done : List (List Handle × Handle)} {c₀ : A.C.CS} (hs : (divModCertStmts N).length ≤ s) :
    StmtW A x cv v N s done c₀ = loopM A.C (DivModPin.mdOf A x cv v N done) 0 x.σ.pst (x.σ.pins.drop 0) c₀ := by
  unfold StmtW
  rw [List.drop_eq_nil_of_le hs, go_nil]
  simp only [List.append_nil, List.drop_zero]
  rfl

end Arms

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel
