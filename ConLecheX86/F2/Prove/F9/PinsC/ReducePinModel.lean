import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.F2.Prove.F9.PinsC.CrGlue
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins ConLecheX86.Link ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Env (ckOf)
open ConLecheX86.Prove.Store (Tables2)

namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin

/-! ## The slots the code reads (R0, byte offset from `S` = 8192 + 4 · slot) -/

/-- The reduce operation's pin record: `BI_PIN_REDUCE_NAT` (13824) / `BI_PIN_REDUCE_BOOL` (13952). -/
def pOp (b : Bool) : Nat := if b then 1408 else 1440
/-- The element inductive's name: `BI_N_NAT` (8204) / `BI_N_BOOL` (8360). -/
def sEl (b : Bool) : Nat := if b then 3 else 42
/-- The element inductive's pin record: `BI_PIN_NAT` (9088) / `BI_PIN_BOOL` (13696). -/
def pEl (b : Bool) : Nat := if b then 224 else 1376
/-- The pinned value: `BI_VAL_REDUCE_NAT` (8544) / `BI_VAL_REDUCE_BOOL` (8548). -/
def sVal (b : Bool) : Nat := if b then 88 else 89
/-- The certificate's variable: `BI_CERTVAR_NAT` (8560) / `BI_CERTVAR_BOOL` (8564). -/
def sCv (b : Bool) : Nat := if b then 92 else 93

/-- The reduce operation of the case. -/
def opName (b : Bool) : Name := if b then reduceNatName else reduceBoolName

/-- The element inductive's pinned common data of the case (`reduceElemOk`'s pins). -/
def elCv (b : Bool) : ConstantVal := if b then natA.toConstantVal else boolCvA

/-- The name of the element inductive of the case. -/
def elName (b : Bool) : Name := if b then natName else boolName

/-! ## The hypotheses -/

def RecDec (st : Store) (hs : List (BitVec 32)) (p : Nat) (cv : ConstantVal) : Prop :=
  st.decodeN (hslot hs (p + 1)) = some cv.name ∧ st.decodeE (hslot hs (p + 2)) = some cv.type ∧
    hslot hs (p + 3) = 0

/-! ## The slots by case -/

theorem opName_nat (b : Bool) : (opName b = reduceNatName) ↔ b = true := by
  cases b <;> simp [opName] <;> decide

theorem reduceOpCvA_op (b : Bool) : reduceOpCvA (opName b) = if b then reduceNatCvA else reduceBoolCvA := by
  cases b
  · have : (reduceBoolName = reduceNatName) = False := by
      simp only [eq_iff_iff, iff_false]; decide
    simp [opName, reduceOpCvA, this]
  · simp [opName, reduceOpCvA]

theorem slots_op {st : Store} {hs : List (BitVec 32)} (hp : PinsOK st hs) (b : Bool) :
    RecDec st hs (pOp b) (reduceOpCvA (opName b)) := by
  cases b
  · exact dec_BI_PIN_REDUCE_BOOL hp
  · exact dec_BI_PIN_REDUCE_NAT hp

theorem slots_el {st : Store} {hs : List (BitVec 32)} (hp : PinsOK st hs) (b : Bool) :
    RecDec st hs (pEl b) (elCv b) ∧ st.decodeN (hslot hs (sEl b)) = some (elName b) := by
  cases b
  · exact ⟨dec_BI_PIN_BOOL hp, dec_BI_N_BOOL hp⟩
  · exact ⟨dec_BI_PIN_NAT hp, dec_BI_N_NAT hp⟩

theorem slots_val {st : Store} {hs : List (BitVec 32)} (hp : PinsOK st hs) (b : Bool) :
    st.decodeE (hslot hs (sVal b)) = some (reduceDeclPin (opName b)) := by
  cases b
  · exact dec_BI_VAL_REDUCE_BOOL hp
  · exact dec_BI_VAL_REDUCE_NAT hp

theorem slots_cv {st : Store} {hs : List (BitVec 32)} (hp : PinsOK st hs) (b : Bool) :
    st.decodeE (hslot hs (sCv b)) = some (reduceCertVar (opName b)) := by
  cases b
  · exact dec_BI_CERTVAR_BOOL hp
  · exact dec_BI_CERTVAR_NAT hp

theorem elCv_lps (b : Bool) : (elCv b).levelParams = [] := by cases b <;> rfl
theorem opCv_lps (b : Bool) : (reduceOpCvA (opName b)).levelParams = [] := by
  rw [reduceOpCvA_op]; cases b <;> rfl
theorem opCv_name (b : Bool) : (reduceOpCvA (opName b)).name = opName b := by
  rw [reduceOpCvA_op]; cases b <;> rfl

/-! ## The monad's steps -/

section Steps

def ExprHitF2 : Prop :=
  ∀ {st : Store}, st.WF2 → ∀ {T : Expr} {h : Handle}, st.decodeE h = some T →
    NatPins.internExprTF2 T st = some (h, st)

variable {C : CoreI}

theorem nameOf_ok {s : C.CS} {c : Handle} {N : Name} (h : (C.store s).decodeN c = some N) :
    nameOf C c s = .ok (N, s) := by
  simp only [nameOf, h]

theorem namesOf_nil {s : C.CS} : namesOf C [] s = .ok ([], s) := by
  simp only [namesOf]; rfl

theorem getSt_ok {s : C.CS} : getSt C s = .ok (C.store s, s) := rfl

theorem exprH_hit (hL : CoreLaws C) (hexpr : ExprHitF2) {s : C.CS} {T : Expr} {h : Handle}
    (hw : (C.store s).WF2) (hd : (C.store s).decodeE h = some T) : exprHF2 C T s = .ok (h, s) := by
  simp only [exprHF2, CoreI.liftStore, hexpr hw hd, hL.ws]

theorem nameH_hit (hL : CoreLaws C) (hname : NameHitF2) {s : C.CS} {N : Name} {h : Handle}
    (hw : (C.store s).WF2) (hd : (C.store s).decodeN h = some N) : nameHF2 C N s = .ok (h, s) := by
  simp only [nameHF2, CoreI.liftStore, hname hw N hd, hL.ws]

/-- `findN` of a name a handle already decodes to: the lookup by that handle, the state itself. -/
theorem findN_self (hL : CoreLaws C) (hname : NameHitF2) {s : C.CS} {V : EnvV} {N : Name} {h : Handle}
    (hw : (C.store s).WF2) (hd : (C.store s).decodeN h = some N) :
    findNF2 C V N s = .ok (V.findV (C.store s) h, s) := by
  simp only [NatPins.findNF2]
  rw [wm_bind_ok (nameH_hit hL hname hw hd), wm_bind_ok getSt_ok]; rfl

theorem isExpr_hit (hL : CoreLaws C) (hexpr : ExprHitF2) {s : C.CS} {T : Expr} {h h' : Handle} (hw : (C.store s).WF2)
    (hd : (C.store s).decodeE h = some T) : isExprF2 C h' T s = .ok (h' == h, s) := by
  simp only [isExprF2]
  rw [wm_bind_ok (exprH_hit hL hexpr hw hd)]; rfl

/-- `allFoundH` over well-known names: the lookups by the well-known handles, the state itself (CrGlue's
`allFoundH_wk` with the state, not only the store, kept). -/
theorem allFoundH_self (hL : CoreLaws C) (hname : NameHitF2) {V : EnvV} : ∀ (ks : List WkN) {s : C.CS}, (C.store s).WF2 →
    WkOK (C.store s) V.wk →
    NatPins.allFoundHF2 C V (ks.map WkN.name) s = .ok (ks.all (fun k => (V.findV (C.store s) (V.wk.get k)).isSome), s)
  | [], s, _, _ => rfl
  | k :: ks, s, hwf, hwk => by
    simp only [List.map_cons, NatPins.allFoundHF2, List.all_cons]
    rw [wm_bind_ok (findN_self hL hname (V := V) hwf (hwk k))]
    cases hb : (V.findV (C.store s) (V.wk.get k)).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rfl
    · simp only [↓reduceIte, Bool.true_and]
      exact allFoundH_self hL hname ks hwf hwk

/-- **`litFlagsH` is the triple of the view's literal flags, the state itself** (CrGlue's `litFlagsH_eq` with the
state kept). -/
theorem litFlagsH_self (hL : CoreLaws C) (hname : NameHitF2) {V : EnvV} {s : C.CS} (hwf : (C.store s).WF2)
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
  rw [l1, l2, l3, wm_bind_ok (allFoundH_self hL hname _ hwf hwk),
    wm_bind_ok (allFoundH_self hL hname _ hwf hwk), wm_bind_ok (allFoundH_self hL hname _ hwf hwk),
    wm_pure_eq]
  simp only [natLitH, ConLecheX86.Model.litFlagsH, strLitH, byteLitH, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_assoc]

/-- `pinMatchesM` on a record whose count slot is 0: the name, the type, and no level parameters. -/
theorem pinMatchesM_true {hs : List (BitVec 32)} {p n t : Nat} {lps : List Nat} (h0 : hslot hs (p + 3) = 0)
    (h : pinMatchesM hs p n t lps = true) : n = hslot hs (p + 1) ∧ t = hslot hs (p + 2) ∧ lps = [] := by
  simp only [pinMatchesM, decide_eq_true_eq, h0, hslots, List.range_zero, List.map_nil] at h
  exact h

/-- **`matchesPinH` on a record the code's `pin_matches` accepted.** -/
theorem matchesPinH_of (hL : CoreLaws C) (hexpr : ExprHitF2) {s : C.CS} {hs : List (BitVec 32)} {p : Nat}
    {cv : CValH} {pin : ConstantVal} (hw : (C.store s).WF2) (hr : RecDec (C.store s) hs p pin)
    (hl : pin.levelParams = []) (h : pinMatchesM hs p cv.name cv.type cv.lps = true) :
    matchesPinHF2 C cv pin s = .ok (true, s) := by
  obtain ⟨hn, ht, hc⟩ := hr
  obtain ⟨e1, e2, e3⟩ := pinMatchesM_true hc h
  simp only [NatPins.matchesPinHF2]
  rw [wm_bind_ok (nameOf_ok (e1 ▸ hn))]
  simp only [↓reduceIte]
  rw [e3, wm_bind_ok namesOf_nil, hl]
  simp only [↓reduceIte]
  rw [isExpr_hit hL hexpr hw ht, e2]
  simp

end Steps

/-! ## The composition -/

theorem findV_pushOvl (st : Store) (V : EnvV) (ci : CInfoH) : (V.pushOvl ci).findV st ci.cv.name = some ci := by
  simp [EnvV.findV, EnvV.pushOvl]

theorem checkReducePinH_of {C : CoreI} (hL : CoreLaws C) (hname : NameHitF2) (hexpr : ExprHitF2)
    {T : Tables2} (x : QX T) {cv : CValH} {v : Handle} {b : Bool} {cN : CInfoH}
    {s0 s1 s3 : C.CS} {hs1 : List (BitVec 32)} {vx : Handle} {st2 : Store}
    (hst : C.store s0 = x.st) (hw : x.st.WF2) (hp : PinsOK x.st x.hs) (hokv : EnvOKV x.st x.V x.env)
    (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK x.env x.st)
    (h1 : pinMatchesM x.hs (pOp b) cv.name cv.type cv.lps = true)
    (h2f : x.V.findV x.st (hslot x.hs (sEl b)) = some cN) (h2k : ckOf cN = 4)
    (h2 : pinMatchesM x.hs (pEl b) cN.cv.name cN.cv.type cN.cv.lps = true)
    (h3 : termGuardM x (hslot x.hs (sVal b)) = some true)
    (h4 : C.defeq x.V 0 v (hslot x.hs (sVal b)) s0 = .ok (true, s1))
    (hw1 : (C.store s1).WF2) (hp1 : PinsOK (C.store s1) hs1)
    (h5 : (C.store s1).mkApp2 v (hslot hs1 (sCv b)) = some (vx, st2))
    (h6 : C.defeq x.V 1 vx (hslot hs1 (sCv b)) (C.withStore s1 st2) = .ok (true, s3)) :
    checkReducePinHF2 C x.V (.axiomInfo cv) cv.name v s0 = .ok ((), s3) := by
  have htg := termGuardH_glue x C hst hw hokv hR (hslot x.hs (sVal b))
  simp only [h3, litN, litS] at htg
  have hwk := hokv.wk
  rw [← hst] at hw hp hwk h2f
  have hop := slots_op hp b
  have hdn : (C.store s0).decodeN cv.name = some (opName b) := by
    obtain ⟨e1, -, -⟩ := pinMatchesM_true hop.2.2 h1
    rw [e1, ← opCv_name b]; exact hop.1
  have hstored : reduceStoredOkHF2 C (x.V.pushOvl (.axiomInfo cv)) (opName b) cv.name s0 = .ok (true, s0) := by
    simp only [NatPins.reduceStoredOkHF2, NatPins.findHd]
    rw [wm_bind_ok (wm_bind_ok getSt_ok)]
    have hf := findV_pushOvl (C.store s0) x.V (.axiomInfo cv)
    simp only [CInfoH.cv] at hf
    simp only [hf]
    exact matchesPinH_of hL hexpr hw hop (opCv_lps b) h1
  obtain ⟨hel, hen⟩ := slots_el hp b
  obtain ⟨cvN, capsF2, rfl⟩ := (ConLecheX86.Prove.Env.ckOf_eq_ind).mp h2k
  have helem : reduceElemOkHF2 C x.V (opName b) s0 = .ok (true, s0) := by
    have hm := matchesPinH_of hL hexpr hw hel (elCv_lps b) h2
    simp only [NatPins.reduceElemOkHF2]
    cases b
    · have hne : ¬ (opName false = reduceNatName) := by rw [opName_nat]; simp
      simp only [hne, ↓reduceIte]
      rw [wm_bind_ok (findN_self hL hname hw (N := boolName) hen), h2f]
      exact hm
    · simp only [show opName true = reduceNatName from rfl, ↓reduceIte]
      rw [wm_bind_ok (findN_self hL hname hw (N := natName) hen), h2f]
      exact hm
  have hfl := litFlagsH_self hL hname (V := x.V) hw hwk
  rw [hst] at hfl
  have hpin := exprH_hit hL hexpr hw (slots_val hp b)
  have hx := exprH_hit hL hexpr hw1 (slots_cv hp1 b)
  have happ : C.liftStore (fun st => st.mkApp2 v (hslot hs1 (sCv b))) s1 = .ok (vx, C.withStore s1 st2) := by
    simp only [CoreI.liftStore, h5]
  simp only [NatPins.checkReducePinHF2]
  rw [wm_bind_ok (nameOf_ok hdn), wm_bind_ok hstored]
  simp only [↓reduceIte]
  rw [wm_bind_ok helem]
  simp only [↓reduceIte]
  rw [wm_bind_ok hfl, wm_bind_ok hpin, wm_bind_ok htg]
  simp only [↓reduceIte]
  rw [wm_bind_ok h4]
  simp only [↓reduceIte]
  rw [wm_bind_ok hx, wm_bind_ok happ, wm_bind_ok h6]
  simp only [↓reduceIte]
  rfl

end ConLecheX86.F2.Prove.F9.PinsC.ReducePin
