import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinBase
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinModel
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGuards
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinStmtEx
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinVarLib
import ConLecheX86.Prove.Store.AccGrow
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.NatPins
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
open ConLecheX86.Model.Builtin (certBase)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel (stmt_end stmt_step1 stmt_step2 StmtW)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

/-! ## Word lists and reads -/

/-- A word list cut at word `j` (the second part's address `B`). -/
theorem dg_words_cut (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j ≤ ws.length) (B : BitVec 64)
    (hB : B = a + BitVec.ofNat 64 (8 * j)) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take j) ∗ (B ↦₆₄* ws.drop j) := by
  conv => lhs; rw [← List.take_append_drop j ws]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left hj, hB]

/-- The three loads before a call of `subst_const0`, with their
accesses, stated before the steps that make them. -/
theorem dg_reads [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F1 F2 : SepProp}
    {B rp : BitVec 64} {ws : List (BitVec 64)} {y : BitVec 32} (c : Nat) (h1 : P ⊢ (B ↦₆₄* ws) ∗ F1) (hl : 3 ≤ ws.length)
    (hB : RdOK B 24) (h2 : P ⊢ ((rp + BitVec.ofNat 64 c) ↦₃₂ y) ∗ F2) (hr : RdOK (rp + BitVec.ofNat 64 c) 4)
    (k : MemRd (Satisfies P) (B + 8#64) .W32 (BitVec.setWidth 32 (ws.getD 1 0#64)) →
      MemRd (Satisfies P) (B + 20#64) .W32 (BitVec.setWidth 32 (ws.getD 2 0#64 >>> 32)) →
      MemRd (Satisfies P) (rp + BitVec.ofNat 64 c) .W32 y → RdOK (B + 8#64) 4 → RdOK (B + 20#64) 4 →
      RdOK (rp + BitVec.ofNat 64 c) 4 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  k (X86WP.Heap.MemRd.of_words64_in_low (off := 8) (w := .W32) h1 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl (by lia))
    (ConLecheX86.Prove.Store.MemRd.of_words64_in_at (off := 20) (w := .W32) h1 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide) (by decide) (by lia))
    (MemRd.of_pts32 h2) (RdOK.within hB (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (RdOK.within hB (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) hr

theorem dg_rd_name (dw : List (BitVec 64)) (j n : Nat) (h : (dw.getD (j + 1) 0#64).toNat % 2 ^ 32 = n) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 ((dw.drop j).getD 1 0#64))).toNat = n := by
  simp only [BitVec.toNat_setWidth, List.getD_eq_getElem?_getD, List.getElem?_drop] at h ⊢
  rw [← h]; lia

theorem dg_rd_val (dw : List (BitVec 64)) (j v : Nat) (h : (dw.getD (j + 2) 0#64).toNat / 2 ^ 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 ((dw.drop j).getD 2 0#64 >>> 32))).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, List.getD_eq_getElem?_getD,
    List.getElem?_drop] at h ⊢
  have := ((dw[j + 2]?).getD 0#64).isLt
  rw [← h]; lia

/-- A decoding expression handle is a node of the store, an expression node. -/
theorem dg_dec_nodes {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) :
    (∃ ent, st.nodes[h]? = some ent) ∧ ∃ w, st.node? h = some (.e w) := by
  refine ⟨Option.isSome_iff_exists.mp (ConLecheX86.Link.isSome_nodes_of_decodeE (by rw [hd]; rfl)), ?_⟩
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some w => exact ⟨w, ConLecheX86.Link.node?_of_viewE hv⟩

theorem dg_nodes_of_node? {st : Store} {h : Handle} {v : Node} (hn : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent := by
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, -⟩ := hn
  exact ⟨ent, he⟩

/-- **Four H words as four cells** at `w = a + 4 q`. -/
theorem words32_win4 (a : BitVec 64) (hs : List (BitVec 32)) (q : Nat) (hq : q + 4 ≤ hs.length)
    (w : BitVec 64) (hw : a + BitVec.ofNat 64 (4 * q) = w) :
    X86WP.Heap.pointsToWords32 a hs = X86WP.Heap.pointsToWords32 a (hs.take q) ∗
      (((w ↦₃₂ hs.getD q 0#32) ∗ ((w + 4#64) ↦₃₂ hs.getD (q + 1) 0#32) ∗ ((w + 8#64) ↦₃₂ hs.getD (q + 2) 0#32) ∗
        ((w + 12#64) ↦₃₂ hs.getD (q + 3) 0#32)) ∗
      X86WP.Heap.pointsToWords32 (w + 16#64) (hs.drop (q + 4))) := by
  have hg : ∀ i, hs.getD (q + i) 0#32 = (hs.drop q).getD i 0#32 := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hd4 : hs.drop (q + 4) = (hs.drop q).drop 4 := by rw [List.drop_drop]
  have hl : 4 ≤ (hs.drop q).length := by rw [List.length_drop]; lia
  conv => lhs; rw [← List.take_append_drop q hs]
  rw [X86WP.Heap.WordList.words32_append, List.length_take_of_le (by lia), hw, hd4,
    show hs.getD q 0#32 = (hs.drop q).getD 0 0#32 from hg 0, hg 1, hg 2, hg 3]
  generalize hs.drop q = l at hl ⊢
  match l, hl with
  | a0 :: a1 :: a2 :: a3 :: rest, _ =>
    simp only [X86WP.Heap.pointsToWords32_cons, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
      List.drop_zero, sepConj_assoc]
    rw [show w + 4#64 + 4#64 = w + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show w + 8#64 + 4#64 = w + 12#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show w + 12#64 + 4#64 = w + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- A result handle that is an expression node of a well-formed store is below `2 ^ 32`. -/
theorem dg_lt_of_exprNode {st : Store} {h : Handle} (hwf : st.WF) (hn : ExprNode st h) : h < 2 ^ 32 := by
  obtain ⟨w, hw⟩ := hn
  obtain ⟨ent, he⟩ := dg_nodes_of_node? hw
  exact lt_2_32_of_node hwf he

theorem dg_getD_set_ne (l : List (BitVec 32)) (i m : Nat) (a : BitVec 32) (h : i ≠ m) :
    (l.set i a).getD m 0#32 = l.getD m 0#32 := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_set_ne h]

theorem dg_getD_set_eq (l : List (BitVec 32)) (i : Nat) (a : BitVec 32) (h : i < l.length) :
    (l.set i a).getD i 0#32 = a := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_set_self h]; rfl

/-- **ST after a statement of one hypothesis** (count `1` at word `4 s`, the hypothesis at `4 s + 1`, the
equation at `4 s + 3`). -/
theorem stok_snoc1 {stw : List (BitVec 32)} {done : List (List Handle × Handle)} (h : STOK stw done)
    (hl3 : done.length < 3) {n : Nat} (hn : n = 4 * done.length) (a b : BitVec 32) (h1 e : Handle)
    (ha : a.toNat = h1) (hb : b.toNat = e) :
    STOK (((stw.set n 1#32).set (n + 1) a).set (n + 3) b) (done ++ [([h1], e)]) := by
  obtain ⟨hl, -, hi⟩ := h
  refine ⟨by simp only [List.length_set, hl], by simp only [List.length_append, List.length_singleton]; lia, ?_⟩
  intro i hi'
  simp only [List.length_append, List.length_singleton] at hi'
  rcases Nat.lt_or_ge i done.length with hlt | hge
  · have hd : (done ++ [([h1], e)]).getD i ([], 0) = done.getD i ([], 0) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    obtain ⟨q1, q2, q3, q4⟩ := hi i hlt
    rw [hd]
    have hm : ∀ m, m < 4 * done.length →
        (((stw.set n 1#32).set (n + 1) a).set (n + 3) b).getD m 0#32 = stw.getD m 0#32 := by
      intro m hm
      rw [dg_getD_set_ne _ _ _ _ (by lia), dg_getD_set_ne _ _ _ _ (by lia), dg_getD_set_ne _ _ _ _ (by lia)]
    refine ⟨q1, ?_, fun j hj => ?_, ?_⟩
    · rw [hm _ (by lia)]; exact q2
    · rw [hm _ (by lia)]; exact q3 j hj
    · rw [hm _ (by lia)]; exact q4
  · have hie : i = done.length := by lia
    subst hie
    have hd : (done ++ [([h1], e)]).getD done.length ([], 0) = ([h1], e) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [hd]
    refine ⟨by simp, ?_, fun j hj => ?_, ?_⟩
    · rw [dg_getD_set_ne _ _ _ _ (by lia), dg_getD_set_ne _ _ _ _ (by lia), ← hn,
        dg_getD_set_eq _ _ _ (by lia)]
      rfl
    · simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      rw [dg_getD_set_ne _ _ _ _ (by lia), show 4 * done.length + 1 + 0 = n + 1 by lia,
        dg_getD_set_eq _ _ _ (by rw [List.length_set, hl]; lia)]
      simpa using ha
    · rw [show 4 * done.length + 3 = n + 3 by lia, dg_getD_set_eq _ _ _ (by rw [List.length_set, List.length_set, hl]; lia)]
      exact hb

/-- **ST after a statement of two hypotheses** (count `2` at word `4 s`, the hypotheses at `4 s + 1`, `4 s + 2`,
the equation at `4 s + 3`). -/
theorem stok_snoc2 {stw : List (BitVec 32)} {done : List (List Handle × Handle)} (h : STOK stw done)
    (hl3 : done.length < 3) {n : Nat} (hn : n = 4 * done.length) (a b c : BitVec 32) (h1 h2 e : Handle)
    (ha : a.toNat = h1) (hb : b.toNat = h2) (hc : c.toNat = e) :
    STOK ((((stw.set n 2#32).set (n + 1) a).set (n + 2) b).set (n + 3) c) (done ++ [([h1, h2], e)]) := by
  obtain ⟨hl, -, hi⟩ := h
  refine ⟨by simp only [List.length_set, hl], by simp only [List.length_append, List.length_singleton]; lia, ?_⟩
  intro i hi'
  simp only [List.length_append, List.length_singleton] at hi'
  rcases Nat.lt_or_ge i done.length with hlt | hge
  · have hd : (done ++ [([h1, h2], e)]).getD i ([], 0) = done.getD i ([], 0) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    obtain ⟨q1, q2, q3, q4⟩ := hi i hlt
    rw [hd]
    have hm : ∀ m, m < 4 * done.length →
        ((((stw.set n 2#32).set (n + 1) a).set (n + 2) b).set (n + 3) c).getD m 0#32 = stw.getD m 0#32 := by
      intro m hm
      rw [dg_getD_set_ne _ _ _ _ (by lia), dg_getD_set_ne _ _ _ _ (by lia), dg_getD_set_ne _ _ _ _ (by lia),
        dg_getD_set_ne _ _ _ _ (by lia)]
    refine ⟨q1, ?_, fun j hj => ?_, ?_⟩
    · rw [hm _ (by lia)]; exact q2
    · rw [hm _ (by lia)]; exact q3 j hj
    · rw [hm _ (by lia)]; exact q4
  · have hie : i = done.length := by lia
    subst hie
    have hd : (done ++ [([h1, h2], e)]).getD done.length ([], 0) = ([h1, h2], e) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [hd]
    refine ⟨by simp, ?_, fun j hj => ?_, ?_⟩
    · rw [dg_getD_set_ne _ _ _ _ (by lia), dg_getD_set_ne _ _ _ _ (by lia), dg_getD_set_ne _ _ _ _ (by lia),
        ← hn, dg_getD_set_eq _ _ _ (by lia)]
      rfl
    · simp only [List.length_cons, List.length_nil] at hj
      rcases (show j = 0 ∨ j = 1 by lia) with hj0 | hj1
      · subst hj0
        rw [dg_getD_set_ne _ _ _ _ (by lia), dg_getD_set_ne _ _ _ _ (by lia),
          show 4 * done.length + 1 + 0 = n + 1 by lia, dg_getD_set_eq _ _ _ (by rw [List.length_set, hl]; lia)]
        simpa using ha
      · subst hj1
        rw [dg_getD_set_ne _ _ _ _ (by lia), show 4 * done.length + 1 + 1 = n + 2 by lia,
          dg_getD_set_eq _ _ _ (by rw [List.length_set, List.length_set, hl]; lia)]
        simpa using hb
    · rw [show 4 * done.length + 3 = n + 3 by lia,
        dg_getD_set_eq _ _ _ (by rw [List.length_set, List.length_set, List.length_set, hl]; lia)]
      exact hc

theorem dg_storeStepQ_trans {st₀ st₁ st₂ : Store} {i₀ i₁ i₂ : StoreImg2} (h1 : StoreStepQ st₀ st₁ i₀ i₁)
    (hr1 : StoreImgOK2 st₁ i₁) (h2 : StoreStepQ st₁ st₂ i₁ i₂) : StoreStepQ st₀ st₂ i₀ i₂ :=
  ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinVar.storeStepQ_trans h1 hr1 h2

theorem dg_makeStep_trans {T : Tables2} {x₀ x₁ x₂ : QX T} (h1 : MakeStep x₀ x₁) (hr1 : StoreImgOK2 x₁.st x₁.img)
    (h2 : MakeStep x₁ x₂) : MakeStep x₀ x₂ := by
  obtain ⟨a1, b1, s1, v1, e1, i1, h1', f1, l1, w1, o1, t1, r1⟩ := h1
  obtain ⟨a2, b2, s2, v2, e2, i2, h2', f2, l2, w2, o2, t2, r2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, dg_storeStepQ_trans s1 hr1 s2, v2.trans v1, e2.trans e1, i2.trans i1,
    h2'.trans h1', Nat.le_trans f2 f1, l2.trans l1, w2.trans w1, o2.trans o1, fun h => t2 (t1 h), r2.trans r1⟩

theorem dg_qacc_make [XHost] {T : Tables2} {x x' : QX T} (h : MakeStep x x') (hq : QAcc x) : QAcc x' := by
  obtain ⟨a1, b1, ⟨-, g1, -, -⟩, -, -, i1, h1, -, -, w1, -, t1, -⟩ := h
  obtain ⟨q1, q2, q3, q4, q5⟩ := hq
  refine ⟨?_, t1 q2, ?_, ?_, ?_⟩
  · rw [a1, b1]; exact StoreAcc2.of_grow q1 g1
  · rw [i1]; exact q3
  · rw [a1, h1]; exact q4
  · rw [w1, a1]; exact q5

variable [XHost] {A : ArmsIR}

theorem dg_keep_step {x : AArgsR A RecK} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name} {f : Nat}
    {σ : DS A.C} {g : A.G} (hK : Keep A x cv v hh N f σ g) {σ' : DS A.C} {g' : A.G}
    (hs : σ' = { σ with core := σ'.core, pst := σ'.pst }) (hg : A.Grows σ g σ' g') (hl : A.LoOK g' x.lo)
    (hf : A.fv σ' g' = A.fv σ g) : Keep A x cv v hh N f σ' g' := by
  refine ⟨hK.hrec, hK.f8, hK.fN, hK.dN, hK.vD, hK.wf0, hK.env0, ?_, A.grows_trans hK.grows hg, hl, hf.trans hK.fv⟩
  rw [hs]
  have h2 := hK.same
  generalize σ'.core = c at *
  generalize σ'.pst = p at *
  rw [h2]

def Step1Law (A : ArmsIR) : Prop :=
  ∀ (_ : CoreLaws A.C) (x : AArgsR A RecK) {cv : CValH} {v : Handle} {N : Name} {s : Nat}
    {done : List (List Handle × Handle)} {c₀ : A.C.CS} {h₁ he h₁' e' : Handle} {H₁ E : Expr} {Rv : Expr}
    {st₁ st₂ : Store}, (divModCertStmts N)[s]? = some ([H₁], E) →
    (A.C.store c₀).WF → (A.C.store c₀).decodeN cv.name = some N → (A.C.store c₀).decodeE v = some Rv →
    (A.C.store c₀).decodeE h₁ = some H₁ → (A.C.store c₀).decodeE he = some E →
    substConst0HF2 cv.name v (A.C.store c₀) h₁ = some (h₁', st₁) → substConst0HF2 cv.name v st₁ he = some (e', st₂) →
    StmtW A x cv v N s done c₀ =
      StmtW A x cv v N (s + 1) (done ++ [([h₁'], e')]) (A.C.withStore (A.C.withStore c₀ st₁) st₂)

def Step2Law (A : ArmsIR) : Prop :=
  ∀ (_ : CoreLaws A.C) (x : AArgsR A RecK) {cv : CValH} {v : Handle} {N : Name} {s : Nat}
    {done : List (List Handle × Handle)} {c₀ : A.C.CS} {h₁ h₂ he h₁' h₂' e' : Handle} {H₁ H₂ E : Expr}
    {Rv : Expr} {st₁ st₂ st₃ : Store}, (divModCertStmts N)[s]? = some ([H₁, H₂], E) →
    (A.C.store c₀).WF → (A.C.store c₀).decodeN cv.name = some N → (A.C.store c₀).decodeE v = some Rv →
    (A.C.store c₀).decodeE h₁ = some H₁ → (A.C.store c₀).decodeE h₂ = some H₂ →
    (A.C.store c₀).decodeE he = some E →
    substConst0HF2 cv.name v (A.C.store c₀) h₁ = some (h₁', st₁) →
    substConst0HF2 cv.name v st₁ h₂ = some (h₂', st₂) →
    substConst0HF2 cv.name v st₂ he = some (e', st₃) →
    StmtW A x cv v N s done c₀ =
      StmtW A x cv v N (s + 1) (done ++ [([h₁', h₂'], e')])
        (A.C.withStore (A.C.withStore (A.C.withStore c₀ st₁) st₂) st₃)

section Regions

variable {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k)
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

set_option maxHeartbeats 8000000 in
include hk hargs hacc hal in
/-- **The statement loop**, over the statements of `stmt_step1`, `stmt_step2` (`r_stmt` below). -/
theorem r_stmt_of (hP : PinsCIR A T) (hL : CoreLaws A.C) (hGE : GrowsExt A) (hlaw1 : Step1Law A) (hlaw2 : Step2Law A)
    (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (s0 : Nat) (done : List (List Handle × Handle))
    (stw spw : List (BitVec 32)) (np : BitVec 32) (vw : BitVec 64) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t)
      (.stmt N f σ g s0 done stw spw np vw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, hpst, hspw, h12, h13, hsle, hlen3, hdone, hst, hW, hEx⟩ := hpre
  obtain ⟨hsr, hsw, hsa8, hstk8, h1904⟩ := stk_of hargs hacc hsp
  have ht : fpOf t = s.regs.rsp.toBitVec := hsp.symm
  simp only [MemC, StackCells, FrameCells, ACellsR]
  rw [ht]
  refine wpS_held (V := A.V x.S x.B σ g) (Rest := ?restH0) ?entH0 (fun hH => ?_)
  case entH0 => xent
  generalize hns : (divModCertStmts N).length = nsF2 at hmem hsle hlen3 ⊢
  have hr12n : s.regs.r12.toBitVec.toNat = s0 := by rw [h12, BitVec.toNat_ofNat]; lia
  have hstl : stw.length = 12 := hst.1
  rcases Nat.lt_or_ge s0 nsF2 with hlt | hge
  ·
    obtain ⟨h14t, h15t, ⟨⟨-, -, hrec⟩, -, -, -, -, -⟩, -, hneed⟩ := hargs
    obtain ⟨⟨hAcc, hDAcc⟩, harea⟩ := hacc
    have e14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
    have e15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
    have hlo2 : x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hfp : (fpOf t).toNat = t.regs.rsp.toBitVec.toNat - 136 := by
      simp only [fpOf]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by rw [hsp, hfp]
    obtain ⟨hkn, hshape, hrecAt, -⟩ := hrec
    rw [hkp.hrec] at hrecAt
    obtain ⟨-, ⟨hname, -, -⟩, hval, -⟩ := hrecAt
    have hdl : 4 * x.a.k + 4 ≤ x.d.dw.length := by
      obtain ⟨h1, h2, -⟩ := hshape; lia
    have hB : s.regs.rbx.toBitVec = x.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k)) := by
      rw [hbx]; congr 2; lia
    have hrdB : RdOK s.regs.rbx.toBitVec 24 := by
      refine RdOK.within hDAcc.2.1 ?_
      rw [hB, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      obtain ⟨h1, h2, h3⟩ := hshape
      rw [Nat.mod_eq_of_lt (by lia)]; lia
    have hn32 : cv.name < 2 ^ 32 := hname ▸ Nat.mod_lt _ (by decide)
    have hv32 : v < 2 ^ 32 := by
      have h2 : (x.d.dw.getD (4 * x.a.k + 2) 0#64).toNat < 2 ^ 32 * 2 ^ 32 := by
        rw [← Nat.pow_add]; exact (x.d.dw.getD (4 * x.a.k + 2) 0#64).isLt
      exact hval ▸ Nat.div_lt_of_lt_mul h2
    have hf8 := hkp.f8
    obtain ⟨hdN, Ev, hdV⟩ := Keep.decs A hGE hkp
    obtain ⟨x1, F1, hV1, hS1, hB1, hst1, hfv1, hlo1, hrep1, hacc1, -, hmk1⟩ :=
      hP.split x.S x.B σ g x.lo hkp.lo hH
    have hpins := hrep1.pins
    have hhl : x1.hs.length = 4096 := hpins.1
    have hQA := hacc1 hAcc
    obtain ⟨-, -, hcs⟩ := dec_certArea hpins hrep1.closed (cert_area hkp.fN)
    have hlt' : s0 < (divModCertStmts N).length := by rw [hns]; exact hlt
    obtain ⟨c, hc⟩ : ∃ c, (divModCertStmts N)[s0]? = some c := ⟨_, List.getElem?_eq_getElem hlt'⟩
    obtain ⟨hyps, E⟩ := c
    obtain ⟨hcc, hcnt, hhyp, heq⟩ := hcs s0 (hyps, E) hc
    generalize hq : certBase f + 1 + 5 * s0 = q at hcnt hhyp heq
    have hq' : q = 801 + 16 * f + 5 * s0 := by rw [← hq]; simp only [certBase]; lia
    refine wpS_conseq (fun m hm => Satisfies.mono (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_right hV1))) hm) ?_
    simp only [DeclCells, QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
    rw [dg_words_cut x.d.db x.d.dw (4 * x.a.k) (by lia) _ hB]
    obtain ⟨ix, hixn, hrcx⟩ : ∃ ix : BitVec 64, ix.toNat = 4 * s0 ∧
        BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec <<< 4) = ix * 4#64 := by
      refine ⟨BitVec.ofNat 64 (4 * s0), by rw [BitVec.toNat_ofNat]; lia, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [h12]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
      lia
    xstep 5
    ·
      rename_i hult
      exfalso
      have h1 : ¬ (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat < (BitVec.ofNat 32 nsF2).toNat := by
        simpa [BitVec.ult] using hult
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr12n] at h1
      lia
    · rename_i hult
      generalize hrp : s.regs.r13.toBitVec +
        BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r12.toBitVec + s.regs.r12.toBitVec * 4#64)) * 4#64 +
          4#64 = rp
      have e1 : BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r12.toBitVec + s.regs.r12.toBitVec * 4#64)) *
          4#64 + 4#64 = BitVec.ofNat 64 (20 * s0 + 4) := by
        rw [h12]
        rcases (show s0 = 0 ∨ s0 = 1 ∨ s0 = 2 by lia) with h | h | h <;> subst h <;> decide
      have hrpv : x1.S + 8192#64 + BitVec.ofNat 64 (4 * q) = rp := by
        rw [← hrp, BitVec.add_assoc s.regs.r13.toBitVec, e1, h13, hS1, BitVec.add_assoc x.S,
          BitVec.add_assoc x.S, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, hq']
        congr 2
        lia
      have hrdH : RdOK rp 16 := by
        rw [← hrpv]; exact hQA.2.2.2.1.sub (4 * q) 16 (by rw [hhl, hq']; lia)
      rw [words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv]
      rcases hcc with hl1 | hl2
      ·
        obtain ⟨H₁, rfl⟩ : ∃ H₁, hyps = [H₁] := by
          rcases hyps with _ | ⟨H₁, _ | ⟨H₂, rest⟩⟩
          · (simp at hl1) <;> lia
          · exact ⟨H₁, rfl⟩
          · (simp at hl1) <;> lia
        have hw0 : x1.hs.getD q 0#32 = 1#32 := BitVec.eq_of_toNat_eq (by
          have : (x1.hs.getD q 0#32).toNat = 1 := hcnt
          rw [this]; rfl)
        have hd1 : x1.st.decodeE (hslot x1.hs (q + 1)) = some H₁ := hhyp 0 H₁ rfl
        have hdE : x1.st.decodeE (hslot x1.hs (q + 3)) = some E := heq
        have hdl3 : 3 ≤ (x.d.dw.drop (4 * x.a.k)).length := by rw [List.length_drop]; lia
        have hdV1 : x1.st.decodeE v = some Ev := by rw [hst1]; exact hdV
        rw [hw0]
        xstep 5
        rw [hrcx]
        have E2 := fun (_ : Unit) => (⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n,
            h14t, h15t, hneed, e14⟩, ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1,
            hst1, hfv1, hlo1, hq⟩, ⟨hq', hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hdE, hdV1⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _))
        clear hal hsp h14 h15 hdf hbx hpst h12 h13 hW h1904 ht hsle hr12n h14t h15t hneed e14 e15 hlo2 hfp hkn hname
          hval hB hn32 hv32 hf8 hdN hdV hS1 hB1 hst1 hfv1 hlo1 hq hq' hrcx hult hrp e1 hrpv hc heq hw0 hd1 hdE hdV1
        xstep 1
        refine dg_reads (B := s.regs.rbx.toBitVec) (rp := rp) 4 (by xent) hdl3 hrdB (by xent) (RdOK.within hrdH (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
          (fun _ _ _ _ _ _ => ?_)
        xrun hk
        all_goals refine match E2 () with
          | ⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n, h14t, h15t, hneed, e14⟩,
            ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1, hst1, hfv1, hlo1, hq⟩, ⟨hq',
            hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hdE, hdV1⟩⟩ => ?_
        xcallHe hS with (⟨x1, ⟨cv.name, v, hslot x1.hs (q + 1)⟩⟩ : QArgs T SC0Args) (frame := Fa)
        case hd => decide
        case hmem =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            memRegion_zero, QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
          rw [words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv, hw0, hlo1]
          xnormt
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => exact hdf
        case hargs =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨by rw [e14, hS1], by rw [e15, hB1], ⟨dg_rd_name x.d.dw (4 * x.a.k) cv.name hname,
            dg_rd_val x.d.dw (4 * x.a.k) v hval, sw_hof _ _, hn32, hv32, (dg_dec_nodes hd1).1,
            (dg_dec_nodes hdV1).2⟩, hrep1, by rw [Nat.add_zero, hlo1]; exact hsa8.1⟩
        case hacc =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hQA, trivial, by rw [hlo1]; exact hsa8⟩
        case hstk => simp only [Reg64s.get64]; exact hstk8
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
          exact hg.trans (by simp only [callEntry, Reg64s.set64]; exact h14)
            (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry]; exact hkept)
        case hret =>
        intro s2 _
        simp only [substConst0C, sC]
        refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x1' hp => ?_)
        obtain ⟨hmk, hrep1', hm1⟩ := hp
        have hmk0 := hmk
        obtain ⟨hS1', hB1', hstep1, hV1', henv1, he1, hhs1, hf1, hlim1, hwb1, hlo1', hTacc1⟩ := hmk0
        have r₁ : substConst0HF2 cv.name v (stOR A σ) (hslot x1.hs (q + 1)) =
            some (s2.regs.rax.toBitVec.toNat, x1'.st) := by rw [← hst1]; exact hm1
        have hwf0 : (stOR A σ).WF := by rw [← hst1]; exact hrep1.img.wf
        have d₁ : (stOR A σ).decodeE (hslot x1.hs (q + 1)) = some H₁ := by rw [← hst1]; exact hd1
        have dE : (stOR A σ).decodeE (hslot x1.hs (q + 3)) = some E := by rw [← hst1]; exact hdE
        obtain ⟨x₁, hwf₁, n₁, -⟩ := sc0_ext_node hwf0 hdN hdV d₁ r₁
        have hra1 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := dg_lt_of_exprNode hwf₁ n₁
        simp only [QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
        rw [hS1', hhs1, words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv, hw0]
        xstep 2
        rw [hrcx]
        have E4 := fun (_ : Unit) => (⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n,
            h14t, h15t, hneed, e14⟩, ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1,
            hst1, hfv1, hlo1, hq⟩, ⟨hq', hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hdE, hdV1, hm1, hS1', hB1',
            hV1', henv1, he1⟩, ⟨hhs1, hf1, hlim1, hwb1, hlo1', r₁, d₁, dE, hra1⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
        clear hal hsp h14 h15 hdf hbx hpst h12 h13 hW h1904 ht hsle hr12n h14t h15t hneed e14 e15 hlo2 hfp hkn hname
          hval hB hn32 hv32 hf8 hdN hdV hS1 hB1 hst1 hfv1 hlo1 hq hq' hrcx hult hrp e1 hrpv hc heq hw0 hd1 hdE hdV1
          hm1 hS1' hB1' hV1' henv1 he1 hhs1 hf1 hlim1 hwb1 hlo1' r₁ d₁ dE hra1
        xstep 1
        refine dg_reads (B := s.regs.rbx.toBitVec) (rp := rp) 12 (by xent) hdl3 hrdB (by xent) (RdOK.within hrdH (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
          (fun _ _ _ _ _ _ => ?_)
        xrun hk
        all_goals refine match E4 () with
          | ⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n, h14t, h15t, hneed, e14⟩,
            ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1, hst1, hfv1, hlo1, hq⟩, ⟨hq',
            hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hdE, hdV1, hm1, hS1', hB1', hV1', henv1, he1⟩, ⟨hhs1, hf1,
            hlim1, hwb1, hlo1', r₁, d₁, dE, hra1⟩⟩ => ?_
        obtain ⟨g1, hcl1, hgr1, hfvg1, hlog1⟩ := hmk1 x1' hmk hrep1'
        refine wpS_held_ent (W := QCells x1' ∗ F1) (Rest := ?restH2) ?entH2 hcl1 (fun hH2 => ?_)
        case entH2 =>
          simp only [QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
          rw [hS1', hhs1, words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv, hw0]
          xnormt
          xent
        obtain ⟨x2, F2, hV2, hS2, hB2, hst2, hfv2, hlo2', hrep2, hacc2, -, hmk2⟩ :=
          hP.split x.S x.B (withStR A σ x1'.st) g1 x.lo hlog1 hH2
        have hst2' : x2.st = x1'.st := by rw [hst2]; exact hL.sw _ _
        have dE1 : x1'.st.decodeE (hslot x1.hs (q + 3)) = some E := ConLecheX86.Link.decodeE_ext x₁ dE
        have dN1 : x1'.st.decodeN cv.name = some N := ConLecheX86.Link.decodeN_ext x₁ hdN
        have dV1 : x1'.st.decodeE v = some Ev := ConLecheX86.Link.decodeE_ext x₁ hdV
        have dE2 : x2.st.decodeE (hslot x1.hs (q + 3)) = some E := by rw [hst2']; exact dE1
        have dV2 : x2.st.decodeE v = some Ev := by rw [hst2']; exact dV1
        xcallHe hS with (⟨x2, ⟨cv.name, v, hslot x1.hs (q + 3)⟩⟩ : QArgs T SC0Args) (frame := Fb)
        case hd => decide
        case hmem =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            memRegion_zero]
          rw [hlo2']
          refine entails_trans (Q := (QCells x1' ∗ F1) ∗ ?oFr) ?oH1 ?oH2
          case oH1 =>
            simp only [QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
            rw [hS1', hhs1, words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv, hw0]
            xnormt
            xent
          case oH2 =>
            refine entails_trans (sepConj_mono_left (entails_trans hcl1 hV2)) ?_
            try simp only [hlo1]
            xnormt
            xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => rfl
        case hargs =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨by rw [e14, hS2], by rw [e15, hB2], ⟨dg_rd_name x.d.dw (4 * x.a.k) cv.name hname,
            dg_rd_val x.d.dw (4 * x.a.k) v hval, sw_hof _ _, hn32, hv32, (dg_dec_nodes dE2).1,
            (dg_dec_nodes dV2).2⟩, hrep2, by rw [Nat.add_zero, hlo2']; exact hsa8.1⟩
        case hacc =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hacc2 hAcc, trivial, by rw [hlo2']; exact hsa8⟩
        case hstk => simp only [Reg64s.get64]; exact hstk8
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
          exact hg.trans (by simp only [callEntry, Reg64s.set64]; exact h14)
            (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry]; exact hkept)
        case hret =>
        intro s3 _
        simp only [substConst0C, sC]
        refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x2' hp => ?_)
        obtain ⟨hmk', hrep2', hm2⟩ := hp
        have r₂ : substConst0HF2 cv.name v x1'.st (hslot x1.hs (q + 3)) =
            some (s3.regs.rax.toBitVec.toNat, x2'.st) := by rw [← hst2']; exact hm2
        obtain ⟨x₂, hwf₂, n₂, -⟩ := sc0_ext_node hwf₁ dN1 dV1 dE1 r₂
        have hra2 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := dg_lt_of_exprNode hwf₂ n₂
        xstep 2
        rw [hrcx]
        have E6 := fun (_ : Unit) => (⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n,
            h14t, h15t, hneed, e14⟩, ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1,
            hst1, hfv1, hlo1, hq⟩, ⟨hq', hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hdE, hdV1, hm1, hS1', hB1',
            hV1', henv1, he1⟩, ⟨hhs1, hf1, hlim1, hwb1, hlo1', r₁, d₁, dE, hra1⟩, ⟨hfvg1, hS2, hB2, hst2, hfv2, hlo2',
            hst2', dE1, dN1⟩, ⟨dV1, dE2, dV2, hm2, r₂, hra2⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _
            ∧ _ ∧ _))
        clear hal hsp h14 h15 hdf hbx hpst h12 h13 hW h1904 ht hsle hr12n h14t h15t hneed e14 e15 hlo2 hfp hkn hname
          hval hB hn32 hv32 hf8 hdN hdV hS1 hB1 hst1 hfv1 hlo1 hq hq' hrcx hult hrp e1 hrpv hc heq hw0 hd1 hdE hdV1
          hm1 hS1' hB1' hV1' henv1 he1 hhs1 hf1 hlim1 hwb1 hlo1' r₁ d₁ dE hra1 hfvg1 hS2 hB2 hst2 hfv2 hlo2' hst2' dE1
          dN1 dV1 dE2 dV2 hm2 r₂ hra2
        xrun hk
        all_goals refine match E6 () with
          | ⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n, h14t, h15t, hneed, e14⟩,
            ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1, hst1, hfv1, hlo1, hq⟩, ⟨hq',
            hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hdE, hdV1, hm1, hS1', hB1', hV1', henv1, he1⟩, ⟨hhs1, hf1,
            hlim1, hwb1, hlo1', r₁, d₁, dE, hra1⟩, ⟨hfvg1, hS2, hB2, hst2, hfv2, hlo2', hst2', dE1, dN1⟩, ⟨dV1, dE2,
            dV2, hm2, r₂, hra2⟩⟩ => ?_
        obtain ⟨g2, hcl2, hgr2, hfvg2, hlog2⟩ := hmk2 x2' hmk' hrep2'
        have hstB : stOR A (withStR A (withStR A σ x1'.st) x2'.st) = x2'.st := hL.sw _ _
        xcut (.stmt N f (withStR A (withStR A σ x1'.st) x2'.st) g2 (s0 + 1)
          (done ++ [([s2.regs.rax.toBitVec.toNat], s3.regs.rax.toBitVec.toNat)])
          (((stw.set ix.toNat 1#32).set (ix.toNat + 1) (BitVec.setWidth 32 s2.regs.rax.toBitVec)).set
            (ix.toNat + 3) (BitVec.setWidth 32 s3.regs.rax.toBitVec)) spw np vw)
        · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, dg_keep_step hkp rfl (A.grows_trans hgr1 hgr2) hlog2
            (hfvg2.trans hfvg1), hpst, hspw, ?_, h13, by rw [hns]; lia, by rw [hns]; exact hlen3,
            by simp [hdone], stok_snoc1 hst (by lia) (by rw [hixn, hdone]) _ _ _ _ ?_ ?_,
            hW.trans (hlaw1 hL x hc hwf0 hdN hdV d₁ dE r₁ r₂),
            ExOK.of_eq hstB.symm (ExOK.stmt1 hEx x₁ x₂ n₁ n₂)⟩
          · rw [h12]
            rcases (show s0 = 0 ∨ s0 = 1 ∨ s0 = 2 by lia) with h | h | h <;> subst h <;> decide
          · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hra1]
          · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hra2]
        · refine Satisfies.mono (entails_trans (Q := (QCells x2' ∗ F2) ∗ ?mFr) ?mA ?mB) hm
          case mA => xnormt; xent
          case mB =>
            refine entails_trans (sepConj_mono_left hcl2) ?_
            simp only [StackCells, FrameCells, ACellsR, DeclCells, hns, hlo2', sigSC0, emp_sepConj]
            rw [ht, dg_words_cut x.d.db x.d.dw (4 * x.a.k) (by lia) _ hB]
            xnormt
            xent
        · lia
      ·
        obtain ⟨H₁, H₂, rfl⟩ : ∃ H₁ H₂, hyps = [H₁, H₂] := by
          rcases hyps with _ | ⟨H₁, _ | ⟨H₂, _ | ⟨H₃, rest⟩⟩⟩
          · (simp at hl2) <;> lia
          · (simp at hl2) <;> lia
          · exact ⟨H₁, H₂, rfl⟩
          · (simp at hl2) <;> lia
        have hw0 : x1.hs.getD q 0#32 = 2#32 := BitVec.eq_of_toNat_eq (by
          have : (x1.hs.getD q 0#32).toNat = 2 := hcnt
          rw [this]; rfl)
        have hd1 : x1.st.decodeE (hslot x1.hs (q + 1)) = some H₁ := hhyp 0 H₁ rfl
        have hd2 : x1.st.decodeE (hslot x1.hs (q + 2)) = some H₂ := hhyp 1 H₂ rfl
        have hdE : x1.st.decodeE (hslot x1.hs (q + 3)) = some E := heq
        have hdl3 : 3 ≤ (x.d.dw.drop (4 * x.a.k)).length := by rw [List.length_drop]; lia
        have hdV1 : x1.st.decodeE v = some Ev := by rw [hst1]; exact hdV
        rw [hw0]
        xstep 5
        rw [hrcx]
        have E8 := fun (_ : Unit) => (⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n,
            h14t, h15t, hneed, e14⟩, ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1,
            hst1, hfv1, hlo1, hq⟩, ⟨hq', hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hd2, hdE, hdV1⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _))
        clear hal hsp h14 h15 hdf hbx hpst h12 h13 hW h1904 ht hsle hr12n h14t h15t hneed e14 e15 hlo2 hfp hkn hname
          hval hB hn32 hv32 hf8 hdN hdV hS1 hB1 hst1 hfv1 hlo1 hq hq' hrcx hult hrp e1 hrpv hc heq hw0 hd1 hd2 hdE
          hdV1
        xstep 1
        refine dg_reads (B := s.regs.rbx.toBitVec) (rp := rp) 4 (by xent) hdl3 hrdB (by xent) (RdOK.within hrdH (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
          (fun _ _ _ _ _ _ => ?_)
        xrun hk
        all_goals refine match E8 () with
          | ⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n, h14t, h15t, hneed, e14⟩,
            ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1, hst1, hfv1, hlo1, hq⟩, ⟨hq',
            hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hd2, hdE, hdV1⟩⟩ => ?_
        xcallHe hS with (⟨x1, ⟨cv.name, v, hslot x1.hs (q + 1)⟩⟩ : QArgs T SC0Args) (frame := G)
        case hd => decide
        case hmem =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            memRegion_zero, QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
          rw [words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv, hw0, hlo1]
          xnormt
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => exact hdf
        case hargs =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨by rw [e14, hS1], by rw [e15, hB1], ⟨dg_rd_name x.d.dw (4 * x.a.k) cv.name hname,
            dg_rd_val x.d.dw (4 * x.a.k) v hval, sw_hof _ _, hn32, hv32, (dg_dec_nodes hd1).1,
            (dg_dec_nodes hdV1).2⟩, hrep1, by rw [Nat.add_zero, hlo1]; exact hsa8.1⟩
        case hacc =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hQA, trivial, by rw [hlo1]; exact hsa8⟩
        case hstk => simp only [Reg64s.get64]; exact hstk8
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
          exact hg.trans (by simp only [callEntry, Reg64s.set64]; exact h14)
            (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry]; exact hkept)
        case hret =>
        intro s2 _
        simp only [substConst0C, sC]
        refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x1' hp => ?_)
        obtain ⟨hmk, hrep1', hm1⟩ := hp
        have hmk0 := hmk
        obtain ⟨hS1', hB1', -, -, -, -, hhs1, -, -, -, hlo1', -⟩ := hmk0
        have r₁ : substConst0HF2 cv.name v (stOR A σ) (hslot x1.hs (q + 1)) =
            some (s2.regs.rax.toBitVec.toNat, x1'.st) := by rw [← hst1]; exact hm1
        have hwf0 : (stOR A σ).WF := by rw [← hst1]; exact hrep1.img.wf
        have d₁ : (stOR A σ).decodeE (hslot x1.hs (q + 1)) = some H₁ := by rw [← hst1]; exact hd1
        have d₂ : (stOR A σ).decodeE (hslot x1.hs (q + 2)) = some H₂ := by rw [← hst1]; exact hd2
        have dE : (stOR A σ).decodeE (hslot x1.hs (q + 3)) = some E := by rw [← hst1]; exact hdE
        obtain ⟨x₁, hwf₁, n₁, -⟩ := sc0_ext_node hwf0 hdN hdV d₁ r₁
        have hra1 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := dg_lt_of_exprNode hwf₁ n₁
        have dH2 : x1'.st.decodeE (hslot x1.hs (q + 2)) = some H₂ := ConLecheX86.Link.decodeE_ext x₁ d₂
        have dE1 : x1'.st.decodeE (hslot x1.hs (q + 3)) = some E := ConLecheX86.Link.decodeE_ext x₁ dE
        have dN1 : x1'.st.decodeN cv.name = some N := ConLecheX86.Link.decodeN_ext x₁ hdN
        have dV1 : x1'.st.decodeE v = some Ev := ConLecheX86.Link.decodeE_ext x₁ hdV
        have hQA1 : QAcc x1' := dg_qacc_make hmk hQA
        simp only [QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
        rw [hS1', hhs1, words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv, hw0]
        xstep 2
        rw [hrcx]
        have E10 := fun (_ : Unit) => (⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n,
            h14t, h15t, hneed, e14⟩, ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1,
            hst1, hfv1, hlo1, hq⟩, ⟨hq', hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hd2, hdE, hdV1, hm1, hS1',
            hB1', hhs1, hlo1'⟩, ⟨r₁, d₁, d₂, dE, hra1, dH2, dE1, dN1, dV1⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
        clear hal hsp h14 h15 hdf hbx hpst h12 h13 hW h1904 ht hsle hr12n h14t h15t hneed e14 e15 hlo2 hfp hkn hname
          hval hB hn32 hv32 hf8 hdN hdV hS1 hB1 hst1 hfv1 hlo1 hq hq' hrcx hult hrp e1 hrpv hc heq hw0 hd1 hd2 hdE
          hdV1 hm1 hS1' hB1' hhs1 hlo1' r₁ d₁ d₂ dE hra1 dH2 dE1 dN1 dV1
        xstep 1
        refine dg_reads (B := s.regs.rbx.toBitVec) (rp := rp) 8 (by xent) hdl3 hrdB (by xent) (RdOK.within hrdH (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
          (fun _ _ _ _ _ _ => ?_)
        xrun hk
        all_goals refine match E10 () with
          | ⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n, h14t, h15t, hneed, e14⟩,
            ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1, hst1, hfv1, hlo1, hq⟩, ⟨hq',
            hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hd2, hdE, hdV1, hm1, hS1', hB1', hhs1, hlo1'⟩, ⟨r₁, d₁,
            d₂, dE, hra1, dH2, dE1, dN1, dV1⟩⟩ => ?_
        xcallHe hS with (⟨x1', ⟨cv.name, v, hslot x1.hs (q + 2)⟩⟩ : QArgs T SC0Args) (frame := G')
        case hd => decide
        case hmem =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            memRegion_zero, QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
          rw [hS1', hhs1, words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv, hw0, hlo1']
          xnormt
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => rfl
        case hargs =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨by rw [e14, hS1', hS1], by rw [e15, hB1', hB1], ⟨dg_rd_name x.d.dw (4 * x.a.k) cv.name hname,
            dg_rd_val x.d.dw (4 * x.a.k) v hval, sw_hof _ _, hn32, hv32, (dg_dec_nodes dH2).1,
            (dg_dec_nodes dV1).2⟩, hrep1', by rw [Nat.add_zero, hlo1', hlo1]; exact hsa8.1⟩
        case hacc =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hQA1, trivial, by rw [hlo1', hlo1]; exact hsa8⟩
        case hstk => simp only [Reg64s.get64]; exact hstk8
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
          exact hg.trans (by simp only [callEntry, Reg64s.set64]; exact h14)
            (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry]; exact hkept)
        case hret =>
        intro s3 _
        simp only [substConst0C, sC]
        refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x1'' hp => ?_)
        obtain ⟨hmk2, hrep1'', hm2⟩ := hp
        have hmk20 := hmk2
        obtain ⟨hS1'', hB1'', -, -, -, -, hhs2, -, -, -, hlo1'', -⟩ := hmk20
        have r₂ : substConst0HF2 cv.name v x1'.st (hslot x1.hs (q + 2)) =
            some (s3.regs.rax.toBitVec.toNat, x1''.st) := hm2
        obtain ⟨x₂, hwf₂, n₂, -⟩ := sc0_ext_node hwf₁ dN1 dV1 dH2 r₂
        have hra2 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := dg_lt_of_exprNode hwf₂ n₂
        have dE2 : x1''.st.decodeE (hslot x1.hs (q + 3)) = some E := ConLecheX86.Link.decodeE_ext x₂ dE1
        have dN2 : x1''.st.decodeN cv.name = some N := ConLecheX86.Link.decodeN_ext x₂ dN1
        have dV2 : x1''.st.decodeE v = some Ev := ConLecheX86.Link.decodeE_ext x₂ dV1
        have hQA2 : QAcc x1'' := dg_qacc_make hmk2 hQA1
        simp only [QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
        rw [hS1'', hS1', hhs2, hhs1, words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv, hw0]
        xstep 2
        rw [hrcx]
        have E12 := fun (_ : Unit) => (⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n,
            h14t, h15t, hneed, e14⟩, ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1,
            hst1, hfv1, hlo1, hq⟩, ⟨hq', hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hd2, hdE, hdV1, hm1, hS1',
            hB1', hhs1, hlo1'⟩, ⟨r₁, d₁, d₂, dE, hra1, dH2, dE1, dN1, dV1⟩, ⟨hm2, hS1'', hB1'', hhs2, hlo1'', r₂,
            hra2, dE2, dN2, dV2⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
        clear hal hsp h14 h15 hdf hbx hpst h12 h13 hW h1904 ht hsle hr12n h14t h15t hneed e14 e15 hlo2 hfp hkn hname
          hval hB hn32 hv32 hf8 hdN hdV hS1 hB1 hst1 hfv1 hlo1 hq hq' hrcx hult hrp e1 hrpv hc heq hw0 hd1 hd2 hdE
          hdV1 hm1 hS1' hB1' hhs1 hlo1' r₁ d₁ d₂ dE hra1 dH2 dE1 dN1 dV1 hm2 hS1'' hB1'' hhs2 hlo1'' r₂ hra2 dE2 dN2
          dV2
        xstep 1
        refine dg_reads (B := s.regs.rbx.toBitVec) (rp := rp) 12 (by xent) hdl3 hrdB (by xent) (RdOK.within hrdH (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
          (fun _ _ _ _ _ _ => ?_)
        xrun hk
        all_goals refine match E12 () with
          | ⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n, h14t, h15t, hneed, e14⟩,
            ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1, hst1, hfv1, hlo1, hq⟩, ⟨hq',
            hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hd2, hdE, hdV1, hm1, hS1', hB1', hhs1, hlo1'⟩, ⟨r₁, d₁,
            d₂, dE, hra1, dH2, dE1, dN1, dV1⟩, ⟨hm2, hS1'', hB1'', hhs2, hlo1'', r₂, hra2, dE2, dN2, dV2⟩⟩ => ?_
        xcallHe hS with (⟨x1'', ⟨cv.name, v, hslot x1.hs (q + 3)⟩⟩ : QArgs T SC0Args) (frame := G'')
        case hd => decide
        case hmem =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            memRegion_zero, QCells, ConLecheX86.Prove.F9.PinsC.HCells, ConLecheX86.Prove.F9.PinsB.HCells]
          rw [hS1'', hS1', hhs2, hhs1, words32_win4 (x1.S + 8192#64) x1.hs q (by rw [hhl, hq']; lia) rp hrpv, hw0, hlo1'']
          xnormt
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => rfl
        case hargs =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨by rw [e14, hS1'', hS1', hS1], by rw [e15, hB1'', hB1', hB1],
            ⟨dg_rd_name x.d.dw (4 * x.a.k) cv.name hname, dg_rd_val x.d.dw (4 * x.a.k) v hval, sw_hof _ _, hn32,
            hv32, (dg_dec_nodes dE2).1, (dg_dec_nodes dV2).2⟩, hrep1'',
            by rw [Nat.add_zero, hlo1'', hlo1', hlo1]; exact hsa8.1⟩
        case hacc =>
          simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hQA2, trivial, by rw [hlo1'', hlo1', hlo1]; exact hsa8⟩
        case hstk => simp only [Reg64s.get64]; exact hstk8
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
          exact hg.trans (by simp only [callEntry, Reg64s.set64]; exact h14)
            (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry]; exact hkept)
        case hret =>
        intro s4 _
        simp only [substConst0C, sC]
        refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x1''' hp => ?_)
        obtain ⟨hmk3, hrep1''', hm3⟩ := hp
        have r₃ : substConst0HF2 cv.name v x1''.st (hslot x1.hs (q + 3)) =
            some (s4.regs.rax.toBitVec.toNat, x1'''.st) := hm3
        obtain ⟨x₃, hwf₃, n₃, -⟩ := sc0_ext_node hwf₂ dN2 dV2 dE2 r₃
        have hra3 : s4.regs.rax.toBitVec.toNat < 2 ^ 32 := dg_lt_of_exprNode hwf₃ n₃
        xstep 2
        rw [hrcx]
        have E14 := fun (_ : Unit) => (⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n,
            h14t, h15t, hneed, e14⟩, ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1,
            hst1, hfv1, hlo1, hq⟩, ⟨hq', hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hd2, hdE, hdV1, hm1, hS1',
            hB1', hhs1, hlo1'⟩, ⟨r₁, d₁, d₂, dE, hra1, dH2, dE1, dN1, dV1⟩, ⟨hm2, hS1'', hB1'', hhs2, hlo1'', r₂,
            hra2, dE2, dN2⟩, ⟨dV2, hm3, r₃, hra3⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧
            _))
        clear hal hsp h14 h15 hdf hbx hpst h12 h13 hW h1904 ht hsle hr12n h14t h15t hneed e14 e15 hlo2 hfp hkn hname
          hval hB hn32 hv32 hf8 hdN hdV hS1 hB1 hst1 hfv1 hlo1 hq hq' hrcx hult hrp e1 hrpv hc heq hw0 hd1 hd2 hdE
          hdV1 hm1 hS1' hB1' hhs1 hlo1' r₁ d₁ d₂ dE hra1 dH2 dE1 dN1 dV1 hm2 hS1'' hB1'' hhs2 hlo1'' r₂ hra2 dE2 dN2
          dV2 hm3 r₃ hra3
        xrun hk
        all_goals refine match E14 () with
          | ⟨⟨hal, hsp, h14, h15, hdf, hbx, hpst, h12, h13⟩, ⟨hW, h1904, ht, hsle, hr12n, h14t, h15t, hneed, e14⟩,
            ⟨e15, hlo2, hfp, hkn, hname, hval, hB, hn32, hv32⟩, ⟨hf8, hdN, hdV, hS1, hB1, hst1, hfv1, hlo1, hq⟩, ⟨hq',
            hrcx, hult, hrp, e1, hrpv, hc, heq, hw0⟩, ⟨hd1, hd2, hdE, hdV1, hm1, hS1', hB1', hhs1, hlo1'⟩, ⟨r₁, d₁,
            d₂, dE, hra1, dH2, dE1, dN1, dV1⟩, ⟨hm2, hS1'', hB1'', hhs2, hlo1'', r₂, hra2, dE2, dN2⟩, ⟨dV2, hm3, r₃,
            hra3⟩⟩ => ?_
        have hmkA : MakeStep x1 x1''' :=
          dg_makeStep_trans (dg_makeStep_trans hmk hrep1'.img hmk2) hrep1''.img hmk3
        obtain ⟨g1, hcl1, hgr1, hfvg1, hlog1⟩ := hmk1 x1''' hmkA hrep1'''
        have hstB : stOR A (withStR A σ x1'''.st) = x1'''.st := hL.sw _ _
        xcut (.stmt N f (withStR A σ x1'''.st) g1 (s0 + 1)
          (done ++ [([s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat], s4.regs.rax.toBitVec.toNat)])
          ((((stw.set ix.toNat 2#32).set (ix.toNat + 1) (BitVec.setWidth 32 s2.regs.rax.toBitVec)).set
            (ix.toNat + 2) (BitVec.setWidth 32 s3.regs.rax.toBitVec)).set
            (ix.toNat + 3) (BitVec.setWidth 32 s4.regs.rax.toBitVec)) spw np vw)
        · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, dg_keep_step hkp rfl hgr1 hlog1 hfvg1, hpst, hspw, ?_, h13,
            by rw [hns]; lia, by rw [hns]; exact hlen3, by simp [hdone],
            stok_snoc2 hst (by lia) (by rw [hixn, hdone]) _ _ _ _ _ _ ?_ ?_ ?_, ?_,
            ExOK.of_eq hstB.symm (ExOK.stmt2 hEx x₁ x₂ x₃ n₁ n₂ n₃)⟩
          · rw [h12]
            rcases (show s0 = 0 ∨ s0 = 1 ∨ s0 = 2 by lia) with h | h | h <;> subst h <;> decide
          · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hra1]
          · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hra2]
          · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hra3]
          · refine hW.trans ((hlaw2 hL x hc hwf0 hdN hdV d₁ d₂ dE r₁ r₂ r₃).trans ?_)
            rw [hL.ww, hL.ww]
            try rfl
        · refine Satisfies.mono (entails_trans (Q := (QCells x1''' ∗ F1) ∗ ?nFr) ?nA ?nB) hm
          case nA => xnormt; xent
          case nB =>
            refine entails_trans (sepConj_mono_left hcl1) ?_
            simp only [StackCells, FrameCells, ACellsR, DeclCells, hns, hlo1'', hlo1', hlo1, sigSC0, emp_sepConj]
            rw [ht, dg_words_cut x.d.db x.d.dw (4 * x.a.k) (by lia) _ hB]
            xnormt
            xent
        · lia
  ·
    xstep 3
    ·
      xrun hk
      have hdn : done.length = nsF2 := by lia
      xcut (.variant N f σ g done 0 stw spw np)
      · refine ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, trivial, hst, hspw, by rw [hdn, hns], ?_, hEx⟩
        rw [hW, hpst]
        exact stmt_end A x (by rw [hns]; lia)
      · simp only [MemC, StackCells, FrameCells, ACellsR, nsW, hdn]
        rw [ht]
        xsep hm
      · simp only [rb]; lia
    ·
      rename_i hult
      exfalso
      have h1 : (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat < (BitVec.ofNat 32 nsF2).toNat := by
        simpa [BitVec.ult] using hult
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr12n] at h1
      lia

include hk hargs hacc hal in
/-- **The statement loop** (`r_stmt_of` at the Model's `stmt_step1`, `stmt_step2`). -/
theorem r_stmt (hP : PinsCIR A T) (hL : CoreLaws A.C) (hGE : GrowsExt A)
    (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (s0 : Nat) (done : List (List Handle × Handle))
    (stw spw : List (BitVec 32)) (np : BitVec 32) (vw : BitVec 64) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t)
      (.stmt N f σ g s0 done stw spw np vw) :=
  r_stmt_of (hk := hk) (x := x) (cv := cv) (v := v) (hh := hh) (R := R) (ra := ra) (t := t) (hargs := hargs)
    (hacc := hacc) (hal := hal) (hP := hP) (hL := hL) (hGE := hGE) (hlaw1 := stmt_step1 A) (hlaw2 := stmt_step2 A)
    (hS := hS) (N := N) (f := f) (σ := σ) (g := g) (s0 := s0) (done := done) (stw := stw) (spw := spw) (np := np)
    (vw := vw)

end Regions

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG
