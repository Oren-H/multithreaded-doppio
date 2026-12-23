import ConLecheX86.Prove.View.LitView
import ConLecheX86.Prove.Env.BlockLit
import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.View.Whole

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Env

end ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.View

/-- **The view of a table has no overlay**, so its lookup by name handle is the table's. -/
theorem findV_ofT (st : Store) (E : EnvT) (wk : Wk) (n : Handle) :
    (EnvV.ofT E wk).findV st n = E.findH st n := rfl

/-- **The model's `Nat` basis at the table's view is `foundBaseWk` over the three names.** -/
theorem natLitH_eq_found (st : Store) {fe : EnvV} {E : EnvT} {wk : Wk}
    (hb : fe.base = E) (hw : fe.wk = wk) :
    natLitH st (EnvV.ofT E wk) wk = foundBaseWk st fe natWk := by
  subst hb; subst hw
  simp only [natLitH, foundBaseWk, natWk, findV_ofT, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_assoc]

/-- **The model's byte array basis at the table's view is `foundBaseWk` over the twelve names.** -/
theorem byteLitH_eq_found (st : Store) {fe : EnvV} {E : EnvT} {wk : Wk}
    (hb : fe.base = E) (hw : fe.wk = wk) :
    byteLitH st (EnvV.ofT E wk) wk = foundBaseWk st fe (natWk ++ byteWk) := by
  subst hb; subst hw
  simp only [byteLitH, natLitH, foundBaseWk, natWk, byteWk, List.cons_append, List.nil_append,
    findV_ofT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-- **The model's string basis at the table's view is `foundBaseWk` over the fifteen names.** -/
theorem strLitH_eq_found (st : Store) {fe : EnvV} {E : EnvT} {wk : Wk}
    (hb : fe.base = E) (hw : fe.wk = wk) :
    strLitH st (EnvV.ofT E wk) wk = foundBaseWk st fe (natWk ++ byteWk ++ strWk) := by
  have h := byteLitH_eq_found st hb hw
  unfold foundBaseWk at h ⊢
  rw [List.all_append, ← h]
  subst hb; subst hw
  simp only [strLitH, strWk, findV_ofT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-- The pair of flags at the table's view. -/
theorem litFlagsH_eq_found (st : Store) {fe : EnvV} {E : EnvT} {wk : Wk}
    (hb : fe.base = E) (hw : fe.wk = wk) :
    litFlagsH st (EnvV.ofT E wk) wk =
      (foundBaseWk st fe (natWk ++ byteWk ++ strWk), foundBaseWk st fe (natWk ++ byteWk)) := by
  unfold litFlagsH
  rw [strLitH_eq_found st hb hw, byteLitH_eq_found st hb hw]

/-- A bit of a word from its low byte. -/
theorem getLsbD_low (lr : BitVec 64) (i : Nat) : lr.getLsbD i = decide (lr.toNat / 2 ^ i % 2 = 1) := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]

/-- **The word's low byte gives the three bits**: `LitView` is `LitResOK`. -/
theorem litResOK_of_litView {st : Store} {lr : BitVec 64}
    (hv : ConLecheX86.Prove.Env.Block.LitView st lr) : LitResOK st lr := by
  unfold ConLecheX86.Prove.Env.Block.LitView at hv
  rw [ConLecheX86.Prove.F7.LitOk.litResOK_iff, getLsbD_low, getLsbD_low, getLsbD_low]
  rcases hs : st.strRes with ⟨a, b⟩
  rw [hs] at hv
  cases hn : st.natRes <;> rw [hn] at hv <;> cases a <;> cases b <;>
    simp only [Bool.toNat_true, Bool.toNat_false] at hv <;>
    refine ⟨?_, Prod.ext ?_ ?_⟩ <;> simp only [decide_eq_true_iff, decide_eq_false_iff_not] <;> omega

/-- **The way back needs the high five bits**: `LitResOK` and `LitBasisWk` read the word only through its bits 0, 1 and
2; `LitView` reads its whole low byte. -/
theorem litView_of_litResOK {st : Store} {lr : BitVec 64} (h : LitResOK st lr)
    (hhi : lr.toNat % 2 ^ 8 < 8) : ConLecheX86.Prove.Env.Block.LitView st lr := by
  rw [ConLecheX86.Prove.F7.LitOk.litResOK_iff, getLsbD_low, getLsbD_low, getLsbD_low] at h
  obtain ⟨h0, h12⟩ := h
  have h1 := congrArg Prod.fst h12
  have h2 := congrArg Prod.snd h12
  dsimp only at h1 h2
  unfold ConLecheX86.Prove.Env.Block.LitView
  cases hn : st.natRes <;> cases ha : st.strRes.1 <;> cases hb : st.strRes.2 <;>
    rw [hn] at h0 <;> rw [ha] at h1 <;> rw [hb] at h2 <;>
    simp only [decide_eq_true_iff, decide_eq_false_iff_not] at h0 h1 h2 <;>
    simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

/-- **The high five bits are exactly what `LitView` adds**: `LitView st lr ↔ LitResOK st lr ∧ lr.toNat % 2 ^ 8 < 8`,
together with the two lemmas above. -/
theorem litView_hi {st : Store} {lr : BitVec 64}
    (hv : ConLecheX86.Prove.Env.Block.LitView st lr) : lr.toNat % 2 ^ 8 < 8 := by
  unfold ConLecheX86.Prove.Env.Block.LitView at hv
  have hb1 : st.natRes.toNat ≤ 1 := by cases st.natRes <;> simp
  have hb2 : st.strRes.1.toNat ≤ 1 := by cases st.strRes.1 <;> simp
  have hb3 : st.strRes.2.toNat ≤ 1 := by cases st.strRes.2 <;> simp
  omega

/-- **Off the installed name, the pushed table answers as the old one**, provided the name's declaration
number does not point at the slot the push fills. -/
theorem findH_pushConst_ne {st : Store} {E : EnvT} {c : CInfoH} {h : Handle}
    (hne : c.cv.name ≠ h) (hd : st.declOf h ≠ E.consts.size + 1) :
    (EnvT.findH (EnvT.pushConst st E c).1 (EnvT.pushConst st E c).2 h) = EnvT.findH st E h := by
  unfold EnvT.pushConst EnvT.findH
  simp only [ConLecheX86.Prove.Env.Block.declOf_setDecl, if_neg hne]
  cases hdd : st.declOf h with
  | zero => rfl
  | succ i =>
    have hi : i ≠ E.consts.size := by omega
    simp only [Array.getElem?_push, if_neg hi]

/-- **The basis over `ks` is unchanged by an install whose name is none of `ks`.** -/
theorem foundBaseWk_pushConst {st : Store} {fe fe' : EnvV} {E : EnvT} {c : CInfoH} (ks : List WkN)
    (hb : fe.base = E) (hb' : fe'.base = (EnvT.pushConst st E c).2) (hw : fe'.wk = fe.wk)
    (hne : ∀ k ∈ ks, c.cv.name ≠ fe.wk.get k)
    (hd : ∀ k ∈ ks, st.declOf (fe.wk.get k) ≠ E.consts.size + 1) :
    foundBaseWk (EnvT.pushConst st E c).1 fe' ks = foundBaseWk st fe ks := by
  unfold foundBaseWk
  rw [hb', hw, hb]
  clear hb hb' hw
  revert hne hd
  induction ks with
  | nil => intro _ _; rfl
  | cons a as ih =>
    intro hne hd
    simp only [List.all_cons]
    rw [findH_pushConst_ne (hne a List.mem_cons_self) (hd a List.mem_cons_self),
      ih (fun k hk => hne k (List.mem_cons_of_mem _ hk))
        (fun k hk => hd k (List.mem_cons_of_mem _ hk))]

/-- **`KeptMore.lit` after an install whose name is none of the fifteen**: the word and the flags are untouched
and the basis is unchanged. -/
theorem lit_of_install_other {st : Store} {fe fe' : EnvV} {E : EnvT} {c : CInfoH} {lr : BitVec 64}
    (hb : fe.base = E) (hb' : fe'.base = (EnvT.pushConst st E c).2) (hw : fe'.wk = fe.wk)
    (hne : ∀ k ∈ natWk ++ byteWk ++ strWk, c.cv.name ≠ fe.wk.get k)
    (hd : ∀ k ∈ natWk ++ byteWk ++ strWk, st.declOf (fe.wk.get k) ≠ E.consts.size + 1)
    (h : LitBasisWk st fe lr ∧ LitResOK st lr) :
    LitBasisWk (EnvT.pushConst st E c).1 fe' lr ∧ LitResOK (EnvT.pushConst st E c).1 lr := by
  have hsub2 : ∀ k ∈ natWk ++ byteWk, k ∈ natWk ++ byteWk ++ strWk := fun k hk => List.mem_append_left _ hk
  have hsub : ∀ k ∈ natWk, k ∈ natWk ++ byteWk ++ strWk := fun k hk => hsub2 k (List.mem_append_left _ hk)
  refine ⟨⟨h.1.1.trans ?_, h.1.2.trans ?_⟩, ?_⟩
  · rw [foundBaseWk_pushConst natWk hb hb' hw (fun k hk => hne k (hsub k hk))
      (fun k hk => hd k (hsub k hk))]
  · rw [foundBaseWk_pushConst (natWk ++ byteWk ++ strWk) hb hb' hw hne hd,
      foundBaseWk_pushConst (natWk ++ byteWk) hb hb' hw (fun k hk => hne k (hsub2 k hk))
        (fun k hk => hd k (hsub2 k hk))]
  · exact LitResOK.of_flags rfl rfl h.2

/-- **`litNameH` false gives the fifteen inequalities** the other arm needs. -/
theorem ne_of_litNameH_false {wk : Wk} {n : Handle} (h : litNameH wk n = false) :
    ∀ k ∈ natWk ++ byteWk ++ strWk, n ≠ wk.get k := by
  unfold litNameH nameIs at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  intro k hk
  simp only [natWk, byteWk, strWk, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-! ## What the whole view supplies to the bridges -/

section Whole

variable [X86WP.XHost]

end Whole

end ConLecheX86.Prove.View
