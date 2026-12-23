import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.M4a.Walks
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F7.LitOk (slotH found natSlots byteSlots strSlots slotsOf_two slotsOf_four)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.Prove.F9.Lp (andA node_of_viewE viewE_of_node kidE_fvar kidE_app kidE_lam kidE_forallE
  kidE_letE kidE_proj)

/-! ## 1. The memo-free answer -/

/-- **The memo-free answer of the constants walk** at a handle: `crGo` with the visited set taken out, the same
tests in the same order (the base `crBase st V` first, then the node; a child is walked only when it is below
the node, else `none`, as `crGo`). -/
def crAns (st : Store) (V : EnvV) (ln : Bool) (ls : Bool × Bool) (h : Handle) : Option Bool :=
  if (crBase st V).contains h then some true
  else
    match st.viewE? h with
    | some (.bvar _) => some true
    | some (.sort _) => some true
    | some (.natLit _) => some ln
    | some (.strLit w) => some (litFlagAt ls w)
    | some (.const n _) => some (V.findV st n).isSome
    | some (.fvar _ ty) => if _hty : ty < h then crAns st V ln ls ty else none
    | some (.app f a) =>
      if _hf : f < h then if _ha : a < h then andA (crAns st V ln ls f) (crAns st V ln ls a)
      else none else none
    | some (.lam ty b) =>
      if _hty : ty < h then if _hb : b < h then andA (crAns st V ln ls ty) (crAns st V ln ls b)
      else none else none
    | some (.forallE ty b) =>
      if _hty : ty < h then if _hb : b < h then andA (crAns st V ln ls ty) (crAns st V ln ls b)
      else none else none
    | some (.letE ty v b) =>
      if _hty : ty < h then if _hv : v < h then if _hb : b < h then
        andA (crAns st V ln ls ty) (andA (crAns st V ln ls v) (crAns st V ln ls b))
      else none else none else none
    | some (.proj sn _ e) =>
      if (V.findV st sn).isSome then
        if _he : e < h then crAns st V ln ls e else none
      else some false
    | none => none
termination_by h

/-- A visited set is SOUND when every handle in it answers `true`. -/
def CrSound (st : Store) (V : EnvV) (ln : Bool) (ls : Bool × Bool) (vis : HSet) : Prop :=
  ∀ x, vis.contains x = true → crAns st V ln ls x = some true

variable {st : Store} {V : EnvV} {ln : Bool} {ls : Bool × Bool}

/-! ## 2. The base -/

/-- The membership in `crBase` is `CrSpec`'s base test: the overlay empty and the R bit set. -/
theorem crBase_contains (h : Handle) : (crBase st V).contains h = (V.ovl.isEmpty && st.resBit h) := by
  unfold crBase
  cases hv : V.ovl.isEmpty <;> simp [Store.resBit]

/-- A handle of the base answers `true`. -/
theorem crAns_base {h : Handle} (hb : (crBase st V).contains h = true) : crAns st V ln ls h = some true := by
  rw [crAns]
  simp only [hb, ↓reduceIte]

/-! ## 3. The one-level equations -/

/-- The children the walk visits at an expression node, below it. -/
def KidsBelow (h : Handle) : NodeE → Prop
  | .fvar _ ty => ty < h
  | .app f a => f < h ∧ a < h
  | .lam t b | .forallE t b => t < h ∧ b < h
  | .letE t v b => t < h ∧ v < h ∧ b < h
  | .proj _ _ e => e < h
  | _ => True

/-- Under `WF` the children of a live expression node are below it. -/
theorem kidsBelow_of_node (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.node? h = some (.e v)) :
    KidsBelow h v := by
  cases v with
  | fvar i ty => exact (kidE_fvar hwf hv).1
  | app f a => exact ⟨(kidE_app hwf hv).1, (kidE_app hwf hv).2.1⟩
  | lam t b => exact ⟨(kidE_lam hwf hv).1, (kidE_lam hwf hv).2.1⟩
  | forallE t b => exact ⟨(kidE_forallE hwf hv).1, (kidE_forallE hwf hv).2.1⟩
  | letE t x b => exact ⟨(kidE_letE hwf hv).1, (kidE_letE hwf hv).2.1, (kidE_letE hwf hv).2.2.1⟩
  | proj sn i e => exact (kidE_proj hwf hv).1
  | bvar _ | sort _ | natLit _ | strLit _ | const _ _ => trivial

/-- **One level**: the base test false and the children below, the answer is one level of `stepC` over the
children's answers. -/
theorem crAns_step {h : Handle} {v : NodeE} (hb : (crBase st V).contains h = false)
    (hv : st.viewE? h = some v) (hk : KidsBelow h v) :
    crAns st V ln ls h = stepC st V ln ls (crAns st V ln ls) v := by
  rw [crAns]
  simp only [hb, Bool.false_eq_true, ↓reduceIte, hv]
  cases v with
  | bvar _ | sort _ | natLit _ | strLit _ | const _ _ => rfl
  | fvar i ty => simp only [KidsBelow] at hk; simp only [hk, dite_true, stepC]
  | app f a => simp only [KidsBelow] at hk; simp only [hk, dite_true, stepC]
  | lam t b => simp only [KidsBelow] at hk; simp only [hk, dite_true, stepC]
  | forallE t b => simp only [KidsBelow] at hk; simp only [hk, dite_true, stepC]
  | letE t x b => simp only [KidsBelow] at hk; simp only [hk, dite_true, stepC]
  | proj sn i e => simp only [KidsBelow] at hk; simp only [hk, dite_true, stepC, findB]; rfl

/-- **The one-level equations of the walk hold for `crAns`** (the `CrSpec`): at every live expression
node, the base (the overlay empty and the R bit set: `true`), else one level of the walk over the children's
answers. -/
theorem crAns_spec (hwf : st.WF) : CrSpec st V ln ls (crAns st V ln ls) := by
  intro h v hv
  rw [← crBase_contains]
  by_cases hb : (crBase st V).contains h = true
  · simp only [hb, ↓reduceIte, crAns_base hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact crAns_step (by simpa using hb) (viewE_of_node hv) (kidsBelow_of_node hwf hv)

/-! ## 4. The memo lemmas: `crGo` with a sound visited set gives the memo-free answer -/

theorem CrSound.empty : CrSound st V ln ls {} := by
  intro x hx
  simp at hx

theorem CrSound.insert {vis : HSet} {x : Handle} (hs : CrSound st V ln ls vis)
    (hx : crAns st V ln ls x = some true) : CrSound st V ln ls (vis.insert x) := by
  intro y hy
  simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact hs y hy

/-- A part of an all-walk that agrees, then the rest (the model's `seqW`, the answer's `andA`). -/
theorem chainM {r : Option (Bool × HSet)} {a c : Option Bool} {k : HSet → Option (Bool × HSet)}
    {P : HSet → Prop} (h1 : ∃ v, P v ∧ r = a.map (fun b => (b, v)))
    (h2 : a = some true → ∀ v, P v → ∃ v', P v' ∧ k v = c.map (fun b => (b, v'))) :
    ∃ v, P v ∧ seqW r k = (andA a c).map (fun b => (b, v)) := by
  obtain ⟨v, hp, rfl⟩ := h1
  match a with
  | none => exact ⟨v, hp, rfl⟩
  | some false => exact ⟨v, hp, rfl⟩
  | some true =>
    obtain ⟨v', hp', hk⟩ := h2 rfl v hp
    exact ⟨v', hp', hk⟩

/-- The last part of an all-walk, then the mark of the node. -/
theorem chainLastM {r : Option (Bool × HSet)} {a : Option Bool} {h : Handle} {P : HSet → Prop}
    (h1 : ∃ v, P v ∧ r = a.map (fun b => (b, v))) (h2 : a = some true → ∀ v, P v → P (v.insert h)) :
    ∃ v, P v ∧ seqW r (fun v => some (true, v.insert h)) = a.map (fun b => (b, v)) := by
  obtain ⟨v, hp, rfl⟩ := h1
  match a with
  | none => exact ⟨v, hp, rfl⟩
  | some false => exact ⟨v, hp, rfl⟩
  | some true => exact ⟨v.insert h, h2 rfl v hp, rfl⟩

theorem crGo_memo_aux : ∀ (h : Nat) (vis : HSet), CrSound st V ln ls vis →
    ∃ vis', CrSound st V ln ls vis' ∧
      crGo st V ln ls (crBase st V) h vis = (crAns st V ln ls h).map (fun b => (b, vis')) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis hs
  by_cases hb : (crBase st V).contains h = true
  · refine ⟨vis, hs, ?_⟩
    rw [crGo, crAns_base hb]
    simp [hb]
  have hb' : (crBase st V).contains h = false := by simpa using hb
  by_cases hc : vis.contains h = true
  · refine ⟨vis, hs, ?_⟩
    rw [crGo, hs h hc]
    simp [hc]
  have hc' : vis.contains h = false := by simpa using hc
  rw [crGo, crAns]
  simp only [hb', hc', Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hv : st.viewE? h with
  | none => exact ⟨vis, hs, rfl⟩
  | some v =>
    cases v with
    | bvar i => exact ⟨vis.insert h, hs.insert (crAns_step hb' hv trivial), rfl⟩
    | sort u => exact ⟨vis.insert h, hs.insert (crAns_step hb' hv trivial), rfl⟩
    | natLit n =>
      rcases Bool.eq_false_or_eq_true ln with hl | hl
      · refine ⟨vis.insert h, hs.insert (by rw [crAns_step hb' hv trivial, stepC, hl]), ?_⟩
        simp [hl]
      · refine ⟨vis, hs, ?_⟩
        simp [hl]
    | strLit x =>
      rcases Bool.eq_false_or_eq_true (litFlagAt ls x) with hl | hl
      · refine ⟨vis.insert h, hs.insert (by rw [crAns_step hb' hv trivial, stepC, hl]), ?_⟩
        simp [hl]
      · refine ⟨vis, hs, ?_⟩
        simp [hl]
    | const n us =>
      cases hf : (V.findV st n).isSome
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨vis, hs, rfl⟩
      · simp only [hf, ↓reduceIte]
        exact ⟨vis.insert h, hs.insert (by rw [crAns_step hb' hv trivial, stepC, findB, hf]), rfl⟩
    | fvar i ty =>
      by_cases h1 : ty < h
      · simp only [h1, dite_true]
        exact chainLastM (ih ty h1 vis hs) fun ht v hv' =>
          hv'.insert (by rw [crAns_step hb' hv h1, stepC, ht])
      · simp only [h1, dite_false]
        exact ⟨vis, hs, rfl⟩
    | app f a =>
      by_cases h1 : f < h
      · by_cases h2 : a < h
        · simp only [h1, h2, dite_true]
          exact chainM (ih f h1 vis hs) fun ht1 v1 hs1 =>
            chainLastM (ih a h2 v1 hs1) fun ht2 v2 hs2 =>
              hs2.insert (by rw [crAns_step hb' hv ⟨h1, h2⟩, stepC, ht1, ht2]; rfl)
        · simp only [h1, h2, dite_true, dite_false]
          exact ⟨vis, hs, rfl⟩
      · simp only [h1, dite_false]
        exact ⟨vis, hs, rfl⟩
    | lam t b =>
      by_cases h1 : t < h
      · by_cases h2 : b < h
        · simp only [h1, h2, dite_true]
          exact chainM (ih t h1 vis hs) fun ht1 v1 hs1 =>
            chainLastM (ih b h2 v1 hs1) fun ht2 v2 hs2 =>
              hs2.insert (by rw [crAns_step hb' hv ⟨h1, h2⟩, stepC, ht1, ht2]; rfl)
        · simp only [h1, h2, dite_true, dite_false]
          exact ⟨vis, hs, rfl⟩
      · simp only [h1, dite_false]
        exact ⟨vis, hs, rfl⟩
    | forallE t b =>
      by_cases h1 : t < h
      · by_cases h2 : b < h
        · simp only [h1, h2, dite_true]
          exact chainM (ih t h1 vis hs) fun ht1 v1 hs1 =>
            chainLastM (ih b h2 v1 hs1) fun ht2 v2 hs2 =>
              hs2.insert (by rw [crAns_step hb' hv ⟨h1, h2⟩, stepC, ht1, ht2]; rfl)
        · simp only [h1, h2, dite_true, dite_false]
          exact ⟨vis, hs, rfl⟩
      · simp only [h1, dite_false]
        exact ⟨vis, hs, rfl⟩
    | letE t x b =>
      by_cases h1 : t < h
      · by_cases h2 : x < h
        · by_cases h3 : b < h
          · simp only [h1, h2, h3, dite_true]
            exact chainM (ih t h1 vis hs) fun ht1 v1 hs1 =>
              chainM (ih x h2 v1 hs1) fun ht2 v2 hs2 =>
                chainLastM (ih b h3 v2 hs2) fun ht3 v3 hs3 =>
                  hs3.insert (by rw [crAns_step hb' hv ⟨h1, h2, h3⟩, stepC, ht1, ht2, ht3]; rfl)
          · simp only [h1, h2, h3, dite_true, dite_false]
            exact ⟨vis, hs, rfl⟩
        · simp only [h1, h2, dite_true, dite_false]
          exact ⟨vis, hs, rfl⟩
      · simp only [h1, dite_false]
        exact ⟨vis, hs, rfl⟩
    | proj sn i e =>
      cases hf : (V.findV st sn).isSome
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨vis, hs, rfl⟩
      · simp only [hf, ↓reduceIte]
        by_cases h1 : e < h
        · simp only [h1, dite_true]
          exact chainLastM (ih e h1 vis hs) fun ht v hv' =>
            hv'.insert (by simp only [crAns_step hb' hv h1, stepC, findB, hf, ↓reduceIte, ht])
        · simp only [h1, dite_false]
          exact ⟨vis, hs, rfl⟩

/-- **THE MEMO LEMMA**: `crGo` at the base `crBase st V` with a sound visited set answers `crAns`, and leaves a
sound set (any handle; no `WF`: `crAns` repeats `crGo`'s tests, the `<` tests included). -/
theorem crGo_memo {h : Handle} {vis : HSet} (hs : CrSound st V ln ls vis) :
    ∃ vis', CrSound st V ln ls vis' ∧
      crGo st V ln ls (crBase st V) h vis = (crAns st V ln ls h).map (fun b => (b, vis')) :=
  crGo_memo_aux h vis hs

/-- The memo lemma, the answer only. -/
theorem crGo_memo_map {h : Handle} {vis : HSet} (hs : CrSound st V ln ls vis) :
    (crGo st V ln ls (crBase st V) h vis).map (·.1) = crAns st V ln ls h := by
  obtain ⟨vis', _, he⟩ := crGo_memo (h := h) hs
  rw [he]
  cases crAns st V ln ls h <;> rfl

/-- **The model's `constsResolveH` is the memo-free answer** at every handle (no `WF` needed). -/
theorem constsResolveH_eq_crAns (h : Handle) : constsResolveH st V ln ls h = crAns st V ln ls h :=
  crGo_memo_map CrSound.empty

/-! ## 5. The literal flags -/

/-- **The `Nat` literal flag** of the model is the machine's H-slot form (`litN`, slots 3 .. 5) when the H slots
are the view's well-known names. -/
theorem natLitH_eq_litN {hs : List (BitVec 32)} (hw : HWk hs V.wk) : natLitH st V V.wk = litN st V hs := by
  have h3 := hw .natName (by simp [litWk])
  have h4 := hw .natZeroName (by simp [litWk])
  have h5 := hw .natSuccName (by simp [litWk])
  have hr : List.range 3 = [0, 1, 2] := rfl
  simp only [slotH, WkN.idx] at h3 h4 h5
  simp only [natLitH, litN, allF, findB, hr, List.all_cons, List.all_nil, Nat.add_zero, Nat.reduceAdd, h3, h4,
    h5, Bool.and_true, Bool.and_assoc]

/-- **The flags of a string and of a byte array literal** of the model are the machine's H-slot form (`litS`) when
the H slots are the view's well-known names. -/
theorem litFlagsH_eq_litS {hs : List (BitVec 32)} (hw : HWk hs V.wk) : litFlagsH st V V.wk = litS st V hs := by
  have g : ∀ k ∈ litWk, (V.findV st (V.wk.get k)).isSome = (V.findV st (slotH hs k.idx)).isSome :=
    fun k hk => by rw [hw k hk]
  simp only [litWk, List.forall_mem_cons, WkN.idx] at g
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -⟩ := g
  simp only [litFlagsH, litS, ConLecheX86.F2.Prove.F7.LitC.flags, slotsOf_two, slotsOf_four, natSlots, byteSlots,
    strSlots, found, strLitH, byteLitH, natLitH, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Bool.and_true, Bool.and_assoc]

/-- **At a boundary view the literal word holds the view's flags** (the overlay is empty, so the table's lookups are
the view's). -/
theorem litWord_flags {lr : BitVec 64} {hs : List (BitVec 32)} (hn : HNames st V lr hs) (hw : HWk hs V.wk)
    (ho : V.ovl = []) :
    lr.getLsbD 0 = natLitH st V V.wk ∧ (lr.getLsbD 1, lr.getLsbD 2) = litFlagsH st V V.wk := by
  obtain ⟨-, -, h0, h12⟩ := hn
  have h3 := hw .natName (by simp [litWk])
  have h4 := hw .natZeroName (by simp [litWk])
  have h5 := hw .natSuccName (by simp [litWk])
  simp only [WkN.idx] at h3 h4 h5
  refine ⟨?_, ?_⟩
  · rw [h0, ← ConLecheX86.Prove.F7.LitOk.found_nil ho]
    simp only [ConLecheX86.Prove.F7.LitOk.slotsOf_one, natSlots, found, natLitH, List.all_cons, List.all_nil, h3, h4,
      h5, Bool.and_true, Bool.and_assoc]
  · rw [h12, litFlagsH_eq_litS hw]
    show _ = (_, _)
    rw [ConLecheX86.Prove.F7.LitOk.found_nil ho, ConLecheX86.Prove.F7.LitOk.found_nil ho]

/-! ## 6. Totality -/

/-! ## 7. Corollaries for the contracts -/

theorem constsResolveH_eq_lit {hs : List (BitVec 32)} (hw : HWk hs V.wk) (h : Handle) :
    constsResolveH st V (natLitH st V V.wk) (litFlagsH st V V.wk) h = crAns st V (litN st V hs) (litS st V hs) h := by
  rw [natLitH_eq_litN hw, litFlagsH_eq_litS hw, constsResolveH_eq_crAns]

end ConLecheX86.F2.Prove.F9.Cr
