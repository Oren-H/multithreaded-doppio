-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.Names
public import ConLecheX86.M1.Link
public import ConLeche.Cached.Justify

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## The table of well-known names -/

/-- `all` has every name. -/
theorem wkN_mem_all (k : WkN) : k ∈ WkN.all := by
  cases k <;> simp only [WkN.all, List.mem_cons, true_or, or_true, reduceCtorEq, false_or]

/-- The name with a given index. -/
theorem wkN_find_idx (k : WkN) : WkN.all.find? (fun j => j.idx == k.idx) = some k := by
  cases k <;> rfl

/-- The indices are distinct. -/
theorem wkN_idx_inj {j k : WkN} (h : j.idx = k.idx) : j = k := by
  have hj := wkN_find_idx j
  rw [h, wkN_find_idx k] at hj
  exact (Option.some.inj hj).symm

theorem wkN_idx_lt (k : WkN) : k.idx < WkN.idxBound := by
  cases k <;> decide

/-! ### The model's lists are con-leche's lists (same names, same order) -/

theorem wkN_natOpNames_name : WkN.natOpNames.map WkN.name = ConLeche.natOpNames := rfl

theorem wkN_natDivModNames_name : WkN.natDivModNames.map WkN.name = ConLeche.natDivModNames := rfl

theorem wkN_reduceOpNames_name : WkN.reduceOpNames.map WkN.name = ConLeche.reduceOpNames := rfl

theorem wkN_reservedBasisNames_name :
    WkN.reservedBasisNames.map WkN.name = ConLeche.reservedBasisNames := rfl

theorem wkN_byteOpNames_name : WkN.byteOpNames.map WkN.name = ConLeche.byteOpNames := rfl

theorem wkN_ofListGateNames_name :
    WkN.ofListGateNames.map WkN.name = ConLeche.ofListGateNames := rfl

theorem wkN_strLitNames_name : WkN.strLitNames.map WkN.name = ConLeche.strLitNames := rfl

theorem wkN_litGuardNames_name : WkN.litGuardNames.map WkN.name = ConLeche.litGuardNames := rfl

/-! ## Interning a name -/

/-- **`internName`'s link**: the store stays well formed, only grows, and the handle decodes to the
name. -/
theorem internName_spec {st st' : Store} {N : Name} {h : Handle} (hwf : st.WF)
    (hi : internName st N = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeN h = some N := by
  induction N generalizing h st' with
  | anonymous => exact mkNAnon_spec hwf hi
  | str p s ih =>
    simp only [internName] at hi
    split at hi
    · exact absurd hi (by simp)
    · rename_i hp st₁ hp₁
      obtain ⟨wf₁, x₁, d₁⟩ := ih hp₁
      split at hi
      · exact absurd hi (by simp)
      · rename_i hs st₂ hs₂
        obtain ⟨wf₂, x₂, d₂⟩ := internS_spec wf₁ hs₂
        obtain ⟨wf₃, x₃, d₃⟩ := mkNStr_spec wf₂ (decodeN_ext x₂ d₁) d₂ hi
        exact ⟨wf₃, Ext.trans x₁ (Ext.trans x₂ x₃), d₃⟩
  | num p k ih =>
    simp only [internName] at hi
    split at hi
    · exact absurd hi (by simp)
    · rename_i hp st₁ hp₁
      obtain ⟨wf₁, x₁, d₁⟩ := ih hp₁
      obtain ⟨wf₂, x₂, d₂⟩ := mkNNum_spec wf₁ d₁ hi
      exact ⟨wf₂, Ext.trans x₁ x₂, d₂⟩

/-! ## Interning the well-known names -/

/-- The loop invariant of `internWkGo`: the array has every index, and holds at the index of each name of `pre` a
handle of that name. -/
def WkRel (st : Store) (acc : Array Handle) (pre : List WkN) : Prop :=
  acc.size = WkN.idxBound ∧ ∀ k ∈ pre, st.decodeN (acc.getD k.idx 0) = some k.name

theorem WkRel.ext {st st' : Store} {acc : Array Handle} {pre : List WkN} (hx : Ext st st')
    (hr : WkRel st acc pre) : WkRel st' acc pre :=
  ⟨hr.1, fun k hk => decodeN_ext hx (hr.2 k hk)⟩

theorem WkRel.push {st : Store} {acc : Array Handle} {pre : List WkN} {h : Handle} {k : WkN}
    (hr : WkRel st acc pre) (hd : st.decodeN h = some k.name) :
    WkRel st (acc.setIfInBounds k.idx h) (pre ++ [k]) := by
  refine ⟨by rw [Array.size_setIfInBounds, hr.1], fun j hj => ?_⟩
  have hlt : k.idx < acc.size := hr.1 ▸ wkN_idx_lt k
  by_cases he : j.idx = k.idx
  · obtain rfl := wkN_idx_inj he
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt hlt, Option.getD_some]
    exact hd
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm he),
      ← Array.getD_eq_getD_getElem?]
    rcases List.mem_append.mp hj with hj | hj
    · exact hr.2 j hj
    · exact absurd (congrArg WkN.idx (List.mem_singleton.mp hj)) he

theorem internWkGo_spec : ∀ (ks : List WkN) {st st' : Store} {acc hs : Array Handle} {pre : List WkN},
    st.WF → WkRel st acc pre → internWkGo st acc ks = some (hs, st') →
    st'.WF ∧ Ext st st' ∧ WkRel st' hs (pre ++ ks)
  | [], st, st', acc, hs, pre, hwf, hr, hi => by
    simp only [internWkGo, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨hwf, Ext.refl _, by simpa using hr⟩
  | k :: ks, st, st', acc, hs, pre, hwf, hr, hi => by
    simp only [internWkGo] at hi
    split at hi
    · exact absurd hi (by simp)
    · rename_i h st₁ hn
      obtain ⟨wf₁, x₁, d₁⟩ := internName_spec hwf hn
      have hr₁ : WkRel st₁ (acc.setIfInBounds k.idx h) (pre ++ [k]) := (hr.ext x₁).push d₁
      obtain ⟨wf₂, x₂, r₂⟩ := internWkGo_spec ks wf₁ hr₁ hi
      exact ⟨wf₂, Ext.trans x₁ x₂, by simpa using r₂⟩

/-- **`internWk`'s link**: the store stays well formed, only grows, and the table is right. -/
theorem internWk_spec {st st' : Store} {wk : Wk} (hwf : st.WF) (hi : internWk st = some (wk, st')) :
    st'.WF ∧ Ext st st' ∧ WkOK st' wk := by
  unfold internWk at hi
  split at hi
  · exact absurd hi (by simp)
  · rename_i hs st₁ hg
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    have h0 : WkRel st (Array.replicate WkN.idxBound 0) [] :=
      ⟨Array.size_replicate, fun k hk => absurd hk List.not_mem_nil⟩
    obtain ⟨wf₁, x₁, r₁⟩ := internWkGo_spec WkN.all hwf h0 hg
    exact ⟨wf₁, x₁, fun k => r₁.2 k (by simpa using wkN_mem_all k)⟩

/-- A right table stays right as the store grows. -/
theorem WkOK.ext {st st' : Store} {wk : Wk} (hx : Ext st st') (hw : WkOK st wk) : WkOK st' wk :=
  fun k => decodeN_ext hx (hw k)

/-! ## Name tests on handles -/

/-- **One name test**: the handle compare is con-leche's name compare on the decode. -/
theorem nameIs_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF) (hwk : WkOK st wk)
    (hd : st.decodeN h = some N) (k : WkN) : nameIs wk h k = (N == k.name) :=
  (beq_decodeN hwf hd (hwk k)).symm

/-- **A membership test**: `nameIn` is `contains` of the list's names. -/
theorem nameIn_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF) (hwk : WkOK st wk)
    (hd : st.decodeN h = some N) : ∀ ks : List WkN, nameIn wk h ks = (ks.map WkN.name).contains N
  | [] => rfl
  | k :: ks => by
    have ih := nameIn_iff hwf hwk hd ks
    simp only [nameIn, List.any_cons, List.map_cons, List.contains_cons] at ih ⊢
    rw [nameIs_iff hwf hwk hd k, ih]

theorem natOpNamesH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) :
    natOpNamesH wk h = ConLeche.natOpNames.contains N := by
  rw [natOpNamesH, nameIn_iff hwf hwk hd, wkN_natOpNames_name]

theorem natDivModNamesH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) :
    natDivModNamesH wk h = ConLeche.natDivModNames.contains N := by
  rw [natDivModNamesH, nameIn_iff hwf hwk hd, wkN_natDivModNames_name]

theorem reduceOpNamesH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) :
    reduceOpNamesH wk h = ConLeche.reduceOpNames.contains N := by
  rw [reduceOpNamesH, nameIn_iff hwf hwk hd, wkN_reduceOpNames_name]

theorem reservedBasisNamesH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) :
    reservedBasisNamesH wk h = ConLeche.reservedBasisNames.contains N := by
  rw [reservedBasisNamesH, nameIn_iff hwf hwk hd, wkN_reservedBasisNames_name]

theorem byteOpNamesH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) :
    byteOpNamesH wk h = ConLeche.byteOpNames.contains N := by
  rw [byteOpNamesH, nameIn_iff hwf hwk hd, wkN_byteOpNames_name]

theorem ofListGateNamesH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) :
    ofListGateNamesH wk h = ConLeche.ofListGateNames.contains N := by
  rw [ofListGateNamesH, nameIn_iff hwf hwk hd, wkN_ofListGateNames_name]

theorem litGuardNamesH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) :
    litGuardNamesH wk h = ConLeche.litGuardNames.contains N := by
  rw [litGuardNamesH, nameIn_iff hwf hwk hd, wkN_litGuardNames_name]

theorem natOpNameH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) : natOpNameH wk h = natOpName N := by
  rw [natOpNameH, natOpNamesH_iff hwf hwk hd, natDivModNamesH_iff hwf hwk hd,
    byteOpNamesH_iff hwf hwk hd, ofListGateNamesH_iff hwf hwk hd, natOpName]

theorem sorryAxNameAtH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) : sorryAxNameAtH wk h = sorryAxNameAt N := by
  rw [sorryAxNameAtH, nameIs_iff hwf hwk hd, sorryAxNameAt]; rfl

theorem litNameH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) :
    litNameH wk h = (litName N || N == charOfNatName) := by
  simp only [litNameH, nameIs_iff hwf hwk hd, litName]; rfl

theorem reservedRecNameH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) : reservedRecNameH wk h = reservedRecName N := by
  simp only [reservedRecNameH, litGuardNamesH_iff hwf hwk hd, natOpNamesH_iff hwf hwk hd,
    natDivModNamesH_iff hwf hwk hd, byteOpNamesH_iff hwf hwk hd, ofListGateNamesH_iff hwf hwk hd,
    nameIs_iff hwf hwk hd, reservedRecName]; rfl

theorem builtinAxiomNameH_iff {st : Store} {wk : Wk} {h : Handle} {N : Name} (hwf : st.WF)
    (hwk : WkOK st wk) (hd : st.decodeN h = some N) :
    builtinAxiomNameH wk h = Cached.builtinAxiomName N := by
  simp only [builtinAxiomNameH, nameIs_iff hwf hwk hd, Cached.builtinAxiomName]; rfl

/-! ## The literal flags at a view -/

/-- A successful `mapM` in `Option` decodes every element. -/
theorem mapM_isSome_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {x : α}, x ∈ l → (f x).isSome
  | [], _, _, _, hx => by simp at hx
  | a :: l, l', hm, x, hx => by
    rw [List.mapM_cons] at hm
    cases ha : f a with
    | none => simp [ha] at hm
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at hm
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [ha]
        · exact mapM_isSome_of_mem hl hx'

/-- Every record the view finds decodes (from `EnvOKV.decode`). -/
theorem findV_decCI_isSome {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {h : Handle} {c : CInfoH} (hf : V.findV st h = some c) : (st.decCI c).isSome := by
  have hd := hV.decode
  simp only [EnvV.decode] at hd
  cases hb : V.base.decode st with
  | none => simp [hb] at hd
  | some benv =>
    cases ho : V.ovl.mapM st.decCI with
    | none => simp [hb, ho] at hd
    | some os =>
      unfold EnvV.findV at hf
      split at hf
      · rename_i c' hc'
        simp only [Option.some.injEq] at hf
        subst hf
        exact mapM_isSome_of_mem ho (List.mem_of_find?_eq_some hc')
      · simp only [EnvT.decode] at hb
        cases hcs : V.base.consts.toList.mapM st.decCI with
        | none => simp [hcs] at hb
        | some cs =>
          unfold EnvT.findH at hf
          split at hf
          · exact mapM_isSome_of_mem hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
          · simp at hf

/-- **The view's lookup by handle is found exactly where con-leche's `find?` is.** -/
theorem findV_isSome_iff {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    (V.findV st h).isSome = (env.find? N).isSome := by
  rw [← hV.find h N hd]
  cases hf : V.findV st h with
  | none => rfl
  | some c =>
    have hc := findV_decCI_isSome hV hf
    simp only [Option.isSome_some, Option.bind_some]
    exact hc.symm

/-- **`natLitH`'s link**: con-leche's `natLitStored` at the view's environment. -/
theorem natLitH_eq {st : Store} {V : EnvV} {wk : Wk} {env : Env} (_hwf : st.WF) (hwk : WkOK st wk)
    (hV : EnvOKV st V env) : natLitH st V wk = natLitStored env := by
  simp only [natLitH, natLitStored, findV_isSome_iff hV (hwk _), WkN.name]

/-- **`byteLitH`'s link**: con-leche's `byteLitStored` at the view's environment. -/
theorem byteLitH_eq {st : Store} {V : EnvV} {wk : Wk} {env : Env} (hwf : st.WF) (hwk : WkOK st wk)
    (hV : EnvOKV st V env) : byteLitH st V wk = byteLitStored env := by
  simp only [byteLitH, byteLitStored, natLitH_eq hwf hwk hV, findV_isSome_iff hV (hwk _), WkN.name]

/-- **`strLitH`'s link**: `strLitKept` at the view's environment. -/
theorem strLitH_eq {st : Store} {V : EnvV} {wk : Wk} {env : Env} (hwf : st.WF) (hwk : WkOK st wk)
    (hV : EnvOKV st V env) : strLitH st V wk = strLitKept env := by
  simp only [strLitH, strLitKept, strLitStored, byteLitH_eq hwf hwk hV, findV_isSome_iff hV (hwk _), WkN.name]

/-- **`litFlagsH`'s link.** -/
theorem litFlagsH_eq {st : Store} {V : EnvV} {wk : Wk} {env : Env} (hwf : st.WF) (hwk : WkOK st wk)
    (hV : EnvOKV st V env) : litFlagsH st V wk = (strLitKept env, byteLitStored env) := by
  rw [litFlagsH, strLitH_eq hwf hwk hV, byteLitH_eq hwf hwk hV]

end ConLecheX86.Link
